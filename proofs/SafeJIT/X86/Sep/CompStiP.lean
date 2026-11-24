/-
`statement_inner` (`0x404080`): `for`: the lexer-state snapshots.  The `for` statement saves the
lexer state (`c+0`…`c+0x80`) field by field into its frame twice ("S" before skipping the update
clause, "T" after the body) and restores it later; for memory safety only the validity of the
saved state matters.
-/
import SafeJIT.X86.Sep.CompStiO

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

/-- A token's fields as raw words (length and line combined). -/
structure XTk where
  k : BitVec 32
  o : BitVec 64
  ll : BitVec 64
  nm : BitVec 64
  st : BitVec 64
  sl : BitVec 32

/-- The lexer state `c+0`…`c+0x80` as raw words. -/
structure XLs where
  v0 : BitVec 128
  b : BitVec 64
  ln : BitVec 32
  t1 : XTk
  t2 : XTk

/-- A token's length and line as one word. -/
def xfLL (t : Tok) : BitVec 64 := (t.line ++ BitVec.ofNat 32 t.len).cast (by decide)

variable [G : EngineGS]

/-- `x` is the raw form of a valid token. -/
def xtkOk (src : Addr) (bs : List Byte) (x : XTk) : IP :=
  iprop(∃ t : Tok, ⌜x.k = t.kind ∧ x.o = src + BitVec.ofNat 64 t.off ∧ x.ll = xfLL t ∧
    x.nm = t.num ∧ x.st = t.str ∧ x.sl = BitVec.ofNat 32 t.sb.length ∧
    t.off + t.len ≤ bs.length ∧ t.sb.length ≤ bs.length⌝ ∗
    (⌜t.kind ≠ 2#32⌝ ∨ □ bytesQ t.str .discard rwPerm (t.sb ++ [0])))

instance {src : Addr} {bs : List Byte} {x : XTk} : Persistent (xtkOk src bs x) := by
  unfold xtkOk; infer_instance

/-- `q` is the raw form of a valid lexer state. -/
def xlsOk (src : Addr) (bs : List Byte) (q : XLs) : IP :=
  iprop(∃ o : Nat, ⌜o ≤ bs.length ∧ q.v0.extractLsb' 64 64 = src + BitVec.ofNat 64 o⌝ ∗
    xtkOk src bs q.t1 ∗ xtkOk src bs q.t2)

instance {src : Addr} {bs : List Byte} {q : XLs} : Persistent (xlsOk src bs q) := by
  unfold xlsOk; infer_instance

/-- A token's fields at `a`. -/
abbrev xtkF (a : Addr) (x : XTk) : IP :=
  iprop(ptsN a (.own 1) rwPerm 4 x.k ∗ word4 (a + 4#64) ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 x.o ∗
    ptsN (a + 16#64) (.own 1) rwPerm 8 x.ll ∗ ptsN (a + 24#64) (.own 1) rwPerm 8 x.nm ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 x.st ∗ ptsN (a + 40#64) (.own 1) rwPerm 4 x.sl ∗
    word4 (a + 44#64))

/-- The lexer state's fields at `c`. -/
abbrev xlsF (c : Addr) (q : XLs) : IP :=
  iprop(bytesAt c rwPerm (bytesOf 16 q.v0) ∗ ptsN (c + 16#64) (.own 1) rwPerm 8 q.b ∗
    ptsN (c + 24#64) (.own 1) rwPerm 4 q.ln ∗ xtkF (c + 32#64) q.t1 ∗ xtkF (c + 80#64) q.t2)

private theorem xf_b16 (V : BitVec 128) :
    bytesOf 16 V = bytesOf 8 (V.extractLsb' 0 64) ++ bytesOf 8 (V.extractLsb' 64 64) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem xf_join16 (a : Addr) (lo hi : BitVec 64) :
    ptsN a (.own 1) rwPerm 8 lo ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 hi ⊣⊢
      bytesAt a rwPerm (bytesOf 16 ((hi ++ lo : BitVec 128))) := by
  rw [xf_b16, ptsN_eq_bytes 8, ptsN_eq_bytes 8]
  have e1 : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by bv_decide
  have e2 : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by bv_decide
  rw [e1, e2]
  have := bytesQ_append (dq := .own 1) (p := rwPerm) (bytesOf 8 lo) (bytesOf 8 hi) a
  simp only [bytesOf_length] at this
  exact this.symm

theorem xf_split16 (a : Addr) (v : BitVec 128) :
    bytesAt a rwPerm (bytesOf 16 v) ⊣⊢
      ptsN a (.own 1) rwPerm 8 (v.extractLsb' 0 64) ∗
        ptsN (a + 8#64) (.own 1) rwPerm 8 (v.extractLsb' 64 64) := by
  have h : v = (v.extractLsb' 64 64 ++ v.extractLsb' 0 64 : BitVec 128) := by bv_decide
  conv => lhs; rw [h]
  exact (xf_join16 a _ _).symm

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem xf_tk_open {a src : Addr} {bs : List Byte} {t : Tok} :
    tokAtX a src bs t ⊢ ∃ x, xtkOk src bs x ∗ xtkF a x := by
  iintro H
  ihave ⟨%hb, K, P1, X, Ln, Li, Nm, St, Sl, P2, D⟩ := tokAtX_eq.1 $$ H
  ihave LL := (spec_join (a + 16#64) (BitVec.ofNat 32 t.len) t.line).1 $$ [Ln Li]
  · iframe Ln; iapply ptsN_cong (by bv_omega) rfl $$ Li
  unfold xtkOk
  iexists ⟨t.kind, src + BitVec.ofNat 64 t.off, xfLL t, t.num, t.str, BitVec.ofNat 32 t.sb.length⟩
  isplitr [K P1 X LL Nm St Sl P2]
  · iexists t
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hb⟩
    iexact D
  simp only [xtkF, xfLL]
  iframe

theorem xf_tk_close {a src : Addr} {bs : List Byte} {x : XTk} :
    xtkOk src bs x ∗ xtkF a x ⊢ ∃ t, tokAtX a src bs t := by
  rcases x with ⟨k, o, ll, nm, st, sl⟩
  unfold xtkOk
  simp only [xtkF]
  iintro ⟨⟨%t, %⟨hk, ho, hll, hnm, hst, hsl, hb⟩, D⟩, K, P1, X, LL, Nm, St, Sl, P2⟩
  subst hk ho hll hnm hst hsl
  unfold xfLL
  ihave ⟨Ln, Li⟩ := (spec_join (a + 16#64) (BitVec.ofNat 32 t.len) t.line).2 $$ LL
  iexists t
  iapply tokAtX_eq.2
  isplitr; · ipureintro; exact hb
  iframe K P1 X Ln
  isplitl [Li]; · iapply ptsN_cong (by bv_omega) rfl $$ Li
  iframe

theorem xf_ls_open {c src : Addr} {bs : List Byte} :
    cTkX c src bs ∗ cxX c ⊢ ∃ q, xlsOk src bs q ∗ xlsF c q := by
  unfold cxX xlsOk
  iintro ⟨HT, ⟨%a, A⟩, ⟨%b, B⟩⟩
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTkX_eq.1 $$ HT
  unfold lxAt
  icases HL with ⟨%ho, L8, L24⟩
  ihave ⟨%x1, O1, F1⟩ := xf_tk_open $$ T1
  ihave ⟨%x2, O2, F2⟩ := xf_tk_open $$ T2
  ihave V := (xf_join16 c a (src + BitVec.ofNat 64 o)).1 $$ [A L8]
  · iframe
  iexists ⟨(src + BitVec.ofNat 64 o ++ a : BitVec 128), b, ln, x1, x2⟩
  isplitr [V B L24 F1 F2]
  · iexists o
    isplitr; · ipureintro; exact ⟨ho, by
      have : ∀ x y : BitVec 64, (x ++ y : BitVec 128).extractLsb' 64 64 = x := by
        intro x y; bv_decide
      exact this _ _⟩
    iframe
  simp only [xlsF]
  iframe

theorem xf_ls_close {c src : Addr} {bs : List Byte} {q : XLs} :
    xlsOk src bs q ∗ xlsF c q ⊢ cTkX c src bs ∗ cxX c := by
  unfold xlsOk
  iintro ⟨⟨%o, %⟨ho, hv⟩, O1, O2⟩, V, B, L24, F1, F2⟩
  ihave ⟨A, L8⟩ := (xf_split16 c q.v0).1 $$ V
  rw [hv]
  ihave ⟨%t1, T1⟩ := xf_tk_close $$ [O1 F1]
  · iframe
  ihave ⟨%t2, T2⟩ := xf_tk_close $$ [O2 F2]
  · iframe
  isplitr [A B]
  · iapply cTkX_eq.2
    iexists o, q.ln, t1, t2
    iframe T1 T2
    unfold lxAt
    iframe
    ipureintro; exact ho
  unfold cxX
  isplitl [A]
  · iexists _; iexact A
  iexists _; iexact B

end

theorem xf_peel {a b : Addr} (k : Nat) (hb : b = a + 8#64) :
    slots a (k + 1) ⊢ (∃ w : BitVec 64, bytesAt a rwPerm (bytesOf 8 w)) ∗ slots b k := by
  subst hb
  iintro H
  ihave ⟨⟨%w, H1⟩, H⟩ := slots_succ.1 $$ H
  rw [ptsN_eq_bytes 8 a w]
  iframe H
  iexists w; iexact H1

theorem xf_cut {a b : Addr} (n m k : Nat) (hk : n + m = k) (hb : b = a + BitVec.ofNat 64 n)
    {z : BitVec (8 * k)} :
    bytesAt a rwPerm (bytesOf k z) ⊢
      ∃ (x : BitVec (8 * n)) (y : BitVec (8 * m)), bytesAt a rwPerm (bytesOf n x) ∗
        bytesAt b rwPerm (bytesOf m y) := by
  subst hb
  iintro H
  ihave ⟨%x, %L, %⟨-, hL⟩, A, B⟩ := bytes_cut n m (by rw [bytesOf_length]; omega) $$ H
  obtain ⟨y, hy⟩ := bytesOf_surj (n := m) hL
  iexists x, y
  rw [hy]
  iframe

theorem xf_glue {a b : Addr} (n m k : Nat) (hk : n + m = k) (hb : b = a + BitVec.ofNat 64 n)
    {x : BitVec (8 * n)} {y : BitVec (8 * m)} :
    bytesAt a rwPerm (bytesOf n x) ∗ bytesAt b rwPerm (bytesOf m y) ⊢
      ∃ z : BitVec (8 * k), bytesAt a rwPerm (bytesOf k z) := by
  subst hb
  obtain ⟨z, hz⟩ := bytesOf_surj (n := k) (bs := bytesOf n x ++ bytesOf m y) (by simp; omega)
  iintro H
  ihave H := bytes_app.2 $$ H
  iexists z; rw [hz]; iexact H

theorem xf_slot1 {a : Addr} {w : BitVec (8 * 8)} : bytesAt a rwPerm (bytesOf 8 w) ⊢ slots a 1 := by
  iintro H
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

/-- Snapshot S in the frame at `r` (`t1.ll` is kept in R15). -/
def snS (r : Addr) (q : XLs) : IP :=
  iprop(bytesAt (r + 176#64) rwPerm (bytesOf 16 q.v0) ∗
    bytesAt (r + 136#64) rwPerm (bytesOf 8 q.b) ∗
    bytesAt (r + 60#64) rwPerm (bytesOf 4 q.ln) ∗
    bytesAt (r + 64#64) rwPerm (bytesOf 4 q.t1.k) ∗
    bytesAt (r + 144#64) rwPerm (bytesOf 8 q.t1.o) ∗
    bytesAt (r + 160#64) rwPerm (bytesOf 8 q.t1.nm) ∗
    bytesAt (r + 16#64) rwPerm (bytesOf 8 q.t1.st) ∗
    bytesAt (r + 120#64) rwPerm (bytesOf 4 q.t1.sl) ∗
    bytesAt (r + 172#64) rwPerm (bytesOf 4 q.t2.k) ∗
    bytesAt (r + 24#64) rwPerm (bytesOf 8 q.t2.o) ∗
    bytesAt (r + 200#64) rwPerm (bytesOf 8 q.t2.ll) ∗
    bytesAt r rwPerm (bytesOf 8 q.t2.nm) ∗
    bytesAt (r + 152#64) rwPerm (bytesOf 8 q.t2.st) ∗
    bytesAt (r + 12#64) rwPerm (bytesOf 4 q.t2.sl))

/-- Snapshot T in the frame at `r` (`t1.k` is kept in R14D). -/
def snT (r : Addr) (q : XLs) : IP :=
  iprop(bytesAt (r + 32#64) rwPerm (bytesOf 16 q.v0) ∗
    bytesAt (r + 96#64) rwPerm (bytesOf 8 q.b) ∗
    bytesAt (r + 168#64) rwPerm (bytesOf 4 q.ln) ∗
    bytesAt (r + 128#64) rwPerm (bytesOf 8 q.t1.o) ∗
    bytesAt (r + 192#64) rwPerm (bytesOf 8 q.t1.ll) ∗
    bytesAt (r + 80#64) rwPerm (bytesOf 8 q.t1.nm) ∗
    bytesAt (r + 72#64) rwPerm (bytesOf 8 q.t1.st) ∗
    bytesAt (r + 68#64) rwPerm (bytesOf 4 q.t1.sl) ∗
    bytesAt (r + 56#64) rwPerm (bytesOf 4 q.t2.k) ∗
    bytesAt (r + 48#64) rwPerm (bytesOf 8 q.t2.o) ∗
    bytesAt (r + 112#64) rwPerm (bytesOf 8 q.t2.ll) ∗
    bytesAt (r + 88#64) rwPerm (bytesOf 8 q.t2.nm) ∗
    bytesAt (r + 104#64) rwPerm (bytesOf 8 q.t2.st) ∗
    bytesAt (r + 124#64) rwPerm (bytesOf 4 q.t2.sl))

theorem xf_fopen (r : Addr) :
    slots r 26 ⊢ word4 (r + 8#64) ∗ (∃ q, snS r q) ∗ ∃ q, snT r q := by
  iintro H
  ihave ⟨⟨%w0, C0⟩, H⟩ := xf_peel (a := r) (b := (r + 8#64)) 25 (by bv_omega) $$ H
  ihave ⟨⟨%w1, C1⟩, H⟩ := xf_peel (a := (r + 8#64)) (b := (r + 16#64)) 24 (by bv_omega) $$ H
  ihave ⟨⟨%w2, C2⟩, H⟩ := xf_peel (a := (r + 16#64)) (b := (r + 24#64)) 23 (by bv_omega) $$ H
  ihave ⟨⟨%w3, C3⟩, H⟩ := xf_peel (a := (r + 24#64)) (b := (r + 32#64)) 22 (by bv_omega) $$ H
  ihave ⟨⟨%w4, C4⟩, H⟩ := xf_peel (a := (r + 32#64)) (b := (r + 40#64)) 21 (by bv_omega) $$ H
  ihave ⟨⟨%w5, C5⟩, H⟩ := xf_peel (a := (r + 40#64)) (b := (r + 48#64)) 20 (by bv_omega) $$ H
  ihave ⟨⟨%w6, C6⟩, H⟩ := xf_peel (a := (r + 48#64)) (b := (r + 56#64)) 19 (by bv_omega) $$ H
  ihave ⟨⟨%w7, C7⟩, H⟩ := xf_peel (a := (r + 56#64)) (b := (r + 64#64)) 18 (by bv_omega) $$ H
  ihave ⟨⟨%w8, C8⟩, H⟩ := xf_peel (a := (r + 64#64)) (b := (r + 72#64)) 17 (by bv_omega) $$ H
  ihave ⟨⟨%w9, C9⟩, H⟩ := xf_peel (a := (r + 72#64)) (b := (r + 80#64)) 16 (by bv_omega) $$ H
  ihave ⟨⟨%w10, C10⟩, H⟩ := xf_peel (a := (r + 80#64)) (b := (r + 88#64)) 15 (by bv_omega) $$ H
  ihave ⟨⟨%w11, C11⟩, H⟩ := xf_peel (a := (r + 88#64)) (b := (r + 96#64)) 14 (by bv_omega) $$ H
  ihave ⟨⟨%w12, C12⟩, H⟩ := xf_peel (a := (r + 96#64)) (b := (r + 104#64)) 13 (by bv_omega) $$ H
  ihave ⟨⟨%w13, C13⟩, H⟩ := xf_peel (a := (r + 104#64)) (b := (r + 112#64)) 12 (by bv_omega) $$ H
  ihave ⟨⟨%w14, C14⟩, H⟩ := xf_peel (a := (r + 112#64)) (b := (r + 120#64)) 11 (by bv_omega) $$ H
  ihave ⟨⟨%w15, C15⟩, H⟩ := xf_peel (a := (r + 120#64)) (b := (r + 128#64)) 10 (by bv_omega) $$ H
  ihave ⟨⟨%w16, C16⟩, H⟩ := xf_peel (a := (r + 128#64)) (b := (r + 136#64)) 9 (by bv_omega) $$ H
  ihave ⟨⟨%w17, C17⟩, H⟩ := xf_peel (a := (r + 136#64)) (b := (r + 144#64)) 8 (by bv_omega) $$ H
  ihave ⟨⟨%w18, C18⟩, H⟩ := xf_peel (a := (r + 144#64)) (b := (r + 152#64)) 7 (by bv_omega) $$ H
  ihave ⟨⟨%w19, C19⟩, H⟩ := xf_peel (a := (r + 152#64)) (b := (r + 160#64)) 6 (by bv_omega) $$ H
  ihave ⟨⟨%w20, C20⟩, H⟩ := xf_peel (a := (r + 160#64)) (b := (r + 168#64)) 5 (by bv_omega) $$ H
  ihave ⟨⟨%w21, C21⟩, H⟩ := xf_peel (a := (r + 168#64)) (b := (r + 176#64)) 4 (by bv_omega) $$ H
  ihave ⟨⟨%w22, C22⟩, H⟩ := xf_peel (a := (r + 176#64)) (b := (r + 184#64)) 3 (by bv_omega) $$ H
  ihave ⟨⟨%w23, C23⟩, H⟩ := xf_peel (a := (r + 184#64)) (b := (r + 192#64)) 2 (by bv_omega) $$ H
  ihave ⟨⟨%w24, C24⟩, H⟩ := xf_peel (a := (r + 192#64)) (b := (r + 200#64)) 1 (by bv_omega) $$ H
  ihave ⟨⟨%w25, C25⟩, -⟩ := xf_peel (a := (r + 200#64)) (b := (r + 208#64)) 0 (by bv_omega) $$ H
  ihave ⟨%l1, %h1, C1, D1⟩ := xf_cut 4 4 8 rfl (a := (r + 8#64)) (b := (r + 12#64)) (by bv_omega) $$ C1
  ihave ⟨%z4, C4⟩ := xf_glue 8 8 16 rfl (a := (r + 32#64)) (b := (r + 40#64)) (by bv_omega) $$ [C4 C5]
  · iframe
  ihave ⟨%l7, %h7, C7, D7⟩ := xf_cut 4 4 8 rfl (a := (r + 56#64)) (b := (r + 60#64)) (by bv_omega) $$ C7
  ihave ⟨%l8, %h8, C8, D8⟩ := xf_cut 4 4 8 rfl (a := (r + 64#64)) (b := (r + 68#64)) (by bv_omega) $$ C8
  ihave ⟨%l15, %h15, C15, D15⟩ := xf_cut 4 4 8 rfl (a := (r + 120#64)) (b := (r + 124#64)) (by bv_omega) $$ C15
  ihave ⟨%l21, %h21, C21, D21⟩ := xf_cut 4 4 8 rfl (a := (r + 168#64)) (b := (r + 172#64)) (by bv_omega) $$ C21
  ihave ⟨%z22, C22⟩ := xf_glue 8 8 16 rfl (a := (r + 176#64)) (b := (r + 184#64)) (by bv_omega) $$ [C22 C23]
  · iframe
  isplitl [C1]; · iexists _; iapply ptsN_of_bytes $$ C1
  isplitl [C22 C17 D7 C8 C18 C20 C2 C15 D21 C3 C25 C0 C19 D1]
  · iexists ⟨z22, w17, h7, ⟨l8, w18, 0, w20, w2, l15⟩, ⟨h21, w3, w25, w0, w19, h1⟩⟩
    unfold snS; iframe
  iexists ⟨z4, w12, l21, ⟨0, w16, w24, w10, w9, h8⟩, ⟨l7, w6, w14, w11, w13, h15⟩⟩
  unfold snT; iframe

theorem xf_fclose (r : Addr) (q q' : XLs) :
    word4 (r + 8#64) ∗ snS r q ∗ snT r q' ⊢ slots r 26 := by
  unfold snS snT
  iintro ⟨⟨%x8, S8⟩, ⟨S176, S136, S60, S64, S144, S160, S16, S120, S172, S24, S200, S0, S152, S12⟩, ⟨T32, T96, T168, T128, T192, T80, T72, T68, T56, T48, T112, T88, T104, T124⟩⟩
  rw [ptsN_eq_bytes 4 (r + 8#64)]
  ihave S0 := xf_slot1 $$ S0
  ihave H := S0
  ihave ⟨%g1, W1⟩ := xf_glue 4 4 8 rfl (a := (r + 8#64)) (b := (r + 12#64)) (by bv_omega) $$ [S8 S12]
  · iframe
  ihave W1 := xf_slot1 $$ W1
  ihave H := slots_cat (a := r) 1 1 (by bv_omega) $$ H W1
  ihave S16 := xf_slot1 $$ S16
  ihave H := slots_cat (a := r) 2 1 (by bv_omega) $$ H S16
  ihave S24 := xf_slot1 $$ S24
  ihave H := slots_cat (a := r) 3 1 (by bv_omega) $$ H S24
  ihave ⟨%a4, %b4, W4, W5⟩ := xf_cut 8 8 16 rfl (a := (r + 32#64)) (b := (r + 40#64)) (by bv_omega) $$ T32
  ihave W4 := xf_slot1 $$ W4
  ihave H := slots_cat (a := r) 4 1 (by bv_omega) $$ H W4
  ihave W5 := xf_slot1 $$ W5
  ihave H := slots_cat (a := r) 5 1 (by bv_omega) $$ H W5
  ihave T48 := xf_slot1 $$ T48
  ihave H := slots_cat (a := r) 6 1 (by bv_omega) $$ H T48
  ihave ⟨%g7, W7⟩ := xf_glue 4 4 8 rfl (a := (r + 56#64)) (b := (r + 60#64)) (by bv_omega) $$ [T56 S60]
  · iframe
  ihave W7 := xf_slot1 $$ W7
  ihave H := slots_cat (a := r) 7 1 (by bv_omega) $$ H W7
  ihave ⟨%g8, W8⟩ := xf_glue 4 4 8 rfl (a := (r + 64#64)) (b := (r + 68#64)) (by bv_omega) $$ [S64 T68]
  · iframe
  ihave W8 := xf_slot1 $$ W8
  ihave H := slots_cat (a := r) 8 1 (by bv_omega) $$ H W8
  ihave T72 := xf_slot1 $$ T72
  ihave H := slots_cat (a := r) 9 1 (by bv_omega) $$ H T72
  ihave T80 := xf_slot1 $$ T80
  ihave H := slots_cat (a := r) 10 1 (by bv_omega) $$ H T80
  ihave T88 := xf_slot1 $$ T88
  ihave H := slots_cat (a := r) 11 1 (by bv_omega) $$ H T88
  ihave T96 := xf_slot1 $$ T96
  ihave H := slots_cat (a := r) 12 1 (by bv_omega) $$ H T96
  ihave T104 := xf_slot1 $$ T104
  ihave H := slots_cat (a := r) 13 1 (by bv_omega) $$ H T104
  ihave T112 := xf_slot1 $$ T112
  ihave H := slots_cat (a := r) 14 1 (by bv_omega) $$ H T112
  ihave ⟨%g15, W15⟩ := xf_glue 4 4 8 rfl (a := (r + 120#64)) (b := (r + 124#64)) (by bv_omega) $$ [S120 T124]
  · iframe
  ihave W15 := xf_slot1 $$ W15
  ihave H := slots_cat (a := r) 15 1 (by bv_omega) $$ H W15
  ihave T128 := xf_slot1 $$ T128
  ihave H := slots_cat (a := r) 16 1 (by bv_omega) $$ H T128
  ihave S136 := xf_slot1 $$ S136
  ihave H := slots_cat (a := r) 17 1 (by bv_omega) $$ H S136
  ihave S144 := xf_slot1 $$ S144
  ihave H := slots_cat (a := r) 18 1 (by bv_omega) $$ H S144
  ihave S152 := xf_slot1 $$ S152
  ihave H := slots_cat (a := r) 19 1 (by bv_omega) $$ H S152
  ihave S160 := xf_slot1 $$ S160
  ihave H := slots_cat (a := r) 20 1 (by bv_omega) $$ H S160
  ihave ⟨%g21, W21⟩ := xf_glue 4 4 8 rfl (a := (r + 168#64)) (b := (r + 172#64)) (by bv_omega) $$ [T168 S172]
  · iframe
  ihave W21 := xf_slot1 $$ W21
  ihave H := slots_cat (a := r) 21 1 (by bv_omega) $$ H W21
  ihave ⟨%a22, %b22, W22, W23⟩ := xf_cut 8 8 16 rfl (a := (r + 176#64)) (b := (r + 184#64)) (by bv_omega) $$ S176
  ihave W22 := xf_slot1 $$ W22
  ihave H := slots_cat (a := r) 22 1 (by bv_omega) $$ H W22
  ihave W23 := xf_slot1 $$ W23
  ihave H := slots_cat (a := r) 23 1 (by bv_omega) $$ H W23
  ihave T192 := xf_slot1 $$ T192
  ihave H := slots_cat (a := r) 24 1 (by bv_omega) $$ H T192
  ihave S200 := xf_slot1 $$ S200
  ihave H := slots_cat (a := r) 25 1 (by bv_omega) $$ H S200
  iexact H

/-- The lexer state's fields at `c` as bytes at flat addresses. -/
abbrev xlsB (c : Addr) (q : XLs) : IP :=
  iprop(bytesAt c rwPerm (bytesOf 16 q.v0) ∗ bytesAt (c + 16#64) rwPerm (bytesOf 8 q.b) ∗
    bytesAt (c + 24#64) rwPerm (bytesOf 4 q.ln) ∗
    bytesAt (c + 32#64) rwPerm (bytesOf 4 q.t1.k) ∗ word4 (c + 36#64) ∗
    bytesAt (c + 40#64) rwPerm (bytesOf 8 q.t1.o) ∗ bytesAt (c + 48#64) rwPerm (bytesOf 8 q.t1.ll) ∗
    bytesAt (c + 56#64) rwPerm (bytesOf 8 q.t1.nm) ∗ bytesAt (c + 64#64) rwPerm (bytesOf 8 q.t1.st) ∗
    bytesAt (c + 72#64) rwPerm (bytesOf 4 q.t1.sl) ∗ word4 (c + 76#64) ∗
    bytesAt (c + 80#64) rwPerm (bytesOf 4 q.t2.k) ∗ word4 (c + 84#64) ∗
    bytesAt (c + 88#64) rwPerm (bytesOf 8 q.t2.o) ∗ bytesAt (c + 96#64) rwPerm (bytesOf 8 q.t2.ll) ∗
    bytesAt (c + 104#64) rwPerm (bytesOf 8 q.t2.nm) ∗ bytesAt (c + 112#64) rwPerm (bytesOf 8 q.t2.st) ∗
    bytesAt (c + 120#64) rwPerm (bytesOf 4 q.t2.sl) ∗ word4 (c + 124#64))

theorem xls_flat (c : Addr) (q : XLs) : xlsF c q ⊣⊢ xlsB c q := by
  simp only [xlsF, xtkF, xlsB, ptsN_eq_bytes, BitVec.add_assoc, BitVec.reduceAdd]
  constructor
  · iintro ⟨A0, A1, A2, ⟨B0, B1, B2, B3, B4, B5, B6, B7⟩, C0, C1, C2, C3, C4, C5, C6, C7⟩
    iframe
  · iintro ⟨A0, A1, A2, B0, B1, B2, B3, B4, B5, B6, B7, C0, C1, C2, C3, C4, C5, C6, C7⟩
    iframe

/-- The `for` statement's pending jump to the exit (`-1` if none). -/
def xfCj : Option Nat → BitVec 32
  | none => 0xffffffff#32
  | some p => BitVec.ofNat 32 p

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- A statement's state besides the lexer fields. -/
abbrev xfRs (fa c s : Addr) (e : Em) (ls : List Loc) (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e ∗
    lvCs s e ∗ lcAt s ls e.nlocals ∗ nestAt c n ∗ tlAt s tb ∗ lpAt s L)

theorem xf_st_open {fa c src : Addr} {bs : List Byte} {s : Addr} {e : Em} {ls : List Loc}
    {L : List Lp} {n : Nat} {tb : BitVec 8} :
    xstSt fa c src bs s e ls L n tb ⊢ (∃ q, xlsOk src bs q ∗ xlsB c q) ∗ xfRs fa c s e ls L n tb := by
  unfold xstSt pStX
  iintro ⟨HW, HGl, HV, ⟨HT, Hfs, HE, Hcs, Hlc⟩, HN, HTl, HLp, HX⟩
  ihave ⟨%q, O, F⟩ := xf_ls_open $$ [HT HX]
  · iframe
  isplitl [O F]
  · iexists q; iframe O; iapply (xls_flat c q).1 $$ F
  unfold xfRs; iframe

theorem xf_st_close {fa c src : Addr} {bs : List Byte} {s : Addr} {e : Em} {ls : List Loc}
    {L : List Lp} {n : Nat} {tb : BitVec 8} {q : XLs} :
    xlsOk src bs q ∗ xlsB c q ∗ xfRs fa c s e ls L n tb ⊢ xstSt fa c src bs s e ls L n tb := by
  unfold xstSt pStX
  iintro ⟨O, F, HW, HGl, HV, Hfs, HE, Hcs, Hlc, HN, HTl, HLp⟩
  ihave F := (xls_flat c q).2 $$ F
  ihave ⟨HT, HX⟩ := xf_ls_close $$ [O F]
  · iframe
  iframe

end

end SafeJIT.X86.Sep
