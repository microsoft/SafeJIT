/-
`statement_inner` (`0x404080`): `for`: the lexer-state snapshots.  The `for` statement saves the
lexer state (`c+0`…`c+0x80`) field by field into its frame twice ("S" before skipping the update
clause, "T" after the body) and restores it later; for memory safety only the validity of the
saved state matters.
-/
import SafeJITX86.Sep.CompStiO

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

end SafeJIT.X86.Sep
