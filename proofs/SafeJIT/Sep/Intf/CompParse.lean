import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompInc
import SafeJIT.Sep.Intf.CompConst
import SafeJIT.Sep.Intf.CompLocals
import SafeJIT.Sep.Intf.Globals
import SafeJIT.Sep.Intf.CompTok

/-! The interface of `SafeJIT.Sep.CompParse`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-- The expression parser's state at the compiler `c`: the tokens, `c->fs = s`, and the
`FnState` at `s` with the emitter `e`, its constants, and the locals `ls` (`e.nlocals` slots). -/
def pSt (c src : Addr) (bs : List Byte) (s : Addr) (e : Em) (ls : List Loc) : IP :=
  iprop(cTk c src bs ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e ∗
    (∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs e.nics) ∗ lcAt s ls e.nlocals)
/-- `c->nesting = n`. -/
abbrev nestAt (c : Addr) (n : Nat) : IP := ptsN (c + 136#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n)
/-- The native stack (in words) `parse_prec_inner` needs at nesting `n`: a `parse_prec_inner`
frame (`24` words), a `primary_postfix` frame (`20` words), and the `object_literal` and
`parse_prec` frames (`10` words) per level up to `1000`, and room for the leaves. -/
def ppW (n : Nat) : Nat := 54 * (1001 - n) + 260
/-- The facts every parser function assumes about its environment. -/
def pEnv (x : Nat → BitVec 64) (src : Addr) (bs : List Byte) (s : Addr) (w : Nat) : Prop :=
  x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * w ≤ (x 2).toNat ∧ (x 10).toNat % 8 = 0 ∧
    s.toNat % 8 = 0 ∧ bs.length ≤ 2 ^ 30 ∧ 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64
/-- What an expression leaves: `e'` extends `e`, keeps the invariant with the open jumps `opn`,
and has `k` more values on the stack; `emit_pop`'s first peephole is safe unless `k = 0`. -/
def ExprOk (e e' : Em) (opn : List (Nat × Nat)) (k : Nat) : Prop :=
  e.Ext e' ∧ e'.Inv opn ∧ e'.sp = e.sp + k ∧ e'.nlocals = e.nlocals ∧ e.PS e'
/-- The continuation of `parse_prec_inner`. -/
abbrev ppiK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ x' f' e', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ ExprOk e e' opn 1⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
    pSt (x 10) src bs s e' ls -∗ nestAt (x 10) n -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- The specification of `parse_prec_inner(c, prec)` (`40002114`) at nesting `n ≤ 1000`: it
parses an expression and emits code for it. -/
def PPI : IP := iprop(□ ∀ (x f : Nat → BitVec 64) (Φ : Byte → IP) (pm : Perm) (fa : Addr)
    (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e : Em) (opn : List (Nat × Nat))
    (ls : List Loc) (n prec : Nat),
  ⌜pEnv x src bs s (ppW n) ∧ x 11 = BitVec.ofNat 64 prec ∧ prec ≤ 13 ∧ n ≤ 1000 ∧ e.Inv opn⌝ -∗
  □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
  slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
  pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
  WP (AExpr.run ⟨&parse_prec_inner#64, x, f⟩) {{ Φ }})
instance : Persistent (PPI (G := G) (HG := HG)) := by unfold PPI; infer_instance
/-- The stack effect of loading an lvalue of kind `kd`. -/
def lvW (kd : BitVec 32) : Nat := if kd = 0#32 then 1 else if kd = 3#32 then 2 else if kd = 4#32 then 1 else 0
/-- The lvalue `primary_postfix` returns in `a0`: kind `kd` and index `i`, valid for `e`. -/
def LvOk (r : BitVec 64) (e : Em) (kd : BitVec 32) (i : Nat) : Prop :=
  r.extractLsb' 0 32 = kd ∧ r.extractLsb' 32 32 = BitVec.ofNat 32 i ∧ i < 2 ^ 16 ∧
    (kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32 ∨ kd = 4#32) ∧ (kd = 1#32 → i < e.nlocals) ∧
    (kd = 2#32 → i < 4096)
/-- The continuation of `primary_postfix`. -/
abbrev ppK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ x' f' e' kd i, ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ ExprOk e e' opn (lvW kd) ∧
      LvOk (x' 10) e' kd i⌝ -∗ □ lvPN kd i -∗
    slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 24) -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pSt (x 10) src bs s e' ls -∗ nestAt (x 10) n -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
omit G HG in
theorem ppW_succ {n : Nat} (h : n ≤ 1000) : ppW (n + 1) + 54 = ppW n := by unfold ppW; omega
omit G HG in
theorem ppW_ge (n : Nat) : 260 ≤ ppW n := by unfold ppW; omega
/-! ## `primary_postfix`'s body -/

/-- The registers `primary_postfix` changes: `ra`, `sp`, `s0`-`s8` and the caller-saved ones. -/
abbrev ppL : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: callerSaved
/-- `primary_postfix`'s body registers: `sp` is lowered by its frame and `s0 = c`. -/
def PPR (x v : Nat → BitVec 64) : Prop := Clobbers x v ppL ∧ v 2 = x 2 - 160 ∧ v 8 = x 10
/-- The callee-saved FP registers but `fs0` are kept. -/
def FB (f g : Nat → BitVec 64) : Prop := ∀ r, (r = 9 ∨ (18 ≤ r ∧ r ≤ 27)) → g r = f r
omit G HG in
theorem ppr_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : PPR x v) (hj : j ∈ ppL)
    (h2 : j ≠ 2) (h8 : j ≠ 8) : PPR x (updX v j w) := by
  obtain ⟨hc, e2, e8⟩ := h
  refine ⟨clob_upd hc hj, ?_, ?_⟩ <;> simp only [updX] <;>
    (rw [if_neg (by omega)]; assumption)
omit G HG in
theorem ppr_clob {x v v' : Nat → BitVec 64} (h : PPR x v) (hc : Clobbers v v' callerSaved) : PPR x v' := by
  obtain ⟨h1, e2, e8⟩ := h
  refine ⟨h1.trans (hc.mono fun j hj => by simp only [List.mem_cons] at hj ⊢; simp [hj]), ?_, ?_⟩
  · rw [hc 2 (by decide)]; exact e2
  · rw [hc 8 (by decide)]; exact e8
omit G HG in
theorem PPR.r0 {x v : Nat → BitVec 64} (h : PPR x v) (hx0 : x 0 = 0) : v 0 = 0 :=
  (h.1 0 (by decide)).trans hx0
omit G HG in
theorem PPR.r3 {x v : Nat → BitVec 64} (h : PPR x v) (hgp : x 3 = gpAddr) : v 3 = gpAddr :=
  (h.1 3 (by decide)).trans hgp
macro "pp_tac" : tactic => `(tactic| (repeat (refine ppr_upd ?_ (by decide) (by decide) (by decide)))
  <;> first
    | assumption
    | exact ppr_clob (by assumption) (by assumption))
omit G HG in
theorem FB.keep {f g g' : Nat → BitVec 64} (h : FB f g) (h' : FKeep g g') : FB f g' :=
  fun r hr => (h' r (by omega)).trans (h r hr)
omit G HG in
theorem FB.upd {f g : Nat → BitVec 64} (h : FB f g) {j : Nat} (hj : j = 8 ∨ j = 10) (w : BitVec 64) :
    FB f (updF g j w) := fun r hr => by simp only [updF]; rw [if_neg (by omega)]; exact h r hr
omit G HG in
theorem FB.fin {f g : Nat → BitVec 64} (h : FB f g) : FKeep f (updF g 8 (f 8)) := fun r hr => by
  simp only [updF]; by_cases e : r = 8
  · subst e; simp
  · rw [if_neg e]; exact h r (by omega)
/-- `primary_postfix`'s frame at `x 2 - 160`: the `lex` buffer, the `lv` spill, two free words,
`fs0` and the saved registers. -/
abbrev ppFr (x f : Nat → BitVec 64) : IP :=
  iprop(tokW (x 2 - 160) ∗ (∃ a, sv (x 2 - 112) a) ∗ slots (x 2 - 104) 2 ∗ sv (x 2 - 88) (f 8) ∗
    sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗
    sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))
omit HG in
theorem pp_unframe (s : Addr) : slots (s - 160) 20 ⊢
    tokW (s - 160) ∗ (∃ a, sv (s - 112) a) ∗ slots (s - 104) 2 ∗ (∃ a, sv (s - 88) a) ∗
      (∃ a, sv (s - 80) a) ∗ (∃ a, sv (s - 72) a) ∗ (∃ a, sv (s - 64) a) ∗ (∃ a, sv (s - 56) a) ∗
      (∃ a, sv (s - 48) a) ∗ (∃ a, sv (s - 40) a) ∗ (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗
      (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  iintro H
  ihave ⟨H6, H⟩ := (slots_split (a := s - 160) (b := s - 112) 6 14 (by bv_omega)).1 $$ H
  ihave H6 := (slots_tokW _).1 $$ H6
  iframe H6
  ihave ⟨H1, H⟩ := (slots_split (a := s - 112) (b := s - 104) 1 13 (by bv_omega)).1 $$ H
  ihave ⟨H2, H⟩ := (slots_split (a := s - 104) (b := s - 88) 2 11 (by bv_omega)).1 $$ H
  ihave ⟨H3, H⟩ := (slots_split (a := s - 88) (b := s - 80) 1 10 (by bv_omega)).1 $$ H
  ihave ⟨H4, H⟩ := (slots_split (a := s - 80) (b := s - 72) 1 9 (by bv_omega)).1 $$ H
  iframe H2
  simp only [slots]
  rw [show s - 72 + 8 = s - 64 by bv_omega, show s - 64 + 8 = s - 56 by bv_omega,
    show s - 56 + 8 = s - 48 by bv_omega, show s - 48 + 8 = s - 40 by bv_omega,
    show s - 40 + 8 = s - 32 by bv_omega, show s - 32 + 8 = s - 24 by bv_omega,
    show s - 24 + 8 = s - 16 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨H1, -⟩ := H1
  ihave ⟨H3, -⟩ := H3
  ihave ⟨H4, -⟩ := H4
  ihave ⟨A0, A1, A2, A3, A4, A5, A6, A7, A8, -⟩ := H
  iframe
/-- The stack below `primary_postfix`'s frame. -/
abbrev ppLo (x : Nat → BitVec 64) (n : Nat) : IP :=
  slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 44)
omit G HG in
theorem ppW_le (n : Nat) : ppW n ≤ 54 * 1001 + 260 := by unfold ppW; omega
omit HG in
/-- Carve `k` words for a callee off the top of the stack below the frame. -/
theorem pp_carve {x : Nat → BitVec 64} {n : Nat} (k : Nat) (hk : k ≤ 216)
    (_hs : 8 * (ppW n - 24) ≤ (x 2).toNat) :
    ppLo x n ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 44 - k) ∗
      slots (x 2 - 160 - BitVec.ofNat 64 (8 * k)) k := by
  have h1 := ppW_ge n
  have h2 := ppW_le n
  exact slots_split_top k (by omega) (by bv_omega)
/-- The resources `primary_postfix` holds in its body (besides the parser state). -/
abbrev ppBd (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(ppLo x n ∗ ppFr x f ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ nestAt (x 10) n ∗
    ppK x f Φ fa src bs s e opn ls n)
section pp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * (ppW n - 24) ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

/-- `400017c8`: return the lvalue in `s2`. -/
spec_theorem pp_ret {v g : Nat → BitVec 64} {e' : Em} {kd : BitVec 32} {i : Nat} (R : PPR x v) (hF : FB f g)
    (hok : ExprOk e e' opn (lvW kd)) (hlv : LvOk (v 18) e' kd i) :
    ⊢ textCode -∗ □ lvPN kd i -∗ ppBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&primary_postfix+0xc0#64, v, g⟩) {{ Φ }}

/-- `syntax_error(s)` from the body, with the literal `s` at offset `j` of the read-only data. -/
spec_theorem pp_se_lit {v g : Nat → BitVec 64} (j : Nat) (sm : List Byte) (h2 : v 2 = x 2 - 160)
    (hv0 : v 0 = 0) (hv3 : v 3 = gpAddr) (h10 : v 10 = &_etext#64 + BitVec.ofNat 64 j)
    (h : (postText.drop j).take (sm.length + 1) = sm ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ sm)
    (h37 : 37 ∉ sm) (hs : sm.length < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ ppLo x n -∗ rtWorld -∗
      WP (AExpr.run ⟨&syntax_error#64, v, g⟩) {{ Φ }}

/-- `syntax_error("unexpected '%.*s'", len, start)` from the body. -/
spec_theorem pp_se_un {v g : Nat → BitVec 64} {off : Nat} (h2 : v 2 = x 2 - 160)
    (hv0 : v 0 = 0) (hv3 : v 3 = gpAddr) (h10 : v 10 = &_etext#64 + BitVec.ofNat 64 576)
    (h12 : v 12 = src + BitVec.ofNat 64 off) (hoff : off ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ cpVarsF fa -∗ ppLo x n -∗
      rtWorld -∗ WP (AExpr.run ⟨&syntax_error#64, v, g⟩) {{ Φ }}

/-- `syntax_error("expected '%s' but got '%.*s'", sm, len, start)` from the body, with the
literal `sm` at offset `j`. -/
spec_theorem pp_se_ex {v g : Nat → BitVec 64} {off : Nat} (j : Nat) (sm : List Byte) (h2 : v 2 = x 2 - 160)
    (hv0 : v 0 = 0) (hv3 : v 3 = gpAddr) (h10 : v 10 = &_etext#64 + BitVec.ofNat 64 384)
    (h11 : v 11 = &_etext#64 + BitVec.ofNat 64 j)
    (h : (postText.drop j).take (sm.length + 1) = sm ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ sm)
    (hsm : sm.length < 2 ^ 32)
    (h13 : v 13 = src + BitVec.ofNat 64 off) (hoff : off ≤ bs.length) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ cpVarsF fa -∗ ppLo x n -∗
      rtWorld -∗ WP (AExpr.run ⟨&syntax_error#64, v, g⟩) {{ Φ }}

end pp

end SafeJIT.Sep
