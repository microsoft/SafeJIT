import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompInc
import SafeJIT.RV.Sep.Intf.CompConst
import SafeJIT.RV.Sep.Intf.CompLocals
import SafeJIT.RV.Sep.Intf.Globals
import SafeJIT.RV.Sep.Intf.CompTok
import SafeJIT.Sep.Model.CompParse

/-! The interface of `SafeJIT.Sep.CompParse`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-- The facts every parser function assumes about its environment. -/
def pEnv (x : Nat → BitVec 64) (src : Addr) (bs : List Byte) (s : Addr) (w : Nat) : Prop :=
  x 0 = 0 ∧ x 3 = gpAddr ∧ (x 2).toNat % 16 = 0 ∧ 8 * w ≤ (x 2).toNat ∧ (x 10).toNat % 8 = 0 ∧
    s.toNat % 8 = 0 ∧ bs.length ≤ 2 ^ 30 ∧ 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64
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
/-- The continuation of `primary_postfix`. -/
abbrev ppK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ x' f' e' kd i, ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ ExprOk e e' opn (lvW kd) ∧
      LvOk (x' 10) e' kd i⌝ -∗ □ lvPN kd i -∗
    slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 24) -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pSt (x 10) src bs s e' ls -∗ nestAt (x 10) n -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-! ## `primary_postfix`'s body -/

/-- The registers `primary_postfix` changes: `ra`, `sp`, `s0`-`s8` and the caller-saved ones. -/
abbrev ppL : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: callerSaved
/-- `primary_postfix`'s body registers: `sp` is lowered by its frame and `s0 = c`. -/
def PPR (x v : Nat → BitVec 64) : Prop := Clobbers x v ppL ∧ v 2 = x 2 - 160 ∧ v 8 = x 10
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
/-- The stack below `primary_postfix`'s frame. -/
abbrev ppLo (x : Nat → BitVec 64) (n : Nat) : IP :=
  slots (x 2 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 44)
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
