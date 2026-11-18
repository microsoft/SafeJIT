import SafeJIT.Holds
import SafeJIT.Sep.Object
import SafeJIT.Sep.BcSem

/-! The interface of `SafeJIT.Sep.Value`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The bytes of an ASCII string. -/
def sb (s : String) : List Byte := s.toList.map fun ch => BitVec.ofNat 8 ch.toNat
/-- A name `type_name` returns: a constant C string without `%`. -/
def tyName (pm : Perm) (a : Addr) : IP :=
  iprop(∃ s, ⌜a ≠ 0 ∧ 37 ∉ s ∧ s.length < 2 ^ 32⌝ ∗ cstrQ a .discard pm s)
instance {pm a} : Persistent (tyName pm a) := by unfold tyName; infer_instance
theorem rtCtx_ro {pm : Perm} : rtCtx pm ⊢ roImg pm := by
  unfold rtCtx; iintro ⟨-, -, -, -, -, H⟩; iexact H
theorem rtCtx_fmt {pm : Perm} : rtCtx pm ⊢ fmtRo pm := by
  unfold rtCtx; iintro ⟨-, -, H, -⟩; iexact H
theorem rtCtx_rt {pm : Perm} : rtCtx pm ⊢ rtRo pm := by
  unfold rtCtx; iintro ⟨-, -, -, H, -⟩; iexact H
section heap
variable [HG : HeapGS]

/-- `type_name(v)` (`40008df4`). -/
spec_theorem type_name_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hx0 : x 0 = 0) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ rtWorld -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ tyName pm (x' 10) -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&type_name#64, x, f⟩) {{ Φ }}

set_option hygiene false in
/-- Close a `rt_truthy` exit. -/
macro "truthy_fin " k:ident : tactic => `(tactic| (
  iapply $k:ident $$ [] HW; ipureintro
  refine ⟨by unfold callerSaved; clobbers, fun r h1 h2 h3 => by simp [updF, h2, h3], ?_⟩
  refine ⟨?_, ?_⟩
  · simp only [updX]; simp
    try exact Classical.em _
    try (split <;> simp_all)
  · unfold Bc.Truthy Bc.vTrue Bc.vFalse Bc.vNull Bc.vUndef Bc.IsInt Bc.lo32
    simp only [updX]; simp only [reduceIte, decide_eq_true_eq]
    bv_decide))
/-- `rt_truthy(v)` (`40009330`): `0` or `1`. -/
spec_theorem rt_truthy_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hx0 : x 0 = 0) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ rtWorld -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧ (x' 10 = 0 ∨ x' 10 = 1) ∧
        Bc.Truthy (x 10) (decide (x' 10 = 1))⌝ -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_truthy#64, x, f⟩) {{ Φ }}

set_option hygiene false in
/-- Close an `rt_get_length` exit returning the number or special value in `a0`. -/
macro "len_fin " k:ident : tactic => `(tactic| (
  sl_regs y hy
  have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
  iapply $k:ident $$ %y %hcz [] Hs HW
  subst hy; sl_simp
  unfold valOk
  first
    | (ileft; ipureintro; unfold IsNum; right; bv_decide)
    | (iright; ileft; ipureintro; unfold IsSpecial ptrMask; constructor <;> decide)))
/-- `rt_get_length(v)` (`40009ec8`): the length of a string or array, `undefined` for other
values; throws on `null` and `undefined`. -/
spec_theorem rt_get_length_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1376 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ slots (x 2 - 1376) 172 -∗ rtWorld -∗ □ Φ 1 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ valOk (x' 10) -∗ slots (x 2 - 1376) 172 -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_get_length#64, x, f⟩) {{ Φ }}

end heap

end SafeJIT.Sep
