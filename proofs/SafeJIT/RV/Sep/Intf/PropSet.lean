import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.PropGet
import SafeJIT.RV.Sep.Intf.SetElem
import SafeJIT.Sep.Model.PropSet

/-! The interface of `SafeJIT.Sep.PropSet`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `rt_set_prop` (`4000ac08`): `v.name = x` through an inline cache, adding the property (a
shape transition) if needed. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section sp
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1424 ≤ (x 2).toNat)
include hx0 hgp hsp hsl

end sp

section heap
variable [HG : HeapGS]

end heap

section heap2
variable [HG : HeapGS]

section sp2
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hstk : 1424 ≤ (x 2).toNat)
include hx0 hgp hsp hstk

end sp2

set_option hygiene false in
/-- `Clobbers x z callerSaved` after `rt_set_prop`'s early returns. -/
macro "sp_rclob" : tactic => `(tactic| (
  intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp only [updX]
  rcases (show j = 1 ∨ j = 2 ∨ j = 9 ∨ j = 19 ∨ (j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 9 ∧ j ≠ 19) by omega)
    with rfl | rfl | rfl | rfl | h
  · simp
  · simp <;> bv_omega
  · simp
  · simp
  · have : j ≠ 10 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by omega
    simp [h, this]))
/-- `rt_set_prop(v, ic, w)` (`4000ac08`): set property `n` of `v` to `w` through the inline cache
`ic` (a no-op unless `v` is an object), returning `w`; throws on `null` and `undefined`. -/
spec_theorem rt_set_prop_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {n : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1424 ≤ (x 2).toNat)
    (hal : (x 11).toNat % 8 = 0) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ □ valOk (x 12) -∗ □ propName n -∗ icCell (x 11) n -∗
      slots (x 2 - 1424) 178 -∗ rtWorld -∗ shapesInv -∗ □ Φ 1 -∗
      (∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = x 12⌝ -∗ icCell (x 11) n -∗ slots (x 2 - 1424) 178 -∗
        rtWorld -∗ shapesInv -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_set_prop#64, x, f⟩) {{ Φ }}

end heap2

end SafeJIT.Sep
