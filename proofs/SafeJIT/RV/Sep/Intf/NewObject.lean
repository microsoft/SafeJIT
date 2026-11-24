import SafeJIT.Holds
import SafeJIT.RV.Sep.Object

/-! The interface of `SafeJIT.Sep.NewObject`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `rt_new_object`: a fresh empty object of the root shape. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [HG : HeapGS]

/-- The continuation of `rt_new_object`. -/
abbrev newObjK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' p, ⌜Clobbers x x' callerSaved⌝ -∗ ⌜x' 10 = objTag ||| p⌝ -∗ objAt p .obj -∗
    slots (x 2 - 144) 18 -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `rt_new_object()` (`4000aa6c`): a new empty object of the root shape. -/
spec_theorem rt_new_object_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 144 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ shapeAt rootShapeA [] -∗ slots (x 2 - 144) 18 -∗ rtWorld -∗
      newObjK x f Φ -∗ WP (AExpr.run ⟨&rt_new_object#64, x, f⟩) {{ Φ }}

end heap

end SafeJIT.Sep
