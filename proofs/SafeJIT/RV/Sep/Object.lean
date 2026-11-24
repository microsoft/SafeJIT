import SafeJIT.RV.Sep.Intf.Array
import SafeJIT.Sep.Model.Object

/-! Reading objects: array elements and object slots, and facts about shapes. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

omit G HG in
theorem shl3 (n : Nat) : BitVec.ofNat 64 n <<< 3#6 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit HG in
theorem shapeAt_al {s : Addr} {ns : List Nat} : shapeAt s ns ⊢ ⌜s.toNat % 8 = 0⌝ := by
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨%h, -⟩; ipureintro; subst h; decide
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, %h, -⟩; ipureintro; exact h.2.1

omit HG in
theorem shapeAt_ne0 {s : Addr} {ns : List Nat} : shapeAt s ns ⊢ ⌜s ≠ 0⌝ := by
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨%h, -⟩; ipureintro; subst h; decide
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, %h, -⟩; ipureintro; exact h.1

end SafeJIT.Sep
