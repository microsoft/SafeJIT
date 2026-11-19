import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.ToNum
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Eq`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
omit G HG in
theorem sext_zext {b : Nat} (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 b).signExtend 64 <<< 32#6 >>> 32#6 = BitVec.ofNat 64 b := by
  have : ∀ v : BitVec 32, v.signExtend 64 <<< 32#6 >>> 32#6 = v.setWidth 64 := fun v => by bv_decide
  rw [this]; apply BitVec.eq_of_toNat_eq; simp; omega
omit LY J in
/-- `loose_eq`'s stack: its 4-word frame above `to_number`'s. -/
def leW (nj : Nat) : Nat := tnW nj + 4

end SafeJIT.Sep
