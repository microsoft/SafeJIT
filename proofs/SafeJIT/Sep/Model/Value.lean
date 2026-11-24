import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Object
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Value`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
/-- The bytes of an ASCII string. -/
def sb (s : String) : List Byte := s.toList.map fun ch => BitVec.ofNat 8 ch.toNat
omit LY J in
/-- A name `type_name` returns: a constant C string without `%`. -/
def tyName (pm : Perm) (a : Addr) : IP :=
  iprop(∃ s, ⌜a ≠ 0 ∧ 37 ∉ s ∧ s.length < 2 ^ 32⌝ ∗ cstrQ a .discard pm s)
omit LY J in
instance {pm a} : Persistent (tyName pm a) := by unfold tyName; infer_instance

end SafeJIT.Sep
