import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.ToNum
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Binop`, shared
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
/-- Float registers agree except the argument/scratch registers `fa0`, `fa1`, `fa4`, `fa5`. -/
def FAg4 (f g : Nat → BitVec 64) : Prop := ∀ r, r ≠ 10 → r ≠ 11 → r ≠ 14 → r ≠ 15 → g r = f r
omit LY J in
/-- `to_int32`'s stack: its 4-word frame above `to_number`'s. -/
def t32W (nj : Nat) : Nat := tnW nj + 4

end SafeJIT.Sep
