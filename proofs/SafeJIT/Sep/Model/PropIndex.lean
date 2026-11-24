import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Globals
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.PropIndex`, shared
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
/-- `vm_init`'s stack: its own frame and `install_natives`'. -/
def viW : Nat := inW + 2

end SafeJIT.Sep
