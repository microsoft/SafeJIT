import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Interp
import SafeJIT.Sep.Model.Main
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.MainTail`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
/-- The native stack `compile_program` may use (a bound its proof establishes). -/
def cpW : Nat := 2000000
omit LY J in
/-- The bytes of `opt`. -/
def optOb (b : BitVec (8 * 1)) (thr md : BitVec (8 * 4)) : List Byte :=
  bytesOf 1 b ++ ([0, 0, 0] ++ (bytesOf 4 thr ++ (bytesOf 4 md ++ [0, 0, 0, 0])))

end SafeJIT.Sep
