import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.BinopC
import SafeJIT.Sep.Model.BinopF
import SafeJIT.Sep.Model.BinopS
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.BinopT`, shared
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
/-- What `rt_binop(op, …)` returns besides a valid value: a boolean for the comparisons. -/
def boP (o r : BitVec 64) : Prop := 19 ≤ o.toNat ∧ o.toNat ≤ 26 → isBoolV r

end SafeJIT.Sep
