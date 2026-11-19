import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.BinopT
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.UnOp`, shared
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
/-- `rt_unop`'s stack: its 2-word frame above `to_int32`'s. -/
def uoW (nj : Nat) : Nat := t32W nj + 2
omit LY J in
/-- `rt_unop`'s result predicate: `!` returns a boolean. -/
def uoP (o r : BitVec 64) : Prop := o.toNat = 28 → isBoolV r

end SafeJIT.Sep
