import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompPPIPost
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompVarDecl`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
omit LY J in
/-- What a statement leaves: `e'` extends `e`, keeps the invariant and the stack depth. -/
def StOk (e e' : Em) (opn : List (Nat × Nat)) : Prop := e.Ext e' ∧ e'.Inv opn ∧ e'.sp = e.sp
omit LY J in
/-- `fs->toplevel` of the `FnState` at `s`. -/
abbrev tlAt (s : Addr) (b : BitVec 8) : IP := iprop(ptsN (s + 24668#64) (.own 1) rwPerm 1 b)

end SafeJIT.Sep
