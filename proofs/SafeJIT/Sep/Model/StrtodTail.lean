import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Math
import SafeJIT.Sep.Model.Printf
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.StrtodTail`, shared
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
/-- FP registers that agree except `fa0`, `fa4`, `fa5`. -/
def FAgS (f f' : Nat → BitVec 64) : Prop := ∀ r, r ≠ 10 → r ≠ 14 → r ≠ 15 → f' r = f r
omit LY J in
/-- A saved 8-byte slot. -/
abbrev sv (a : Addr) (v : BitVec 64) : IP := ptsN a (.own 1) rwPerm 8 v

end SafeJIT.Sep
