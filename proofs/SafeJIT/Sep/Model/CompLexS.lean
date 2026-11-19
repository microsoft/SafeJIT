import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompLexP
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompLexS`, shared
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
/-- The source byte at `j` (`0` past the end). -/
abbrev lb (bs : List Byte) (j : Nat) : Byte := (bs ++ [0]).getD j 0
omit LY J in
omit G HG in
theorem byte_sw {b c : Byte} : b.setWidth 64 = c.setWidth 64 ↔ b = c := by
  constructor <;> intro h <;> bv_decide
omit LY J in
/-- The copy loop's constants: `a6 = '\\'`, `a0 = '\n'`, `a7 = 'r'`, `t4 = 't'`, `t3 = '0'`, `t1 = 'n'`. -/
def SK (y : Nat → BitVec 64) : Prop :=
  y 16 = 92#64 ∧ y 10 = 10#64 ∧ y 17 = 114#64 ∧ y 29 = 116#64 ∧ y 28 = 48#64 ∧ y 6 = 110#64

end SafeJIT.Sep
