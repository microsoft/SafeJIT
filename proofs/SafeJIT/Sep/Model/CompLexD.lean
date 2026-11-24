import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompLexS
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompLexD`, shared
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
/-- A `Token`'s six words, contents unknown. -/
abbrev tokW (a : Addr) : IP :=
  iprop(∃ v0 v1 v2 v3 v4 v5 : BitVec 64, ptsN a (.own 1) rwPerm 8 v0 ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 v1 ∗
    ptsN (a + 16#64) (.own 1) rwPerm 8 v2 ∗ ptsN (a + 24#64) (.own 1) rwPerm 8 v3 ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 v4 ∗ ptsN (a + 40#64) (.own 1) rwPerm 8 v5)
omit LY J in
/-- The constants `lex`'s blank/comment loop keeps in `a7, t1, a2, a6, a3`. -/
def LxC (y : Nat → BitVec 64) : Prop :=
  y 17 = 32#64 ∧ y 6 = 4#64 ∧ y 12 = 10#64 ∧ y 16 = 47#64 ∧ y 13 = 42#64

end SafeJIT.Sep
