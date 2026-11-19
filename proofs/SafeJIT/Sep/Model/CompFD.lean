import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompFs
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompFD`, shared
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
omit HG in
theorem fd_s1 {a : Addr} {w : BitVec (8 * 8)} : ptsN a (.own 1) rwPerm 8 w ⊢ slots a 1 := by
  iintro H; iapply slots_succ.2; isplitl [H]
  · iexists _; iexact H
  · iempintro
omit LY J in
omit HG in
theorem fd_s1e {a : Addr} : slots a 1 ⊢ ∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w := by
  iintro H; ihave ⟨H, -⟩ := slots_succ.1 $$ H; iexact H

end SafeJIT.Sep
