import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Natives
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Globals`, shared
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
omit J in
/-- The property names: `nprops` is `N`, names below `N` are interned, and the rest of
`vm_prop_names` is free. -/
def propsInv : IP := iprop(∃ N : Nat, ⌜N ≤ 4096⌝ ∗ ptsN npropsA (.own 1) rwPerm 4 (BitVec.ofNat 32 N) ∗
  (□ ∀ i, ⌜i < N⌝ → propName i) ∗ anyBytes (propNamesA + BitVec.ofNat 64 (8 * N)) (8 * (4096 - N)))
omit LY J in
/-- `global_index`'s stack: its 8-word frame above `js_error`'s 170. -/
def giW : Nat := 178
omit LY J in
/-- `install_natives`'s stack: its 8-word frame above `global_index`'s. -/
def inW : Nat := 186

end SafeJIT.Sep
