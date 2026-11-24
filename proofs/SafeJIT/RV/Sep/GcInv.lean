/-
The collector's invariants.  `gc` marks from the roots, keeping its mark bits in the GC headers
(`mhdr`) and a stack `T` of marked arrays whose elements are not yet marked (`markSt`); then it
sweeps the list of collectible objects, freeing the unmarked ones (`swSt`), and starts a new heap
epoch with the marked ones.
-/
import SafeJIT.RV.Sep.Interp
import SafeJIT.Sep.Model.GcInv

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Pure facts -/

variable [G : EngineGS]

/-! ## The mark phase -/

section
variable [HG : HeapGS]

/-- The parts of the runtime's world the allocator needs. -/
def allocW : IP := iprop(∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv)

end

end SafeJIT.Sep
