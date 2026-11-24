import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.InterpVM
import SafeJIT.RV.Sep.Intf.GcSpec

/-! The interface of `SafeJIT.Sep.VmCall`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

set_option hygiene false in
/-- `Clobbers x w callerSaved` for the `updX` chain `hw` over `x`. -/
local macro "wclob" : tactic => `(tactic| (
  rw [← hw]; intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp [updX, hj]))
/-- **`vm_call` meets its specification**, given the JIT's entry points. -/
spec_theorem vm_call_spec : ⊢ □ JH -∗ VC

end SafeJIT.Sep
