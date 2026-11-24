import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.InterpVC

/-! The interface of `SafeJIT.Sep.InterpVM`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

section vm
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

end vm

set_option hygiene false in
/-- `Clobbers x w (2 :: 9 :: 23 :: callerSaved)` for the `updX` chain `hw` over `x`. -/
local macro "vclob" : tactic => `(tactic| (
  rw [← hw]; intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp [updX, hj]))
/-- **`vm_call_body` meets its specification**, given the JIT's entry points and `vm_call`'s. -/
spec_theorem vm_call_body_spec : ⊢ □ JH -∗ □ ▷ VC -∗ VCB

end SafeJIT.Sep
