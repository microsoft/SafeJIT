import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.VmCall

/-! The interface of `SafeJIT.X86.Sep.InterpVM`: `vm_call_body` (`0x4053c0`, with its cold part
`vm_call_body.cold`, `0x40100d`) meets `VCB`, given that `vm_call` meets `VC` one step later (it
calls `vm_call` for calls of bytecode functions), as on RV64 (`SafeJIT.Sep.Intf.InterpVM`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]

/-- **`vm_call_body` meets its specification**, given `vm_call`'s one step later. -/
spec_theorem vm_call_body_spec : ⊢ □ ▷ VC (G := G) (J := J) -∗ VCB (G := G) (J := J)

end SafeJIT.X86.Sep
