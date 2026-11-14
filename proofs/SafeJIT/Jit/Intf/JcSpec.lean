import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcFin
import SafeJIT.Sep.Intf.VmCall
import SafeJIT.Jit.Intf.Enter

/-! The interface of `SafeJIT.Jit.JcSpec`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `jit_compile`: the `JH` clause -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

/-- **`vm_call` is safe**, with the verified JIT. -/
spec_theorem vc_holds : textCode ⊢ VC

end
end SafeJIT.Jit
