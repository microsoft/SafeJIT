/-
`gen_binop`, integer path, BAND/BOR/BXOR/SHL/SHR: `spec_holds xgbi14_lg_spec` from w7's `xgbi7_lg`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopIL14
import SafeJITX86.Jit.XhGenBinopIL7S

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

spec_holds xgbi14_lg_spec := xgbi7_lg hop hR hrip hal hsl hl

end main
end SafeJIT.X86.Sep
