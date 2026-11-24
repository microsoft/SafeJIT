import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompStmtDef

/-! The interface of `SafeJIT.X86.Sep.CompFD`, as on RV64 (`SafeJIT.Sep.Intf.CompFD`):
`function_declaration`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `function_declaration(c)` (`0x403df0`), tail-called by `statement_inner` after `function`,
meets the specification of a statement (given one of `statement_inner` for the body). -/
spec_theorem fd_spec : ⊢ □ STIX -∗ STAt (G := G) (J := J) (HG := HG) &function_declaration#64

end heap

end SafeJIT.X86.Sep
