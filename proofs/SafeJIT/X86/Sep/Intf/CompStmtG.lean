import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompStmtDef

/-! The interface of `SafeJIT.X86.Sep.CompStmtG`, as on RV64 (`SafeJIT.Sep.Intf.CompStmtG`):
`statement_inner`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- **`statement_inner`** meets its specification. -/
spec_theorem sti_spec : ⊢ (STIX (G := G) (J := J) (HG := HG) : IP)

end heap

end SafeJIT.X86.Sep
