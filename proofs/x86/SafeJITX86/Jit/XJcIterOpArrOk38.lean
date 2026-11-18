import SafeJITX86.Jit.XJcIterOpCase
import SafeJITX86.Jit.XJcIterOpArrNa

/-! # `XjoOK 38` (`NEW_ARRAY`) from `xjo12_na` -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]

theorem xjo11_ok38 : XjoOK 38 :=
  ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo12_na hS hsl hn hop hd hbuf hg⟩

instance xjo11_ok38_holds : SafeJIT.Holds (XjoOK 38) := ⟨xjo11_ok38⟩

end SafeJIT.X86.Sep
