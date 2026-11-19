import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpCase
import SafeJITX86.Jit.XJcIterOpArrGe0

/-! # `XjoOK 39` (`GET_ELEM`) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_strategy_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_array_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_elem_addr_spec.Stmt]

theorem xjo12_ok39 : XjoOK 39 :=
  ⟨fun hS hsl hfb hn hop hd hfk hbuf hg => xjo12_ge hS hsl hfb hn hop hd hfk hbuf hg⟩

instance xjo12_ok39_holds : SafeJIT.Holds (XjoOK 39) := ⟨xjo12_ok39⟩

end SafeJIT.X86.Sep
