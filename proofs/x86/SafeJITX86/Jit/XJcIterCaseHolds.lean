import SafeJITX86.Jit.XJcIterOpAll

/-! # `xji_case`

From `xjo5_ok_final`, with the pieces still open (`xjo14UnInt`, `xjo14UnBool`, `XjoOK 38`–`44`)
as `Holds` assumptions, to be discharged by instances `⟨…⟩` once proved. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
  [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_gen_binop_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_jump_to_pc_if_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_bool_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_strategy_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.canon_nan_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_load_double_spec.Stmt]
  [hI : SafeJIT.Holds xjo14UnInt] [hB : SafeJIT.Holds xjo14UnBool]
  [h38 : SafeJIT.Holds (XjoOK 38)] [h39 : SafeJIT.Holds (XjoOK 39)] [h40 : SafeJIT.Holds (XjoOK 40)]
  [h41 : SafeJIT.Holds (XjoOK 41)] [h42 : SafeJIT.Holds (XjoOK 42)] [h43 : SafeJIT.Holds (XjoOK 43)]
  [h44 : SafeJIT.Holds (XjoOK 44)]

spec_holds xji_case := by
  exact xjo5_case_of (xjo5_ok_final hI.out hB.out h38.out h39.out h40.out h41.out h42.out h43.out h44.out)
    hS hsl hfb hn hop hd hfk hbuf hg

end SafeJIT.X86.Sep
