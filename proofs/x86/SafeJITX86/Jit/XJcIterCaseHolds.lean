import SafeJITX86.Jit.XJcIterOpAll
import SafeJITX86.Jit.XJcIterOpArr5M
import SafeJITX86.Jit.XJcIterOpUnInt
import SafeJITX86.Jit.XJcIterOpUnBool
import SafeJITX86.Jit.XJcIterOpObjN
import SafeJITX86.Jit.XJcIterOpObjG
import SafeJITX86.Jit.XJcIterOpObjS

/-! # `xji_case`

From `xjo5_ok_final`, with the opcodes still open (`XjoOK 38`–`40`) as `Holds` assumptions, to be
discharged by instances `⟨…⟩` once proved. -/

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
  [SafeJIT.Holds SafeJIT.X86.Sep.box_int_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.aluI8_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.set_bool_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_array_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_gen_ic_check_spec.Stmt]

variable [h38 : SafeJIT.Holds (XjoOK 38)] [h39 : SafeJIT.Holds (XjoOK 39)] [h40 : SafeJIT.Holds (XjoOK 40)]

spec_holds xji_case := by
  exact xjo5_case_of (xjo5_ok_final xjo14_un_int xjo14_un_bool h38.out h39.out h40.out xjo5_ok41
    ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo10_newobj hS hsl hn hop hd hbuf hg⟩
    ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo10_getprop hS hsl hn hop hd hbuf hg⟩
    ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo10_setprop hS hsl hn hop hd hbuf hg⟩) hS hsl hfb hn hop hd hfk hbuf hg

end SafeJIT.X86.Sep
