import SafeJITX86.Jit.XJcIterOpCase
import SafeJITX86.Jit.XJcIterOpW7C3
import SafeJITX86.Jit.XJcIterOpUn
import SafeJITX86.Jit.XJcIterOpUnDbl
import SafeJITX86.Jit.XJcIterOpUnGen

/-! # `xji_case`: all opcodes

`XjoOK` for the opcodes proved so far, and `xjo5_ok_final`: `XjoOK op` for every opcode from
the pieces still open (the `S_INT` and `S_BOOL` branches of the unary operators and the
array/object opcodes `38`–`44`). -/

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

theorem xjo5_ok36 : XjoOK 36 :=
  ⟨fun hS hsl _ hn hop hd _ hbuf hg => xjo7_op36 hS hsl hn hop hd hbuf hg⟩

/-- The unary operators `27`–`32`, from the `S_INT` and `S_BOOL` branches. -/
theorem xjo5_okUn (HI : xjo14UnInt) (HB : xjo14UnBool) (op : Nat) (hb : 27 ≤ op ∧ op ≤ 32) :
    XjoOK op :=
  ⟨fun hS hsl hfb hn hop hd hfk hbuf hg =>
    xjo14_un HI HB xjo14_un_dbl xjo14_un_gen hS hsl hfb hn hop hb hd hfk hbuf hg⟩

/-- All opcodes, with the pieces still open as hypotheses. -/
theorem xjo5_ok_final (HI : xjo14UnInt) (HB : xjo14UnBool)
    (h38 : XjoOK 38) (h39 : XjoOK 39) (h40 : XjoOK 40) (h41 : XjoOK 41)
    (h42 : XjoOK 42) (h43 : XjoOK 43) (h44 : XjoOK 44) :
    ∀ op, op < 45 → XjoOK op :=
  xjo5_ok_all (xjo5_okUn HI HB 27 (by decide)) (xjo5_okUn HI HB 28 (by decide))
    (xjo5_okUn HI HB 29 (by decide)) (xjo5_okUn HI HB 30 (by decide))
    (xjo5_okUn HI HB 31 (by decide)) (xjo5_okUn HI HB 32 (by decide))
    xjo5_ok36 h38 h39 h40 h41 h42 h43 h44

end SafeJIT.X86.Sep
