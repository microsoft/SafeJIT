import SafeJIT.X86.Sep.Safe
import SafeJIT.X86.Jit.Intf.Helpers
import SafeJIT.X86.Jit.Intf.XCpDbg
import SafeJIT.X86.Jit.XG.ApplyFixups
import SafeJIT.X86.Jit.XG.Binop
import SafeJIT.X86.Jit.XG.BinopDblS
import SafeJIT.X86.Jit.XG.BinopGeneric
import SafeJIT.X86.Jit.XG.BinopIntS
import SafeJIT.X86.Jit.XG.BoxBool
import SafeJIT.X86.Jit.XG.BoxInt
import SafeJIT.X86.Jit.XG.Call
import SafeJIT.X86.Jit.XG.CallHelper
import SafeJIT.X86.Jit.XG.CanonNan
import SafeJIT.X86.Jit.XG.CompilePassA
import SafeJIT.X86.Jit.XG.DeoptIf
import SafeJIT.X86.Jit.XG.Dup
import SafeJIT.X86.Jit.XG.Dup2
import SafeJIT.X86.Jit.XG.ElemAddr
import SafeJIT.X86.Jit.XG.ForgetAll
import SafeJIT.X86.Jit.XG.GenCondJump
import SafeJIT.X86.Jit.XG.GenConst
import SafeJIT.X86.Jit.XG.GenInsnTop
import SafeJIT.X86.Jit.XG.GenPrologue
import SafeJIT.X86.Jit.XG.GenReturn
import SafeJIT.X86.Jit.XG.GenStep
import SafeJIT.X86.Jit.XG.GenUnop
import SafeJIT.X86.Jit.XG.GetElem
import SafeJIT.X86.Jit.XG.GetGlobal
import SafeJIT.X86.Jit.XG.GetLength
import SafeJIT.X86.Jit.XG.GetLocal
import SafeJIT.X86.Jit.XG.GetProp
import SafeJIT.X86.Jit.XG.GuardArray
import SafeJIT.X86.Jit.XG.GuardBool
import SafeJIT.X86.Jit.XG.GuardInt
import SafeJIT.X86.Jit.XG.InstallCode
import SafeJIT.X86.Jit.XG.JumpToPcIf
import SafeJIT.X86.Jit.XG.LoadDouble
import SafeJIT.X86.Jit.XG.LoadStack
import SafeJIT.X86.Jit.XG.NewArray
import SafeJIT.X86.Jit.XG.NoteJump
import SafeJIT.X86.Jit.XG.ObjOp
import SafeJIT.X86.Jit.XG.Q4CheckFactsSpec
import SafeJIT.X86.Jit.XG.Q5IcCheck
import SafeJIT.X86.Jit.XG.Refine
import SafeJIT.X86.Jit.XG.SetElem
import SafeJIT.X86.Jit.XG.SetGlobal
import SafeJIT.X86.Jit.XG.SetLocal
import SafeJIT.X86.Jit.XG.SetProp
import SafeJIT.X86.Jit.XG.StoreStackSpec
import SafeJIT.X86.Jit.XG.SpillLocals
import SafeJIT.X86.Jit.XG.FillLocals
import SafeJIT.X86.Jit.XG.LoadLocal
import SafeJIT.X86.Jit.XG.LoadConst
import SafeJIT.X86.Jit.XG.Materialize
import SafeJIT.X86.Jit.XG.FlushBelow
import SafeJIT.X86.Jit.XG.VirtKeepTop
import SafeJIT.X86.Jit.XG.Strategy
import SafeJIT.X86.Jit.XG.Stub
import SafeJIT.X86.Jit.XG.TagOf
import SafeJIT.X86.Jit.XG.UnopBool
import SafeJIT.X86.Jit.XG.UnopDouble
import SafeJIT.X86.Jit.XG.UnopGeneric
import SafeJIT.X86.Jit.XG.UnopInt
import SafeJIT.X86.Jit.XJcSpec
import SafeJIT.X86.Jit.XCpDbgFtr
import SafeJIT.X86.Jit.XCpDbg
import SafeJIT.X86.Jit.EmitOs
import SafeJIT.X86.Jit.XBranchFwdSpec
import SafeJIT.X86.Jit.XLiSpec

/-! # Unconditional memory safety of the x86 binary

`memory_safe` (`Sep.Safe`) with its premise `jit_compile_spec` closed: the GEN specifications of
the x86 JIT (`Jit/Intf/XGen*`, proved in `Jit/XG/*`) are linked callees first, then
`compile_pass_spec` and `jit_compile_spec` (`Jit/XJcSpec`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep

/-! The JIT's buffer helpers (`Jit/Intf/Emitter`, `Jit/Intf/Helpers`; proved in `Jit/EmitOs`,
`Jit/XBranchFwdSpec`, `Jit/XLiSpec`). -/

spec_link_x86 SafeJIT.X86.Sep.emit_os_spec
spec_link_x86 SafeJIT.X86.Sep.branch_fwd_spec
spec_link_x86 SafeJIT.X86.Sep.li_spec

/-! The JIT's code generators, callees first. -/

spec_link_x86 SafeJIT.X86.Sep.apply_fixups_spec
spec_link_x86 SafeJIT.X86.Sep.box_bool_spec
spec_link_x86 SafeJIT.X86.Sep.box_int_spec
spec_link_x86 SafeJIT.X86.Sep.call_helper_spec
spec_link_x86 SafeJIT.X86.Sep.canon_nan_spec
spec_link_x86 SafeJIT.X86.Sep.deopt_if_spec
spec_link_x86 SafeJIT.X86.Sep.refine_spec
spec_link_x86 SafeJIT.X86.Sep.tag_of_spec
spec_link_x86 SafeJIT.X86.Sep.check_facts_spec
spec_link_x86 SafeJIT.X86.Sep.forget_all_spec
spec_link_x86 SafeJIT.X86.Sep.gen_prologue_spec
spec_link_x86 SafeJIT.X86.Sep.note_jump_spec
spec_link_x86 SafeJIT.X86.Sep.jump_to_pc_if_spec
spec_link_x86 SafeJIT.X86.Sep.load_stack_spec
spec_link_x86 SafeJIT.X86.Sep.load_double_spec
spec_link_x86 SafeJIT.X86.Sep.store_stack_spec
spec_link_x86 SafeJIT.X86.Sep.spill_locals_spec
spec_link_x86 SafeJIT.X86.Sep.fill_locals_spec
spec_link_x86 SafeJIT.X86.Sep.load_local_spec
spec_link_x86 SafeJIT.X86.Sep.load_const_spec
spec_link_x86 SafeJIT.X86.Sep.materialize_spec
spec_link_x86 SafeJIT.X86.Sep.flush_below_spec
spec_link_x86 SafeJIT.X86.Sep.gen_binop_double_spec
spec_link_x86 SafeJIT.X86.Sep.gen_binop_generic_spec
spec_link_x86 SafeJIT.X86.Sep.guard_int_spec
spec_link_x86 SafeJIT.X86.Sep.gen_binop_int_spec
spec_link_x86 SafeJIT.X86.Sep.gen_binop_spec
spec_link_x86 SafeJIT.X86.Sep.gen_call_spec
spec_link_x86 SafeJIT.X86.Sep.guard_bool_spec
spec_link_x86 SafeJIT.X86.Sep.strategy_spec
spec_link_x86 SafeJIT.X86.Sep.gen_cond_jump_spec
spec_link_x86 SafeJIT.X86.Sep.gen_const_spec
spec_link_x86 SafeJIT.X86.Sep.gen_dup2_spec
spec_link_x86 SafeJIT.X86.Sep.gen_dup_spec
spec_link_x86 SafeJIT.X86.Sep.elem_addr_spec
spec_link_x86 SafeJIT.X86.Sep.guard_array_spec
spec_link_x86 SafeJIT.X86.Sep.gen_get_elem_spec
spec_link_x86 SafeJIT.X86.Sep.gen_get_global_spec
spec_link_x86 SafeJIT.X86.Sep.gen_get_length_spec
spec_link_x86 SafeJIT.X86.Sep.gen_get_local_spec
spec_link_x86 SafeJIT.X86.Sep.gen_new_array_spec
spec_link_x86 SafeJIT.X86.Sep.gen_ic_check_spec
spec_link_x86 SafeJIT.X86.Sep.gen_get_prop_spec
spec_link_x86 SafeJIT.X86.Sep.gen_set_prop_spec
spec_link_x86 SafeJIT.X86.Sep.gen_obj_op_spec
spec_link_x86 SafeJIT.X86.Sep.gen_return_spec
spec_link_x86 SafeJIT.X86.Sep.gen_set_elem_spec
spec_link_x86 SafeJIT.X86.Sep.gen_set_global_spec
spec_link_x86 SafeJIT.X86.Sep.gen_set_local_spec
spec_link_x86 SafeJIT.X86.Sep.gen_unop_bool_spec
spec_link_x86 SafeJIT.X86.Sep.gen_unop_double_spec
spec_link_x86 SafeJIT.X86.Sep.gen_unop_generic_spec
spec_link_x86 SafeJIT.X86.Sep.gen_unop_int_spec
spec_link_x86 SafeJIT.X86.Sep.gen_unop_spec
spec_link_x86 SafeJIT.X86.Sep.gen_insn_spec
spec_link_x86 SafeJIT.X86.Sep.virt_keep_spec
spec_link_x86 SafeJIT.X86.Sep.gen_stub_spec
spec_link_x86 SafeJIT.X86.Sep.gen_step_spec
spec_link_x86 SafeJIT.X86.Sep.install_code_spec
spec_link_x86 SafeJIT.X86.Sep.compile_pass_spec

set_option synthInstance.maxSize 1024 in
theorem memory_safe_final : BinarySafe := by
  haveI : ∀ G : EngineGS, SafeJIT.Holds (jit_compile_spec.Stmt (G := G) (J := x86Jit)) :=
    fun _ => inferInstance
  exact memory_safe

end SafeJIT.X86.Sep
