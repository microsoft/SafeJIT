import SafeJIT.HoldsLink
import SafeJIT.X86.Jit.Intf.Model
import SafeJIT.X86.Jit.XBinOps
import SafeJIT.X86.Jit.XCall
import SafeJIT.X86.Jit.XDisp
import SafeJIT.X86.Jit.XEnter
import SafeJIT.X86.Jit.XExit
import SafeJIT.X86.Jit.XIcGet
import SafeJIT.X86.Jit.XIcSet
import SafeJIT.X86.Jit.XOpArrElem
import SafeJIT.X86.Jit.XOpArrGuard
import SafeJIT.X86.Jit.XOpCallVM
import SafeJIT.X86.Jit.XOpCond
import SafeJIT.X86.Jit.XOpJmp
import SafeJIT.X86.Jit.XOpNewArr
import SafeJIT.X86.Jit.XOpObjNew
import SafeJIT.X86.Jit.XOpSimple
import SafeJIT.X86.Sep.Array
import SafeJIT.X86.Sep.Bignum
import SafeJIT.X86.Sep.BignumDiv
import SafeJIT.X86.Sep.BignumLeaf
import SafeJIT.X86.Sep.BignumMuladd
import SafeJIT.X86.Sep.BignumMulpow
import SafeJIT.X86.Sep.BignumShlSpec
import SafeJIT.X86.Sep.BignumShr1
import SafeJIT.X86.Sep.BignumSub
import SafeJIT.X86.Sep.Binop
import SafeJIT.X86.Sep.BootMain
import SafeJIT.X86.Sep.Disasm
import SafeJIT.X86.Sep.CompConst
import SafeJIT.X86.Sep.CompEmitByte
import SafeJIT.X86.Sep.CompErr
import SafeJIT.X86.Sep.CompFD
import SafeJIT.X86.Sep.CompFin
import SafeJIT.X86.Sep.CompIdent
import SafeJIT.X86.Sep.CompInc
import SafeJIT.X86.Sep.CompJump
import SafeJIT.X86.Sep.CompLex
import SafeJIT.X86.Sep.CompLocals
import SafeJIT.X86.Sep.CompLv
import SafeJIT.X86.Sep.CompObjLit
import SafeJIT.X86.Sep.CompOpEffect
import SafeJIT.X86.Sep.CompOps
import SafeJIT.X86.Sep.CompPKU
import SafeJIT.X86.Sep.CompPPX
import SafeJIT.X86.Sep.CompPPrec
import SafeJIT.X86.Sep.CompPatch
import SafeJIT.X86.Sep.CompPatchJump
import SafeJIT.X86.Sep.CompPopSpec
import SafeJIT.X86.Sep.CompProg
import SafeJIT.X86.Sep.CompProp
import SafeJIT.X86.Sep.CompPropName
import SafeJIT.X86.Sep.CompState
import SafeJIT.X86.Sep.CompStiZF
import SafeJIT.X86.Sep.CompStmtLB
import SafeJIT.X86.Sep.CompTok
import SafeJIT.X86.Sep.CompTokE
import SafeJIT.X86.Sep.CompVarDecl
import SafeJIT.X86.Sep.Eq
import SafeJIT.X86.Sep.Fclose
import SafeJIT.X86.Sep.Fflush
import SafeJIT.X86.Sep.FlushBuf
import SafeJIT.X86.Sep.Fmt
import SafeJIT.X86.Sep.FmtEMain
import SafeJIT.X86.Sep.FmtFieldMain
import SafeJIT.X86.Sep.Fopen
import SafeJIT.X86.Sep.Fputc
import SafeJIT.X86.Sep.Fread
import SafeJIT.X86.Sep.Free
import SafeJIT.X86.Sep.Fseek
import SafeJIT.X86.Sep.Gc
import SafeJIT.X86.Sep.GcMark
import SafeJIT.X86.Sep.GetElem
import SafeJIT.X86.Sep.Globals
import SafeJIT.X86.Sep.Heap
import SafeJIT.X86.Sep.HeapStr
import SafeJIT.X86.Sep.InstallNatives
import SafeJIT.X86.Sep.InterpVM
import SafeJIT.X86.Sep.Intf.JitEntry
import SafeJIT.X86.Sep.JsErrorProof
import SafeJIT.X86.Sep.LibcSys
import SafeJIT.X86.Sep.LooseEq
import SafeJIT.X86.Sep.Main
import SafeJIT.X86.Sep.Malloc
import SafeJIT.X86.Sep.MallocMain
import SafeJIT.X86.Sep.Math
import SafeJIT.X86.Sep.MathMakeDouble
import SafeJIT.X86.Sep.Memcmp
import SafeJIT.X86.Sep.Memcpy
import SafeJIT.X86.Sep.Memset
import SafeJIT.X86.Sep.Natives
import SafeJIT.X86.Sep.NewObject
import SafeJIT.X86.Sep.Perror
import SafeJIT.X86.Sep.PrintfFmt
import SafeJIT.X86.Sep.PropGet
import SafeJIT.X86.Sep.PropIndex
import SafeJIT.X86.Sep.PropSet
import SafeJIT.X86.Sep.Realloc
import SafeJIT.X86.Sep.Runtime
import SafeJIT.X86.Sep.SetElem
import SafeJIT.X86.Sep.Snprintf
import SafeJIT.X86.Sep.SnprintfSprintf
import SafeJIT.X86.Sep.StdioFile
import SafeJIT.X86.Sep.StdioWrite
import SafeJIT.X86.Sep.Strcmp
import SafeJIT.X86.Sep.Strcpy
import SafeJIT.X86.Sep.Strlen
import SafeJIT.X86.Sep.Strncmp
import SafeJIT.X86.Sep.StrncmpZ
import SafeJIT.X86.Sep.Strtod
import SafeJIT.X86.Sep.Strtol
import SafeJIT.X86.Sep.StrtolEntry
import SafeJIT.X86.Sep.ToInt32P
import SafeJIT.X86.Sep.ToNum
import SafeJIT.X86.Sep.ToStrArr11
import SafeJIT.X86.Sep.UnOp
import SafeJIT.X86.Sep.Usage
import SafeJIT.X86.Sep.Value
import SafeJIT.X86.Sep.ValueLen
import SafeJIT.X86.Sep.Vfprintf
import SafeJIT.X86.Sep.VfprintfFprintf
import SafeJIT.X86.Sep.VmCall

/-! # Memory safety of `safejit-x86_64`

The x86-64 analogue of `SafeJIT.Sep.Safe`: `memory_safe_of_cp` (`BootMain`) instantiated with
the x86 JIT (`x86Jit`), every specification closed by `spec_link_x86` (callees first) from the
`spec_holds` instances, except those still to be proved on x86, which are premises. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Lean Elab Command Term Meta

/-- `spec_link_x86 foo_spec`: `spec_link foo_spec` (see `SafeJIT.HoldsLink`) with the JIT
model fixed to `x86Jit`. -/
elab "spec_link_x86 " id:ident : command => do
  let stmtName ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (id.getId ++ `Stmt))
  let name := stmtName.getPrefix ++ `linked
  liftTermElabM do
    let stmtTy := (← getConstInfo stmtName).type
    let (ty, val) ← forallTelescope stmtTy fun ps _ => do
      let mut args := #[]
      let mut keep := #[]
      for p in ps do
        if (← p.fvarId!.getType).isConstOf ``SafeJIT.Sep.JitModel then
          args := args.push (Lean.mkConst ``SafeJIT.X86.Sep.x86Jit)
        else
          args := args.push p; keep := keep.push p
      let goal := mkApp (Lean.mkConst ``SafeJIT.Holds) (mkAppN (Lean.mkConst stmtName) args)
      let v ← synthInstance goal
      return (← mkForallFVars keep goal, ← mkLambdaFVars keep v)
    addDecl (.thmDecl { name, levelParams := [], type := ty, value := val })
    addInstance name .global (prio := 10000)

/-! Close the specifications, callees first. -/

spec_link_x86 SafeJIT.X86.Sep.libc_exit_spec
spec_link_x86 SafeJIT.X86.Sep.fputc_spec
spec_link_x86 SafeJIT.X86.Sep.flush_buf_spec
spec_link_x86 SafeJIT.X86.Sep.bn_divsmall_spec
spec_link_x86 SafeJIT.X86.Sep.bn_muladd_spec
spec_link_x86 SafeJIT.X86.Sep.bn_mulpow_spec
spec_link_x86 SafeJIT.X86.Sep.bn_shl_spec
spec_link_x86 SafeJIT.X86.Sep.bn_set_spec
spec_link_x86 SafeJIT.X86.Sep.stdio_write_spec
spec_link_x86 SafeJIT.X86.Sep.out_spec
spec_link_x86 SafeJIT.X86.Sep.field_spec
spec_link_x86 SafeJIT.X86.Sep.fmt_e_spec
spec_link_x86 SafeJIT.X86.Sep.fmt_spec
spec_link_x86 SafeJIT.X86.Sep.vfprintf_spec
spec_link_x86 SafeJIT.X86.Sep.fprintf_spec
spec_link_x86 SafeJIT.X86.Sep.syntax_error_lit
spec_link_x86 SafeJIT.X86.Sep.strlen_spec
spec_link_x86 SafeJIT.X86.Sep.strncmp_spec
spec_link_x86 SafeJIT.X86.Sep.parse_int_spec
spec_link_x86 SafeJIT.X86.Sep.strtoull_spec
spec_link_x86 SafeJIT.X86.Sep.bn_sub_spec
spec_link_x86 SafeJIT.X86.Sep.bn_cmp_spec
spec_link_x86 SafeJIT.X86.Sep.bn_bitlen_spec
spec_link_x86 SafeJIT.X86.Sep.bn_shr1_spec
spec_link_x86 SafeJIT.X86.Sep.make_double_spec
spec_link_x86 SafeJIT.X86.Sep.strtod_spec
spec_link_x86 SafeJIT.X86.Sep.free_spec
spec_link_x86 SafeJIT.X86.Sep.memcpy_spec
spec_link_x86 SafeJIT.X86.Sep.mmap_spec
spec_link_x86 SafeJIT.X86.Sep.size_class_spec
spec_link_x86 SafeJIT.X86.Sep.malloc_spec
spec_link_x86 SafeJIT.X86.Sep.realloc_spec
spec_link_x86 SafeJIT.X86.Sep.fwrite_spec
spec_link_x86 SafeJIT.X86.Sep.xmalloc_spec
spec_link_x86 SafeJIT.X86.Sep.syntax_error_spec
spec_link_x86 SafeJIT.X86.Sep.lex_spec
spec_link_x86 SafeJIT.X86.Sep.lb_spec
spec_link_x86 SafeJIT.X86.Sep.xrealloc_spec
spec_link_x86 SafeJIT.X86.Sep.emit_byte_spec
spec_link_x86 SafeJIT.X86.Sep.emit_op_effect_spec
spec_link_x86 SafeJIT.X86.Sep.emit_byte_em
spec_link_x86 SafeJIT.X86.Sep.emit_op_spec
spec_link_x86 SafeJIT.X86.Sep.emit_jump_back_spec
spec_link_x86 SafeJIT.X86.Sep.patch_jump_spec
spec_link_x86 SafeJIT.X86.Sep.fflush_spec
spec_link_x86 SafeJIT.X86.Sep.js_error_lit
spec_link_x86 SafeJIT.X86.Sep.strcmp_spec
spec_link_x86 SafeJIT.X86.Sep.global_index_spec
spec_link_x86 SafeJIT.X86.Sep.memset_spec
spec_link_x86 SafeJIT.X86.Sep.declare_local_spec
spec_link_x86 SafeJIT.X86.Sep.expect_ident_spec
spec_link_x86 SafeJIT.X86.Sep.xrealloc_gbuf
spec_link_x86 SafeJIT.X86.Sep.emit_const_spec
spec_link_x86 SafeJIT.X86.Sep.gc_add_fn_spec
spec_link_x86 SafeJIT.X86.Sep.expect_spec
spec_link_x86 SafeJIT.X86.Sep.prop_index_spec
spec_link_x86 SafeJIT.X86.Sep.prop_name_spec
spec_link_x86 SafeJIT.X86.Sep.emit_prop_spec
spec_link_x86 SafeJIT.X86.Sep.load_lv_spec
spec_link_x86 SafeJIT.X86.Sep.parse_prec_spec
spec_link_x86 SafeJIT.X86.Sep.accept_spec
spec_link_x86 SafeJIT.X86.Sep.object_literal_spec
spec_link_x86 SafeJIT.X86.Sep.gc_add_spec
spec_link_x86 SafeJIT.X86.Sep.str_value_spec
spec_link_x86 SafeJIT.X86.Sep.mk_number_spec
spec_link_x86 SafeJIT.X86.Sep.pp_spec
spec_link_x86 SafeJIT.X86.Sep.emit_pop_spec
spec_link_x86 SafeJIT.X86.Sep.store_lv_spec
spec_link_x86 SafeJIT.X86.Sep.increment_spec
spec_link_x86 SafeJIT.X86.Sep.ppi_spec
spec_link_x86 SafeJIT.X86.Sep.add_patch_spec
spec_link_x86 SafeJIT.X86.Sep.free_rt
spec_link_x86 SafeJIT.X86.Sep.vd_spec
spec_link_x86 SafeJIT.X86.Sep.emit_jump_spec
spec_link_x86 SafeJIT.X86.Sep.js_error_spec
spec_link_x86 SafeJIT.X86.Sep.type_name_spec
spec_link_x86 SafeJIT.X86.Sep.gc_mark_spec
spec_link_x86 SafeJIT.X86.Sep.gc_spec
spec_link_x86 SafeJIT.X86.Sep.strncmpz_spec
spec_link_x86 SafeJIT.X86.Sep.strcpy_spec
spec_link_x86 SafeJIT.X86.Sep.snprintf_spec
spec_link_x86 SafeJIT.X86.Sep.atoi_spec
spec_link_x86 SafeJIT.X86.Sep.sprintf_spec
spec_link_x86 SafeJIT.X86.Sep.oom_part
spec_link_x86 SafeJIT.X86.Sep.str_new_spec
spec_link_x86 SafeJIT.X86.Sep.to_string_spec
spec_link_x86 SafeJIT.X86.Sep.print_value_spec
spec_link_x86 SafeJIT.X86.Sep.disasm_insn_spec
spec_link_x86 SafeJIT.X86.Sep.disasm_function_spec
spec_link_x86 SafeJIT.X86.Sep.finish_function_spec
spec_link_x86 SafeJIT.X86.Sep.fd_spec
spec_link_x86 SafeJIT.X86.Sep.sti_spec
spec_link_x86 SafeJIT.X86.Sep.cp_spec
spec_link_x86 SafeJIT.X86.Sep.to_number_spec
spec_link_x86 SafeJIT.X86.Sep.rt_set_elem_spec
spec_link_x86 SafeJIT.X86.Sep.str_new_specL
spec_link_x86 SafeJIT.X86.Sep.rt_get_elem_spec
spec_link_x86 SafeJIT.X86.Sep.rt_new_object_spec
spec_link_x86 SafeJIT.X86.Sep.array_new_spec
spec_link_x86 SafeJIT.X86.Sep.rt_new_array_spec
spec_link_x86 SafeJIT.X86.Sep.rt_set_prop_spec
spec_link_x86 SafeJIT.X86.Sep.rt_get_prop_spec
spec_link_x86 SafeJIT.X86.Sep.rt_get_length_spec
spec_link_x86 SafeJIT.X86.Sep.rt_truthy_spec
spec_link_x86 SafeJIT.X86.Sep.to_int32_spec
spec_link_x86 SafeJIT.X86.Sep.rt_unop_spec
spec_link_x86 SafeJIT.X86.Sep.memcmp_spec
spec_link_x86 SafeJIT.X86.Sep.strict_eq_spec
spec_link_x86 SafeJIT.X86.Sep.loose_eq_spec
spec_link_x86 SafeJIT.X86.Sep.rt_binop_spec
spec_link_x86 SafeJIT.X86.Jit.xwp_rtCall
spec_link_x86 SafeJIT.X86.Jit.xwp_Un
spec_link_x86 SafeJIT.X86.Jit.xwp_BinF
spec_link_x86 SafeJIT.X86.Jit.xwp_BinN
spec_link_x86 SafeJIT.X86.Jit.xwp_NOFB
spec_link_x86 SafeJIT.X86.Jit.xwp_SET_PROP
spec_link_x86 SafeJIT.X86.Jit.xwp_GET_PROP
spec_link_x86 SafeJIT.X86.Jit.xwp_NEW_OBJECT
spec_link_x86 SafeJIT.X86.Jit.xwp_GET_LENGTH
spec_link_x86 SafeJIT.X86.Jit.xwp_SET_ELEM
spec_link_x86 SafeJIT.X86.Jit.xwp_GET_ELEM
spec_link_x86 SafeJIT.X86.Jit.xwp_NEW_ARRAY
spec_link_x86 SafeJIT.X86.Jit.xwp_CALL
spec_link_x86 SafeJIT.X86.Jit.xwp_CJ
spec_link_x86 SafeJIT.X86.Jit.xwp_RETURN
spec_link_x86 SafeJIT.X86.Jit.xwp_JMP
spec_link_x86 SafeJIT.X86.Jit.xwp_CONST
spec_link_x86 SafeJIT.X86.Jit.xwp_SET_GLOBAL
spec_link_x86 SafeJIT.X86.Jit.xwp_GET_GLOBAL
spec_link_x86 SafeJIT.X86.Jit.xwp_SET_LOCAL
spec_link_x86 SafeJIT.X86.Jit.xwp_GET_LOCAL
spec_link_x86 SafeJIT.X86.Jit.xwp_DUP2
spec_link_x86 SafeJIT.X86.Jit.xwp_POP
spec_link_x86 SafeJIT.X86.Jit.xwp_exit
spec_link_x86 SafeJIT.X86.Jit.XSS_all
spec_link_x86 SafeJIT.X86.Sep.jit_enter_spec
spec_link_x86 SafeJIT.X86.Sep.jit_has_entry_spec
spec_link_x86 SafeJIT.X86.Sep.clock_gettime_spec
spec_link_x86 SafeJIT.X86.Sep.sqrt_spec
spec_link_x86 SafeJIT.X86.Sep.nativeFns_spec
spec_link_x86 SafeJIT.X86.Sep.ftell_spec
spec_link_x86 SafeJIT.X86.Sep.fseek_spec
spec_link_x86 SafeJIT.X86.Sep.fopen_spec
spec_link_x86 SafeJIT.X86.Sep.install_natives_spec
spec_link_x86 SafeJIT.X86.Sep.vm_init_spec
spec_link_x86 SafeJIT.X86.Sep.fclose_spec
spec_link_x86 SafeJIT.X86.Sep.fread_spec
spec_link_x86 SafeJIT.X86.Sep.perror_spec
spec_link_x86 SafeJIT.X86.Sep.usage_spec
spec_link_x86 SafeJIT.X86.Sep.main_spec

/-! `vm_call_spec`/`vm_call_body_spec` (which depend on `jit_compile_spec`) are closed by instance
search in `memory_safe`. -/

/-- **Memory safety of `safejit-x86_64`.**  Started on any arguments and on any file
system, the `safejit-x86_64` executable never gets stuck: it never
executes an invalid instruction, never accesses memory outside the mappings it is allowed to
access, and only makes well-formed system calls — including in the code its JIT compiler
generates.  Premise: the specification of the JIT compiler (`jit_compile_spec`), discharged in
`SafeFinal.memory_safe_final`. -/
theorem memory_safe
    [∀ G : EngineGS, SafeJIT.Holds (jit_compile_spec.Stmt (G := G) (J := x86Jit))] :
    BinarySafe :=
  memory_safe_of_cp (J := x86Jit) (by intro _ _; exact cp_spec)

end SafeJIT.X86.Sep
