import SafeJIT.Jit.Intf.ForgetAllBin
import SafeJIT.Jit.Intf.LdxBin
import SafeJIT.Jit.Intf.LiBin
import SafeJIT.Jit.Intf.LoadStackBin
import SafeJIT.Jit.Intf.PatchBin
import SafeJIT.Jit.Intf.Put
import SafeJIT.Jit.Intf.IntOps
import SafeJIT.Jit.Intf.StrategyBin
import SafeJIT.Jit.Intf.Cond
import SafeJIT.Jit.Intf.Prologue
import SafeJIT.Jit.Intf.Ops
import SafeJIT.Jit.Intf.Emit
import SafeJIT.Jit.Intf.Li
import SafeJIT.Sep.Intf.BinopF
import SafeJIT.Sep.Intf.LibcSys
import SafeJIT.Sep.Intf.Alloc
import SafeJIT.Sep.Intf.Eq
import SafeJIT.Sep.Intf.Spec
import SafeJIT.Sep.Intf.Memset
import SafeJIT.Sep.Intf.Runtime

/-! # The callee specifications of the `jit_compile` proofs

The proofs of the code generators (`GenW` … `GJcE`) assume the specifications of the
functions and code fragments they use. `GDeps` bundles these `Holds` assumptions so that
the proofs take a single instance argument; `JcSpec` builds it from the `Holds` variables
of `vc_holds` (with `GDeps.of`). -/

namespace SafeJIT.Jit
open SafeJIT.Sep

class GDeps [G : EngineGS] : Prop where
  h_ScrSeg_deoptIf : Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt
  h_ScrSeg_ite : Holds SafeJIT.Jit.ScrSeg.ite.Stmt
  h_forget_all_bin : Holds SafeJIT.Jit.forget_all_bin.Stmt
  h_ldx_bin : Holds SafeJIT.Jit.ldx_bin.Stmt
  h_li_bin : Holds SafeJIT.Jit.li_bin.Stmt
  h_load_stack_bin : Holds SafeJIT.Jit.load_stack_bin.Stmt
  h_patch_bin : Holds SafeJIT.Jit.patch_bin.Stmt
  h_put_bin : Holds SafeJIT.Jit.put_bin.Stmt
  h_scr_SEXT_W : Holds SafeJIT.Jit.scr_SEXT_W.Stmt
  h_sdx_bin : Holds SafeJIT.Jit.sdx_bin.Stmt
  h_strategy_spec : Holds SafeJIT.Jit.strategy_spec.Stmt
  h_wp_cjTail : Holds SafeJIT.Jit.wp_cjTail.Stmt
  h_wp_epi : Holds SafeJIT.Jit.wp_epi.Stmt
  h_wp_ldF : Holds SafeJIT.Jit.wp_ldF.Stmt
  h_wp_ldx : Holds SafeJIT.Jit.wp_ldx.Stmt
  h_wp_li : Holds SafeJIT.Jit.wp_li.Stmt
  h_wp_sdx : Holds SafeJIT.Jit.wp_sdx.Stmt
  h_wp_stF : Holds SafeJIT.Jit.wp_stF.Stmt
  h_bo_ret : Holds SafeJIT.Sep.bo_ret.Stmt
  h_flush_icache_spec : Holds SafeJIT.Sep.flush_icache_spec.Stmt
  h_free_any : Holds SafeJIT.Sep.free_any.Stmt
  h_loose_eq_spec : Holds SafeJIT.Sep.loose_eq_spec.Stmt
  h_memcpy_spec : Holds SafeJIT.Sep.memcpy_spec.Stmt
  h_memset_spec : Holds SafeJIT.Sep.memset_spec.Stmt
  h_mmap_spec : Holds SafeJIT.Sep.mmap_spec.Stmt
  h_mprotect_spec : Holds SafeJIT.Sep.mprotect_spec.Stmt
  h_munmap_spec : Holds SafeJIT.Sep.munmap_spec.Stmt
  h_strict_eq_spec : Holds SafeJIT.Sep.strict_eq_spec.Stmt
  h_xmalloc_spec : Holds SafeJIT.Sep.xmalloc_spec.Stmt
  h_xrealloc_spec : Holds SafeJIT.Sep.xrealloc_spec.Stmt

attribute [instance] GDeps.h_ScrSeg_deoptIf GDeps.h_ScrSeg_ite GDeps.h_forget_all_bin GDeps.h_ldx_bin GDeps.h_li_bin GDeps.h_load_stack_bin GDeps.h_patch_bin GDeps.h_put_bin GDeps.h_scr_SEXT_W GDeps.h_sdx_bin GDeps.h_strategy_spec GDeps.h_wp_cjTail GDeps.h_wp_epi GDeps.h_wp_ldF GDeps.h_wp_ldx GDeps.h_wp_li GDeps.h_wp_sdx GDeps.h_wp_stF GDeps.h_bo_ret GDeps.h_flush_icache_spec GDeps.h_free_any GDeps.h_loose_eq_spec GDeps.h_memcpy_spec GDeps.h_memset_spec GDeps.h_mmap_spec GDeps.h_mprotect_spec GDeps.h_munmap_spec GDeps.h_strict_eq_spec GDeps.h_xmalloc_spec GDeps.h_xrealloc_spec

theorem GDeps.of [G : EngineGS]
    [Holds SafeJIT.Jit.ScrSeg.deoptIf.Stmt]
    [Holds SafeJIT.Jit.ScrSeg.ite.Stmt]
    [Holds SafeJIT.Jit.forget_all_bin.Stmt]
    [Holds SafeJIT.Jit.ldx_bin.Stmt]
    [Holds SafeJIT.Jit.li_bin.Stmt]
    [Holds SafeJIT.Jit.load_stack_bin.Stmt]
    [Holds SafeJIT.Jit.patch_bin.Stmt]
    [Holds SafeJIT.Jit.put_bin.Stmt]
    [Holds SafeJIT.Jit.scr_SEXT_W.Stmt]
    [Holds SafeJIT.Jit.sdx_bin.Stmt]
    [Holds SafeJIT.Jit.strategy_spec.Stmt]
    [Holds SafeJIT.Jit.wp_cjTail.Stmt]
    [Holds SafeJIT.Jit.wp_epi.Stmt]
    [Holds SafeJIT.Jit.wp_ldF.Stmt]
    [Holds SafeJIT.Jit.wp_ldx.Stmt]
    [Holds SafeJIT.Jit.wp_li.Stmt]
    [Holds SafeJIT.Jit.wp_sdx.Stmt]
    [Holds SafeJIT.Jit.wp_stF.Stmt]
    [Holds SafeJIT.Sep.bo_ret.Stmt]
    [Holds SafeJIT.Sep.flush_icache_spec.Stmt]
    [Holds SafeJIT.Sep.free_any.Stmt]
    [Holds SafeJIT.Sep.loose_eq_spec.Stmt]
    [Holds SafeJIT.Sep.memcpy_spec.Stmt]
    [Holds SafeJIT.Sep.memset_spec.Stmt]
    [Holds SafeJIT.Sep.mmap_spec.Stmt]
    [Holds SafeJIT.Sep.mprotect_spec.Stmt]
    [Holds SafeJIT.Sep.munmap_spec.Stmt]
    [Holds SafeJIT.Sep.strict_eq_spec.Stmt]
    [Holds SafeJIT.Sep.xmalloc_spec.Stmt]
    [Holds SafeJIT.Sep.xrealloc_spec.Stmt]
    : GDeps := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end SafeJIT.Jit
