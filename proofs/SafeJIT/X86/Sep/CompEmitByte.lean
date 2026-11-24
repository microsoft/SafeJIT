/-
`emit_byte.isra.0` (`0x4019c0`) on the whole emitter state: `emit_byte_spec` framed onto `emAt`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.CompOps
import SafeJIT.X86.Sep.Intf.CompState

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_byte_spec.Stmt]

spec_holds emit_byte_em := by
  iintro #HC #HΦ HV Hs HW HE Hra K
  unfold emAt
  icases HE with ⟨%hb, HB, H1, H2, H3, H4, H5, H6⟩
  iapply emit_byte_spec (code := e.code) (depth := e.depth) (tgt := e.tgt) hcfg hrip hpr' hal hsl $$
    HC HΦ HV Hs HW HB Hra
  iintro %f' %hret ⟨Hs, HW, HV, HB⟩ Hra
  iapply K $$ %f' %hret [Hs HW HV HB H1 H2 H3 H4 H5 H6] Hra
  simp only []
  dsimp only [Em.emitByte]
  iframe
  isplitl []
  · ipureintro; exact hb
  iapply ptsN_cong rfl (by split <;> simp_all) $$ H3

end SafeJIT.X86.Sep
