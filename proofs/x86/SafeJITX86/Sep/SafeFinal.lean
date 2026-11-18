import SafeJITX86.Sep.Safe
import SafeJITX86.Jit.XJcSpec
import SafeJITX86.Jit.XJcMain
import SafeJITX86.Jit.XJcEnd
import SafeJITX86.Jit.XJcFin
import SafeJITX86.Jit.XJcFix
import SafeJITX86.Jit.XJcTest
import SafeJITX86.Jit.XJcIter
import SafeJITX86.Jit.XJcEntE
import SafeJITX86.Jit.XJcEntD11
import SafeJITX86.Jit.XLiSpec
import SafeJITX86.Jit.XBranchFwdSpec
import SafeJITX86.Jit.TagOf
import SafeJITX86.Jit.BoxInt
import SafeJITX86.Jit.CallM
import SafeJITX86.Jit.SetBool
import SafeJITX86.Jit.XCnSpec
import SafeJITX86.Jit.XhElemAddr
import SafeJITX86.Jit.XhForgetAll
import SafeJITX86.Jit.XhGuardArray
import SafeJITX86.Jit.XhGuardBool
import SafeJITX86.Jit.XhGuardInt
import SafeJITX86.Jit.XhIcCheck
import SafeJITX86.Jit.XhJumpToPcIf
import SafeJITX86.Jit.XhLoadDouble
import SafeJITX86.Jit.XhStrategy
import SafeJITX86.Jit.AluI8
import SafeJITX86.SpecParam

/-! Unconditional memory safety of the x86 binary, modulo the `Holds` instances
that are still unproved (explicit section variables below). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep

-- Remaining proof obligations (no `spec_holds` yet). `xji_case`'s eventual proof
-- (Jit/XJcIter* files) will additionally consume `xh_gen_binop_spec`.
variable [∀ G : EngineGS,
    SafeJIT.Holds (emit_os_spec.Stmt (G := G) (J := x86Jit))]
variable [∀ G : EngineGS, SafeJIT.Holds (xji_case.Stmt (G := G))]

theorem memory_safe_final : BinarySafeOn NoDbg := by
  haveI : ∀ G : EngineGS, SafeJIT.Holds (jit_compile_spec.Stmt (G := G) (J := x86Jit)) :=
    fun _ => inferInstance
  exact memory_safe

end SafeJIT.X86.Sep
