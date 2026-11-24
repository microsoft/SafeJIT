import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.Sep.Model.CompPatch

/-! The interface of `SafeJIT.X86.Sep.CompPatch`, as on RV64 (`SafeJIT.Sep.Intf.CompPatch`):
`add_patch`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `add_patch(&v, &n, &cap, at)` (`0x4018c0`): append `at` (ECX) to the patch list at RDI. -/
spec_theorem add_patch_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {ps : List (BitVec 32)}
    (hcfg : Cfg f) (hrip : f .RIP = &add_patch#64) (hpr' : pm'.r = true)
    (h6 : (f .GPR)[6]! = (f .GPR)[7]! + 8#64) (h2 : (f .GPR)[2]! = (f .GPR)[7]! + 12#64)
    (hn : ps.length < 2 ^ 28) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 176) 22 -∗ rtWorld -∗ plAt (f .GPR)[7]! ps -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - 176) 22 ∗ rtWorld ∗ plAt (f .GPR)[7]! (ps ++ [(f .GPR)[1]!.setWidth 32]))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
