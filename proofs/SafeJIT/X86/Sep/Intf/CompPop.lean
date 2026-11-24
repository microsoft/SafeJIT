import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.Sep.Model.CompPop

/-! The interface of `SafeJIT.X86.Sep.CompPop`, as on RV64 (`SafeJIT.Sep.Intf.CompPop`):
`emit_pop`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `emit_pop(c)` (`0x402010`): emit a `POP`, applying the two peepholes. -/
spec_theorem emit_pop_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)}
    (hcfg : Cfg f) (hrip : f .RIP = &emit_pop#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1880 ≤ (f .GPR)[4]!.toNat)
    (hI : e.Inv opn) (hs1 : 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots ((f .GPR)[4]! - 1872) 234 -∗ rtWorld -∗
      ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        slots ((f .GPR)[4]! - 1872) 234 ∗ rtWorld ∗ cpVarsF fa ∗
        ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e.emitPop)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
