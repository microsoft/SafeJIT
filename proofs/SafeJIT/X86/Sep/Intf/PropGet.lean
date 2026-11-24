import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.X86.Sep.Intf.Value
import SafeJIT.Sep.Model.PropGet

/-! The interface of `SafeJIT.X86.Sep.PropGet`: `rt_get_prop`, as on RV64
(`SafeJIT.Sep.Intf.PropGet`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `rt_get_prop(v, ic)` (`0x4080a0`): property `n` of `v` through the inline cache `ic`;
`undefined` if `v` is not an object or lacks it; throws on `null` and `undefined` (through
`js_error`, hence the ABI stack alignment). -/
spec_theorem rt_get_prop_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {n : Nat} (hcfg : Cfg f) (hrip : f .RIP = &rt_get_prop#64)
    (hpr' : pm'.r = true) (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1592 ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (f .GPR)[7]! -∗ □ propName n -∗ icCell (f .GPR)[6]! n -∗
      slots ((f .GPR)[4]! - 1584) 198 -∗ rtWorld -∗ □ Φ 1 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(valOk (f' .GPR)[0]! ∗
        icCell (f .GPR)[6]! n ∗ slots ((f .GPR)[4]! - 1584) 198 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
