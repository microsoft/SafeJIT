import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.X86.Sep.Intf.Value
import SafeJIT.Sep.Model.PropSet

/-! The interface of `SafeJIT.X86.Sep.PropSet`: `rt_set_prop`, as on RV64
(`SafeJIT.Sep.Intf.PropSet`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `rt_set_prop(v, ic, w)` (`0x408180`): set property `n` of `v` to `w` through the inline
cache `ic` (a no-op unless `v` is an object), adding the property (a shape transition) if
needed, and return `w`; throws on `null` and `undefined`. -/
spec_theorem rt_set_prop_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {n : Nat} (hcfg : Cfg f) (hrip : f .RIP = &rt_set_prop#64)
    (hpr' : pm'.r = true) (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1640 ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (f .GPR)[7]! -∗ □ valOk (f .GPR)[2]! -∗ □ propName n -∗
      icCell (f .GPR)[6]! n -∗ slots ((f .GPR)[4]! - 1632) 204 -∗ rtWorld -∗ shapesInv -∗ □ Φ 1 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(⌜(f' .GPR)[0]! = (f .GPR)[2]!⌝ ∗
        icCell (f .GPR)[6]! n ∗ slots ((f .GPR)[4]! - 1632) 204 ∗ rtWorld ∗ shapesInv)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
