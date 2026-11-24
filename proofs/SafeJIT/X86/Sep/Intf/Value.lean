import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.Sep.Model.Value

/-! The interface of `SafeJIT.X86.Sep.Value`, as on RV64 (`SafeJIT.Sep.Intf.Value`):
`type_name`, `rt_truthy` and `rt_get_length`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `type_name(v)` (`0x406cf0`): a constant name of `v`'s type. -/
spec_theorem type_name_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &type_name#64) (hpr' : pm'.r = true) :
    ⊢ □ rtCtx pm -∗ □ valOk (f .GPR)[7]! -∗ rtWorld -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(tyName pm (f' .GPR)[0]! ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `rt_truthy(v)` (`0x407250`): `0` or `1` in AL (a C `bool`: the upper bits of RAX are
unspecified, as `setne %al` leaves them). -/
spec_theorem rt_truthy_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &rt_truthy#64) (hpr' : pm'.r = true) :
    ⊢ □ rtCtx pm -∗ □ valOk (f .GPR)[7]! -∗ rtWorld -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]!.setWidth 8 = 0 ∨ (f' .GPR)[0]!.setWidth 8 = 1⌝ ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `rt_get_length(v)` (`0x407ea0`): the length of a string or array, the `length` property
of an object, `undefined` for other values; throws on `null` and `undefined` (through
`js_error`, hence the ABI stack alignment). -/
spec_theorem rt_get_length_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &rt_get_length#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1592 ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (f .GPR)[7]! -∗ slots ((f .GPR)[4]! - 1584) 198 -∗ rtWorld -∗ □ Φ 1 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(valOk (f' .GPR)[0]! ∗
        slots ((f .GPR)[4]! - 1584) 198 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
