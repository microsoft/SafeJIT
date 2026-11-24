import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.Sep.Model.Object

/-! The interface of `SafeJIT.X86.Sep.NewObject`, as on RV64 (`SafeJIT.Sep.Intf.NewObject`):
`rt_new_object`, a fresh empty object of the root shape. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `rt_new_object()` (`0x408020`): a new empty object of the root shape. -/
spec_theorem rt_new_object_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &rt_new_object#64) (hpr' : pm'.r = true) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ shapeAt rootShapeA [] -∗ slots ((f .GPR)[4]! - 128) 16 -∗ rtWorld -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ p, ⌜(f' .GPR)[0]! = objTag ||| p⌝ ∗
        objAt p .obj ∗ slots ((f .GPR)[4]! - 128) 16 ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
