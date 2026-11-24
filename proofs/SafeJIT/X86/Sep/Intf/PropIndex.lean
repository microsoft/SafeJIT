import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Globals
import SafeJIT.Sep.Model.PropIndex

/-! The interface of `SafeJIT.X86.Sep.PropIndex`: `prop_index` and `vm_init`, as on RV64
(`SafeJIT.Sep.Intf.PropIndex`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `prop_index(name)` (`0x407f90`): the index of the property `name`, interned if new. -/
spec_theorem prop_index_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &prop_index#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1616 ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName (f .GPR)[7]! -∗ slots ((f .GPR)[4]! - 1616) 202 -∗ propsInv -∗
      rtWorld -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ i : Nat,
        ⌜(f' .GPR)[0]! = BitVec.ofNat 64 i⌝ ∗ □ propName i ∗
        slots ((f .GPR)[4]! - 1616) 202 ∗ propsInv ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `vm_stack` and `vm_stack_end` before `vm_init`. -/
def vmVars : IP := iprop(∃ a b : BitVec 64, ptsN &vm_stack#64 (.own 1) rwPerm 8 a ∗
  ptsN &vm_stack_end#64 (.own 1) rwPerm 8 b)
/-- The interpreter's value stack: `vm_stack = p`, `vm_stack_end = p + 8 MiB`, and the block. -/
def vmStackIs (p : Addr) : IP := iprop(ptsN &vm_stack#64 (.own 1) rwPerm 8 p ∗
  ptsN &vm_stack_end#64 (.own 1) rwPerm 8 (p + 0x800000#64) ∗ mblock p 0x800000 (List.replicate 0x800000 0))

/-- `vm_init()` (`0x405330`): allocate the value stack, install the natives and intern `"length"`. -/
spec_theorem vm_init_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &vm_init#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1664 ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 1664) 208 -∗ vmVars -∗ globalsInv -∗ rtWorld -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ p,
        slots ((f .GPR)[4]! - 1664) 208 ∗ vmStackIs p ∗ globalsInv ∗ rtWorld)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
