import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.ToInt32
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.X86.Sep.Intf.Value
import SafeJIT.Sep.Model.UnOp

/-! The interface of `SafeJIT.X86.Sep.UnOp`: `rt_unop`, as on RV64 (`SafeJIT.Sep.Intf.UnOp`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The stack words `rt_unop` needs: its 2-word frame above `to_int32.part.0`'s. -/
def uoWx (nj : Nat) : Nat := t32Wx nj + 2

/-- `rt_unop(op, a)` (`0x4079c0`): for a valid value `a`, a valid value (`!` gives a boolean),
or exit on a bad `op`. -/
spec_theorem rt_unop_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {nj : Nat} (hcfg : Cfg f) (hrip : f .RIP = &rt_unop#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * uoWx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[6]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * uoWx nj)) (uoWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        □ valOk (f' .GPR)[0]! ∗ ⌜uoP (f .GPR)[7]! (f' .GPR)[0]!⌝ ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * uoWx nj)) (uoWx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
