import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.ToNum
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.X86.Sep.Intf.Value
import SafeJIT.Sep.Model.GetElem

/-! The interface of `SafeJIT.X86.Sep.GetElem`: `rt_get_elem`, as on RV64
(`SafeJIT.Sep.Intf.GetElem`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The stack words `rt_get_elem` needs: its 2-word frame above `to_number`'s. -/
def geWx (nj : Nat) : Nat := tnWx nj + 2

/-- `rt_get_elem(a, i)` (`0x407ac0`): for valid values `a` and `i`, a valid value (or exit with
an error). -/
spec_theorem rt_get_elem_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {nj : Nat} (hcfg : Cfg f) (hrip : f .RIP = &rt_get_elem#64)
    (hpr' : pm'.r = true) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 8 * geWx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗ □ valOk (f .GPR)[6]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * geWx nj)) (geWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(□ valOk (f' .GPR)[0]! ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * geWx nj)) (geWx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
