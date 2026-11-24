import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.ToNum
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.X86.Sep.Intf.Value
import SafeJIT.Sep.Model.SetElem

/-! The interface of `SafeJIT.X86.Sep.SetElem`: `rt_set_elem`, as on RV64
(`SafeJIT.Sep.Intf.SetElem`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The stack words `rt_set_elem` needs: its 6-word frame above `to_number`'s. -/
def seWx (nj : Nat) : Nat := tnWx nj + 6

/-- `rt_set_elem(a, i, v)` (`0x407c50`): for valid values, store `v` into `a[i]` if `a` is an
array (growing it as needed) and return `v` (or exit with an error). -/
spec_theorem rt_set_elem_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {nj : Nat} (hcfg : Cfg f) (hrip : f .RIP = &rt_set_elem#64)
    (hpr' : pm'.r = true) (hal : (f .GPR)[4]!.toNat % 16 = 8)
    (hsl : 8 * seWx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗ □ valOk (f .GPR)[6]! -∗ □ valOk (f .GPR)[2]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * seWx nj)) (seWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(⌜(f' .GPR)[0]! = (f .GPR)[2]!⌝ ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * seWx nj)) (seWx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
