import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Eq
import SafeJIT.X86.Sep.Intf.ToNum

/-! The interface of `SafeJIT.X86.Sep.LooseEq`: `loose_eq`, as on RV64 (`loose_eq_spec` in
`SafeJIT.Sep.Intf.Eq`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The stack words `loose_eq` needs: its 4-word frame above `to_number`'s. -/
def leWx (nj : Nat) : Nat := tnWx nj + 4

/-- `loose_eq(a, b)` (`0x407020`) for valid values: a boolean in AL (the upper bits of RAX
are unspecified). -/
spec_theorem loose_eq_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {nj : Nat} (hcfg : Cfg f) (hrip : f .RIP = &loose_eq#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * leWx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗ □ valOk (f .GPR)[6]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * leWx nj)) (leWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]!.setWidth 8 = 0#8 ∨ (f' .GPR)[0]!.setWidth 8 = 1#8⌝ ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * leWx nj)) (leWx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
