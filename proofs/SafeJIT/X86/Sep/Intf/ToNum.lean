import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.ToStr
import SafeJIT.X86.Sep.Intf.StrncmpZ
import SafeJIT.X86.Sep.Intf.Strtod
import SafeJIT.Sep.Model.ToNum

/-! The interface of `SafeJIT.X86.Sep.ToNum`: `to_number`, as on RV64 (`SafeJIT.Sep.Intf.ToNum`).
The result (a `double` in XMM0) is not specified, as on RV64. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The stack words `to_number` needs: its 6-word frame above `to_string`'s. -/
def tnWx (nj : Nat) : Nat := tsWx nj + 6

/-- `to_number(v)` (`0x406d80`). -/
spec_theorem to_number_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {nj : Nat} (hcfg : Cfg f) (hrip : f .RIP = &to_number#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * tnWx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
