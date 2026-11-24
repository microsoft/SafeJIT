import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.ToNum

/-! The interface of `to_int32.part.0` (`0x406f50`), the non-`int` path of `to_int32`
(RV64: `to_int32_spec` in `SafeJIT.Sep.Intf.Binop`), stated here for its caller `rt_unop`.
It converts with `to_number`, then reduces modulo `2^32` (with x87 `fprem`, or `fmod`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The stack words `to_int32.part.0` needs: its 4-word frame above `to_number`'s. -/
def t32Wx (nj : Nat) : Nat := tnWx nj + 4

/-- `to_int32.part.0(v)` (`0x406f50`): some `int32` in EAX (RAX unconstrained). -/
spec_theorem to_int32_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {nj : Nat} (hcfg : Cfg f) (hrip : f .RIP = &to_int32#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * t32Wx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * t32Wx nj)) (t32Wx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * t32Wx nj)) (t32Wx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
