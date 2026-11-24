import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.ToInt32
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.Intf.Heap
import SafeJIT.X86.Sep.Intf.Value
import SafeJIT.Sep.Model.BinopT

/-! The interface of `SafeJIT.X86.Sep.Binop`: `rt_binop`, as on RV64
(`SafeJIT.Sep.Intf.BinopT`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The stack words `rt_binop` needs: its 12-word frame (six saved registers, 5 words of
locals and its calls' return-address slot) above `to_int32.part.0`'s (the deepest callee). -/
def boWx (nj : Nat) : Nat := t32Wx nj + 12

/-- `rt_binop(op, a, b)` (`0x407310`): for valid values `a` and `b`, a valid value (the
comparisons give a boolean), or exit (a bad `op`, or out of memory). -/
spec_theorem rt_binop_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {nj : Nat} (hcfg : Cfg f) (hrip : f .RIP = &rt_binop#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * boWx nj ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[6]! -∗ □ valOk (f .GPR)[2]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * boWx nj)) (boWx nj) -∗ rtWorld -∗ joinSt nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        □ valOk (f' .GPR)[0]! ∗ ⌜boP (f .GPR)[7]! (f' .GPR)[0]!⌝ ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * boWx nj)) (boWx nj) ∗ rtWorld ∗ joinSt nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
