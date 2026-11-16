import SafeJIT.Holds
import SafeJITX86.Sep.Intf.Heap

/-! The interface of `SafeJITX86.Sep.ToStr`, as on RV64 (`SafeJIT.Sep.Intf.ToStrArr`):
`to_string(v)`, whose array case joins the elements by recursive calls, at most `1000` deep
(the `joining` stack).  The specification stays parametric in the `JitModel`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `njoining`. -/
abbrev tsNjA : Addr := &njoining#64
/-- `joining`, the arrays being joined. -/
abbrev tsJoinA : Addr := &joining#64

/-- `njoining = nj` and the `joining` stack. -/
def tsJoin (nj : Nat) : IP :=
  iprop(⌜nj ≤ 1000⌝ ∗ ptsN tsNjA (.own 1) rwPerm 4 (BitVec.ofNat 32 nj) ∗ slots tsJoinA 1000)

/-- The stack words `to_string` needs at join depth `nj`: `226` for its frame and callees, and
`28` per nested call. -/
def tsWx (nj : Nat) : Nat := 226 + 28 * (1000 - nj)

section ts
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `to_string(v)`'s specification at join depth `nj`: a string object. -/
def tsSpec (nj : Nat) (pm : Perm) : Prop :=
  ∀ (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (f : Regs),
    Cfg f → f .RIP = &to_string#64 → pm'.r = true →
    (f .GPR)[4]!.toNat % 16 = 8 → 8 * tsWx nj ≤ (f .GPR)[4]!.toNat →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (f .GPR)[7]! -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) -∗ rtWorld -∗ tsJoin nj -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ cs, objAt (f' .GPR)[0]! (.str cs) ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * tsWx nj)) (tsWx nj) ∗ rtWorld ∗ tsJoin nj)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `to_string` (`0x406350`) at every join depth. -/
spec_theorem to_string_spec {pm : Perm} (nj : Nat) (hnj : nj ≤ 1000) : tsSpec nj pm

end ts

end SafeJIT.X86.Sep
