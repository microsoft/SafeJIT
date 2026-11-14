import SafeJIT.Holds
import SafeJIT.Sep.Intf.Memset
import SafeJIT.Jit.Intf.GuardBin

/-! The interface of `SafeJIT.Jit.ForgetAllBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! The binary spec of `forget_all`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem slt_ofNat64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  have h1 : (BitVec.ofNat 64 a).toInt = a := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  have h2 : (BitVec.ofNat 64 b).toInt = b := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, h1, h2]; simp
variable [G : EngineGS]

/-- `forget_all(j)` (`400052e0`): reset the type arrays. It calls only `memset`, a leaf, so it needs just its
own 2 slots. -/
def ForgetAllSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (i : JIn) (s : JS)
  (fp : Addr) (dq : DFrac), x 0 = 0 → (x 2).toNat % 16 = 0 → (x 10).toNat % 8 = 0 → fp.toNat % 8 = 0 →
  s.stype.length = i.fc.maxStack → s.ltype.length = max i.fc.nlocals 1 →
  ⊢ textCode -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
    □ ptsN (fp + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.maxStack) -∗
    ptsN (x 10) dq rwPerm 8 fp -∗ slots (x 2 - BitVec.ofNat 64 (8 * 2)) 2 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗
    (ptsN (x 10) dq rwPerm 8 fp -∗ jK x f os 2 forgetAll i s Φ) -∗
    WP (AExpr.run ⟨&forget_all#64, x, f⟩) {{ Φ }}
spec_theorem forget_all_bin : ForgetAllSpec

end SafeJIT.Jit
