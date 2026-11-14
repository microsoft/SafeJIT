import SafeJIT.Holds
import SafeJIT.Jit.Intf.JcOps
import SafeJIT.Jit.ObjExec

/-! The interface of `SafeJIT.Jit.IcCheckBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `gen_ic_check`: the inline-cache shape check

`ic_check_bin`: `gen_ic_check(j, miss)` emits `genIcCheck A0 A1` and stores the
three miss branches' indices in `miss[0..2]`. -/
namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers in `gen_ic_check`'s body: `sp` moved down 32, `s0 = j`, `s1 = miss`. -/
def IcI (x z : Nat → BitVec 64) (m : Addr) : Prop :=
  Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) ∧ z 2 = x 2 - 32 ∧ z 8 = x 10 ∧ z 9 = m
theorem IcI.upd {x z : Nat → BitVec 64} {m : Addr} (g : IcI x z m) {r : Nat} (v : BitVec 64)
    (hr : r ∈ 1 :: callerSaved) : IcI x (updX z r v) m := by
  obtain ⟨h, h2, h8, h9⟩ := g
  have hr' : r ≠ 2 ∧ r ≠ 8 ∧ r ≠ 9 := by simp [callerSaved] at hr; omega
  refine ⟨clob_upd h (by simp only [List.mem_cons] at hr ⊢; rcases hr with h | h; exact .inl h; exact .inr (.inr (.inr (.inr h)))), ?_, ?_, ?_⟩
  · simp [updX, hr'.1.symm, h2]
  · simp [updX, hr'.2.1.symm, h8]
  · simp [updX, hr'.2.2.symm, h9]
variable [G : EngineGS]

set_option hygiene false in
/-- Peel register updates off an `IcI` goal. -/
macro "ici" : tactic => `(tactic| (repeat (apply IcI.upd <;> try decide)))
/-- `gen_ic_check(j, miss)` (`40005da4`): emit `genIcCheck A0 A1`, storing the three miss branches
in `miss[0..2]`; returns 3. -/
spec_theorem ic_check_bin {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W} {m : Addr}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (h11 : x 11 = m) (hm : m.toNat % 4 = 0) (hl : ws.length + 12 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 224) 28 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ jBuf (x 10) ws -∗ word4 m -∗ word4 (m + 4#64) -∗ word4 (m + 8#64) -∗
      (∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = 3#64⌝ -∗ slots (x 2 - 224) 28 -∗ osIs os -∗
        stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) (ws ++ icW) -∗
        ptsN m (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 2)) -∗
        ptsN (m + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 7)) -∗
        ptsN (m + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 10)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_ic_check#64, x, f⟩) {{ Φ }}

end SafeJIT.Jit
