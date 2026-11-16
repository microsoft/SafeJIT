import SafeJITX86.Sep.SetElemArr
import SafeJITX86.Sep.Array

set_option linter.unusedSectionVars false
/-! The `undefined`-fill loop of `rt_set_elem` (`0x407dc0`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The fill loop's continuation at `0x407dd0`. -/
def seLoopK (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (b : Addr) (n : Nat) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = 0x407dd0#64 ∧ f' .GPR = fillG Gr b n⌝ -∗
    bytesAt b rwPerm (wordsBytes (List.replicate n undefV)) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- The fill loop at `0x407dc0`, at word `j` of `n`. -/
abbrev seLoop (E : CoPset) (Φ : Byte → IP) (Gr : Vector (BitVec 64) 16) (b : Addr) (n j : Nat) : Prop :=
  ∀ f : Regs, Cfg f → f .RIP = 0x407dc0#64 → f .GPR = fillG Gr b j →
    ⊢ codeAt 0x407c50#64 seCode -∗
      bytesAt b rwPerm (wordsBytes (List.replicate j undefV)) -∗
      anyBytes (b + BitVec.ofNat 64 (8 * j)) (8 * (n - j)) -∗
      seLoopK E Φ Gr b n -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

section
variable {E : CoPset} {Φ : Byte → IP} {Gr : Vector (BitVec 64) 16} {b : Addr} {n : Nat}

set_option maxHeartbeats 4000000 in
theorem se_iter (hn : b.toNat + 8 * n < 2 ^ 64) (h1 : Gr[1]! = b + BitVec.ofNat 64 (8 * n))
    (h2 : Gr[2]! = undefV) (j : Nat) (hj : j + 2 ≤ n)
    (hnext : j + 2 < n → seLoop E Φ Gr b n (j + 2)) : seLoop E Φ Gr b n j := by
  intro f hcfg hrip hgpr
  iintro #Hc Hw Hz K
  rw [show 8 * (n - j) = 8 * ((n - j - 2) + 1 + 1) by omega]
  ihave ⟨⟨%w0, H0⟩, Hz⟩ := anyBytes_succ8 _ $$ Hz
  ihave ⟨⟨%w1, H1⟩, Hz⟩ := anyBytes_succ8 _ $$ Hz
  rw [ptsN_eq_bytes 8 (b + BitVec.ofNat 64 (8 * j)) w0, ptsN_eq_bytes 8 _ w1]
  xstep Hc with H0 writes (bytesOf 8 undefV)
  all_goals try mside
  all_goals try (rw [h2]; mside)
  xstep Hc
  have ha : b + BitVec.ofNat 64 (8 * j) + 16#64 + 18446744073709551608#64 =
      b + BitVec.ofNat 64 (8 * j) + 8#64 := by bv_decide
  xstep Hc with H1 writes (bytesOf 8 undefV)
  all_goals try rw [ha]
  all_goals try mside
  all_goals try (rw [h2]; mside)
  xstep Hc
  xstep Hc
  have hc : b + BitVec.ofNat 64 (8 * j) + 16#64 = b + BitVec.ofNat 64 (8 * (j + 2)) := by
    rw [show 8 * (j + 2) = 8 * j + 16 by omega, BitVec.ofNat_add, BitVec.add_assoc]
  have hd : Gr[1]! - (b + BitVec.ofNat 64 (8 * (j + 2))) =
      BitVec.ofNat 64 (8 * n) - BitVec.ofNat 64 (8 * (j + 2)) := by
    rw [h1]
    generalize BitVec.ofNat 64 (8 * (j + 2)) = x
    generalize BitVec.ofNat 64 (8 * n) = y
    bv_omega
  rw [hc] at hrip hgpr
  rw [hd] at hrip
  ihave Hw := words_snoc j $$ [Hw H0]
  · iframe
  ihave Hw := words_snoc (j + 1) $$ [Hw H1]
  · rw [show 8 * (j + 1) = 8 * j + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]; iframe
  by_cases hl : j + 2 = n
  · rw [if_neg fun h => (ofBool_sub_eq_zero (a := 8 * n) (b := 8 * (j + 2)) (by omega) (by omega)).1 h
      (by omega)] at hrip
    subst hl
    unfold seLoopK
    iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]⟩ Hw
  · rw [if_pos ((ofBool_sub_eq_zero (a := 8 * n) (b := 8 * (j + 2)) (by omega) (by omega)).2
      (by omega))] at hrip
    iapply (hnext (by omega) f hcfg hrip hgpr) $$ Hc Hw [Hz] K
    rw [show n - (j + 2) = n - j - 2 by omega,
      show 8 * (j + 2) = 8 * j + 8 + 8 by omega, BitVec.ofNat_add, BitVec.ofNat_add]
    simp only [← BitVec.add_assoc]
    iexact Hz

theorem se_loop (hn : b.toNat + 8 * n < 2 ^ 64) (h1 : Gr[1]! = b + BitVec.ofNat 64 (8 * n))
    (h2 : Gr[2]! = undefV) : ∀ k j, j + 2 * k + 2 = n → seLoop E Φ Gr b n j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    exact se_iter hn h1 h2 j (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro j hj
    exact se_iter hn h1 h2 j (by omega) fun _ => ih (j + 2) (by omega)

end
end SafeJIT.X86.Sep
