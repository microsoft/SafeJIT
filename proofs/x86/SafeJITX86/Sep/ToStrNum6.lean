import SafeJITX86.Sep.ToStrNum5

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: classifying the decimal exponent. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem tsn_ule {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofBool ((BitVec.ofNat 32 a).usubOverflow (BitVec.ofNat 32 b)) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1) ↔ a ≤ b := by
  rw [ts_ult ha hb]
  have : (BitVec.ofBool (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = 1#1) ↔ a = b := by
    by_cases h : a = b
    · subst h; simp
    · have : BitVec.ofNat 32 a - BitVec.ofNat 32 b ≠ 0 := by
        intro h'; apply h; have := congrArg BitVec.toNat h'; simp [BitVec.toNat_sub] at this; omega
      rw [show (BitVec.ofNat 32 a - BitVec.ofNat 32 b == 0) = false from by simpa using this]; simp [h]
  rw [this]; omega

theorem tsn_sw_ofNat (K : Nat) (_h : K < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 K) = BitVec.ofNat 32 K := by
  apply BitVec.eq_of_toNat_eq; simp; try omega

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds sprintf_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x4066d0`: the exponent `e` (`n = e + 1` integer digits) picks the notation. -/
theorem tn_6d0 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ e K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4066d0#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ) (h13 : gpr32 f 13 = BitVec.ofNat 32 e)
    (h14 : gpr32 f 14 = BitVec.ofNat 32 (e + 1)) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 K)
    (he : e < 2 ^ 32) (hσ : σ ≤ 1) (hK1 : 1 ≤ K) (hK : K ≤ 17) (hlt : e ≤ 20 → e + 1 < K)
    (hL : L.length = 96) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  xstep Hc
  xstep Hc
  rw [h13] at hrip
  have u4 : (f .GPR)[4]! = sp - 216 := by rw [hgpr]; exact h4
  have u5 : (f .GPR)[5]! = sp - 120 := by rw [hgpr]; exact h5
  have u12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by rw [hgpr]; exact h12
  have u15 : (f .GPR)[15]! = BitVec.ofNat 64 K := by rw [hgpr]; exact h15
  simp only [gpr32, hG] at h13 h14
  by_cases h20 : e ≤ 20
  · rw [if_pos (by rw [tsn_ule he (by omega)]; omega)] at hrip
    have u14 : gpr32 f 14 = BitVec.ofNat 32 (e + 1) := by simp only [gpr32, hgpr]; exact h14
    have u15' : gpr32 f 15 = BitVec.ofNat 32 K := by
      simp only [gpr32, u15]; exact tsn_sw_ofNat K (by omega)
    iapply tn_8f8 (B := B) (ra := ra) (dq' := dq') (Gr := Gr) σ (e + 1) K hpr' hsl hal hcfg hrip
      u4 u5 u12 u14 u15' hσ (hlt h20) (by omega) (by omega) hL hB $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [tsn_ule he (by omega)]; omega)] at hrip
  have h13' : gpr32 f 13 = BitVec.ofNat 32 e := by simp only [gpr32, hgpr]; exact h13
  xstep Hc
  xstep Hc
  rw [h13'] at hrip
  have v4 : (f .GPR)[4]! = sp - 216 := by rw [hgpr]; exact h4
  have v5 : (f .GPR)[5]! = sp - 120 := by rw [hgpr]; exact h5
  have v12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by rw [hgpr]; exact h12
  have v15 : (f .GPR)[15]! = BitVec.ofNat 64 K := by rw [hgpr]; exact h15
  by_cases hx : e < 4294967290
  · rw [if_pos (by rw [ts_ult he (by omega)]; omega)] at hrip
    iapply tn_870 (B := B) (ra := ra) (dq' := dq') (Gr := Gr) σ K hpr' hsl hal hcfg hrip
      v4 v5 v12 v15 hσ hK1 (by omega) hL hB $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [ts_ult he (by omega)]; omega)] at hrip
  have v13 : gpr32 f 13 = BitVec.ofNat 32 (4294967295 - (4294967295 - e)) := by
    rw [show 4294967295 - (4294967295 - e) = e by omega]; simp only [gpr32, hgpr]; exact h13
  iapply tn_6e4 (B := B) (ra := ra) (dq' := dq') (Gr := Gr) σ (4294967295 - e) K hpr' hsl hcfg hrip
    v4 v5 v12 v13 v15 (by omega) (by omega) (by omega) hL hB $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
