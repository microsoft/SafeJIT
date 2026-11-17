import SafeJITX86.Sep.ToStrNum4

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: dispatching the inline copy of the integer digits. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem tsn_sw8_of {x : BitVec 64} {n : Nat} (h : BitVec.setWidth 32 x = BitVec.ofNat 32 n) :
    BitVec.setWidth 8 x = BitVec.setWidth 8 (BitVec.ofNat 64 n) := by
  have := congrArg (BitVec.setWidth 8) h
  rw [BitVec.setWidth_setWidth_of_le _ (by omega)] at this
  rw [this]; apply BitVec.eq_of_toNat_eq; simp; try omega

theorem tsn_ad_bk (b : BitVec 64) (a n k : Nat) (hk : k ≤ a + n) (hn : n < 2 ^ 32) (ha : a < 2 ^ 32)
    (c : BitVec 64) (hc : c = BitVec.ofNat 64 (2 ^ 64 - k)) :
    b + BitVec.ofNat 64 a + BitVec.setWidth 64 (BitVec.ofNat 32 n) + c = b + BitVec.ofNat 64 (a + n - k) := by
  subst hc; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

set_option hygiene false in
/-- The register facts `tn_92c` needs, re-derived from the `set!` chain. -/
macro "tsufacts" : tactic => `(tactic| (
  have u4 : (f .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have u5 : (f .GPR)[5]! = sp - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  have u12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have u8 : (f .GPR)[8]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hG, h14]
    exact tsn_sx_ofNat _ (by omega)
  have u6 : (f .GPR)[6]! = sp - 216 + 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; rfl
  have u14 : gpr32 f 14 = BitVec.ofNat 32 n := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  have u15 : gpr32 f 15 = BitVec.ofNat 32 K := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15))

theorem tsn_ofb_ne (n : Nat) (h0 : 0 < n) (h : n < 4) :
    ¬ (BitVec.ofBool (BitVec.ofNat 32 n == 0) = 1#1) := by
  have H : ∀ m : Fin 4, 0 < m.val → ¬ (BitVec.ofBool (BitVec.ofNat 32 m.val == 0) = 1#1) := by decide
  exact H ⟨n, h⟩ h0

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x4068f8`: the inline copy of the `n ≤ 21` integer digits to `o + σ`. -/
theorem tn_8f8 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ n K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x4068f8#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ) (h14 : gpr32 f 14 = BitVec.ofNat 32 n)
    (h15 : gpr32 f 15 = BitVec.ofNat 32 K)
    (hσ : σ ≤ 1) (hn : n < K) (hn21 : n ≤ 21) (hK : K ≤ 30) (hL : L.length = 96)
    (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  simp only [gpr32, hG] at h14 h15
  xstep Hc
  xstep Hc
  have i14 : gpr32 f 14 = BitVec.ofNat 32 n := by tsg32n [h14]
  xstep Hc
  xstep Hc
  rw [i14] at hrip
  have u4 : (f .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have u5 : (f .GPR)[5]! = sp - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  have u12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have u8 : (f .GPR)[8]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hG, h14]
    exact tsn_sx_ofNat _ (by omega)
  have u6 : (f .GPR)[6]! = sp - 216 + 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; rfl
  have u14 : gpr32 f 14 = BitVec.ofNat 32 n := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  have u15 : gpr32 f 15 = BitVec.ofNat 32 K := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  by_cases h8n : 8 ≤ n
  · rw [if_pos (by rw [ts_uge (by omega) (by omega)]; omega)] at hrip
    iapply tn_ad0 (B := B) (ra := ra) (dq' := dq') (Gr := Gr) σ n K hpr' hsl hal hcfg hrip u4 u5 u12 u8 u6
      u14 u15 hσ h8n hn hn21 hK hL hB $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [ts_uge (by omega) (by omega)]; omega)] at hrip
  xstep Hc
  xstep Hc
  rw [tsn_sw8_of h14] at hrip
  by_cases h4n : 4 ≤ n
  · rw [if_pos (by rw [ts_b4 n (by omega)]; omega)] at hrip
    xstep Hc with Hl (v := leBytes 4 fun j => L.getD (16 + j) 0)
    all_goals try tsbside 16 [h4, hL]
    obtain ⟨w1, hw1⟩ : ∃ w, w = gpr32 f 0 := ⟨_, rfl⟩
    xstep Hc with Hb writes (tsPut B σ 4 w1)
    all_goals try (subst hw1; tsbside σ [h12, hB])
    have k14 : BitVec.setWidth 32 (f .GPR)[14]! = BitVec.ofNat 32 n := by tsg32n [h14]
    have k14' : gpr32 f 14 = BitVec.ofNat 32 n := k14
    xstep Hc
    have k0 : BitVec.setWidth 32 (f .GPR)[0]! = BitVec.ofNat 32 n := by tsg32n [k14]; try simp
    have k0' : gpr32 f 0 = BitVec.ofNat 32 n := k0
    xstep Hc with Hl (v := leBytes 4 fun j => L.getD (16 + n - 4 + j) 0)
    all_goals try rw [h4, k14', tsn_ad_bk _ 16 n 4 (by omega) (by omega) (by omega) _ rfl]
    all_goals try tsbside (16 + n - 4) [hL]
    obtain ⟨w2, hw2⟩ : ∃ w, w = gpr32 f 2 := ⟨_, rfl⟩
    have hB1 : (tsPut B σ 4 w1).length = 64 := by simp only [tsPut_len]; omega
    generalize tsPut B σ 4 w1 = B1 at hB1 ⊢
    xstep Hc with Hb writes (tsPut B1 (σ + n - 4) 4 w2)
    all_goals try rw [h12, k0', tsn_ad_bk _ σ n 4 (by omega) (by omega) (by omega) _ rfl]
    all_goals try (subst hw2; tsbside (σ + n - 4) [hB1])
    xstep Hc
    tsufacts
    iapply tn_92c (B := tsPut B1 (σ + n - 4) 4 w2)
      (ra := ra) (dq' := dq') (Gr := Gr) σ n K hpr' hsl hcfg hrip u4 u5 u12 u8 u6 u14 u15 hσ hn hK hL
      (by simp only [tsPut_len]; omega) $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [ts_b4 n (by omega)]; omega)] at hrip
  have t14 : gpr32 f 14 = BitVec.ofNat 32 n := by tsg32n [h14]
  xstep Hc
  xstep Hc
  rw [t14] at hrip
  by_cases h0 : n = 0
  · rw [if_pos (by rw [h0]; decide)] at hrip
    tsufacts
    iapply tn_92c (B := B)
      (ra := ra) (dq' := dq') (Gr := Gr) σ n K hpr' hsl hcfg hrip u4 u5 u12 u8 u6 u14 u15 hσ hn hK hL
      hB $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (tsn_ofb_ne n (by omega) (by omega))] at hrip
  xstep Hc with Hl (v := leBytes 1 fun j => L.getD (16 + j) 0)
  all_goals try tsbside 16 [h4, hL]
  xstep Hc with Hb writes (tsPut B σ 1 (leBytes 1 fun j => L.getD (16 + j) 0))
  all_goals try tsbside σ [h12, hB]
  xstep Hc
  xstep Hc
  rw [tsn_sw8_of h14] at hrip
  have hB1 : (tsPut B σ 1 (leBytes 1 fun j => L.getD (16 + j) 0)).length = 64 := by simp only [tsPut_len]; omega
  generalize tsPut B σ 1 (leBytes 1 fun j => L.getD (16 + j) 0) = B1 at hB1 ⊢
  by_cases h2n : 2 ≤ n
  · rw [if_pos (by rw [ts_b2 n (by omega)]; omega)] at hrip
    have k14 : BitVec.setWidth 32 (f .GPR)[14]! = BitVec.ofNat 32 n := by tsg32n [h14]
    have k14' : gpr32 f 14 = BitVec.ofNat 32 n := k14
    xstep Hc
    have k0 : BitVec.setWidth 32 (f .GPR)[0]! = BitVec.ofNat 32 n := by tsg32n [k14]; try simp
    have k0' : gpr32 f 0 = BitVec.ofNat 32 n := k0
    xstep Hc with Hl (v := leBytes 2 fun j => L.getD (16 + n - 2 + j) 0)
    all_goals try rw [h4, k14', tsn_ad_bk _ 16 n 2 (by omega) (by omega) (by omega) _ rfl]
    all_goals try tsbside (16 + n - 2) [hL]
    obtain ⟨w2, hw2⟩ : ∃ w, w = BitVec.setWidth 16 (BitVec.setWidth 64
      (leBytes 2 fun j => L.getD (16 + n - 2 + j) 0)) := ⟨_, rfl⟩
    xstep Hc with Hb writes (tsPut B1 (σ + n - 2) 2 w2)
    all_goals try rw [h12, k14', tsn_ad_bk _ σ n 2 (by omega) (by omega) (by omega) _ rfl]
    all_goals try (subst hw2; tsbside (σ + n - 2) [hB1])
    xstep Hc
    tsufacts
    iapply tn_92c (B := tsPut B1 (σ + n - 2) 2 w2)
      (ra := ra) (dq' := dq') (Gr := Gr) σ n K hpr' hsl hcfg hrip u4 u5 u12 u8 u6 u14 u15 hσ hn hK hL
      (by simp only [tsPut_len]; omega) $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [ts_b2 n (by omega)]; omega)] at hrip
  tsufacts
  iapply tn_92c (B := B1)
    (ra := ra) (dq' := dq') (Gr := Gr) σ n K hpr' hsl hcfg hrip u4 u5 u12 u8 u6 u14 u15 hσ hn hK hL
    hB1 $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
