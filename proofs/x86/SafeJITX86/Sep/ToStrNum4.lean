import SafeJITX86.Sep.ToStrNum3

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! `to_string`'s number path: the inline copies of the integer digits. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem tsn_and_f8 (x : Nat) (h : x < 16) :
    BitVec.ofNat 32 x &&& 4294967288#32 = BitVec.ofNat 32 (8 * (x / 8)) := by
  have H : ∀ y : Fin 16, BitVec.ofNat 32 y.val &&& 4294967288#32 = BitVec.ofNat 32 (8 * (y.val / 8)) := by
    decide +kernel
  exact H ⟨x, h⟩

theorem tsn_ad_p0 (sp : BitVec 64) (σ : Nat) (hσ : σ ≤ 1) :
    BitVec.setWidth 32 (sp - 120 + BitVec.ofNat 64 σ - (sp - 112)) = BitVec.ofNat 32 σ - 8#32 := by
  have : sp - 120 + BitVec.ofNat 64 σ - (sp - 112) = BitVec.ofNat 64 σ - 8 := by bv_omega
  rw [this]; rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl <;> decide

theorem tsn_ad_p10 (sp : BitVec 64) (σ : Nat) (hσ : σ ≤ 1) :
    sp - 216 + 16 - (sp - 120 + BitVec.ofNat 64 σ - (sp - 112)) = sp - 216 + BitVec.ofNat 64 (24 - σ) := by
  rcases (show σ = 0 ∨ σ = 1 by omega) with rfl | rfl <;> bv_omega

theorem tsn_ad_q0 (σ n : Nat) (hσ : σ ≤ 1) (hn : 8 ≤ n) (hn' : n < 64) :
    BitVec.ofNat 32 σ - 8#32 + BitVec.ofNat 32 n = BitVec.ofNat 32 (n + σ - 8) := by
  have H : ∀ s : Fin 2, ∀ m : Fin 64, 8 ≤ m.val → BitVec.ofNat 32 s.val - 8#32 + BitVec.ofNat 32 m.val = BitVec.ofNat 32 (m.val + s.val - 8) := by
    decide +kernel
  exact H ⟨σ, by omega⟩ ⟨n, hn'⟩ hn

theorem tsn_add_sw0 (x : BitVec 64) : x + BitVec.setWidth 64 (0#32) = x := by bv_omega

theorem tsn_ad_e2 (sp : BitVec 64) : sp - 112 = sp - 120 + BitVec.ofNat 64 8 := by bv_omega

set_option hygiene false in
/-- `tsbw` for addresses already of the form `base + ofNat o` (no arithmetic search). -/
macro "tsbws " o:term:max " [" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  exact ts_can_at huser (off := $o) (by omega) (by first | with_reducible rfl | (simp only [$rs,*]; done))
  exact hdat.ts_rd_at hfit rfl (off := $o) (by omega) (by first | with_reducible rfl | (simp only [$rs,*]; done))
  exact hdat.ts_wr_at hfit rfl (off := $o) (by omega) (by first | with_reducible rfl | (simp only [$rs,*]; done))
  exact ts_writes_at' (off := $o) (by omega) (by omega) (by first | with_reducible rfl | (simp only [$rs,*]; done)) _
  exact hdat.tsPut' (by omega) (off := $o) (by omega) (by first | with_reducible rfl | (simp only [$rs,*]; done)) _
  simp only [tsPut_len]; omega))

set_option hygiene false in
/-- A load whose address is already of the form `base + ofNat o`. -/
macro "tsbls " o:term:max " [" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| first
  | exact ts_can_at huser (off := $o) (by omega) (by first | with_reducible rfl | (simp only [$rs,*]; done))
  | exact hdat.ts_ld_at hfit (off := $o) (by omega) (by first | with_reducible rfl | (simp only [$rs,*]; done))
  | exact hdat.ts_rd_at hfit rfl (off := $o) (by omega) (by first | with_reducible rfl | (simp only [$rs,*]; done)))

set_option hygiene false in
/-- `tsg32` without the arithmetic closer. -/
macro "tsg32n" " [" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  try simp only [gpr32]
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32,
    BitVec.setWidth_setWidth_of_le, $rs,*]))

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]
  [SafeJIT.Holds memcpy_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x406ad0`: the inline copy of `8 ≤ n` integer digits. -/
theorem tn_ad0 {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {L B : List Byte} (σ n K : Nat)
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hcfg : Cfg f)
    (hrip : f .RIP = 0x406ad0#64) (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (h12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ) (h8 : (f .GPR)[8]! = BitVec.ofNat 64 n)
    (h6 : (f .GPR)[6]! = sp - 216 + 16) (h14 : gpr32 f 14 = BitVec.ofNat 32 n)
    (h15 : gpr32 f 15 = BitVec.ofNat 32 K)
    (hσ : σ ≤ 1) (hn8 : 8 ≤ n) (hn : n < K) (hn21 : n ≤ 21) (hK : K ≤ 30) (hL : L.length = 96)
    (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmS E Φ sp ra dq' pm' Gr nj L B -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave ⟨%hpm, #Ht, #Hro⟩ := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from
    by unfold rtCtx; exact .rfl) $$ HC
  ihave #Hc := ts_code $$ Ht
  simp only [gpr32, hG] at h14 h15
  xstep Hc with Hl (v := leBytes 8 fun j => L.getD (16 + j) 0)
  all_goals try tsbside 16 [h4, hL]
  iterate 3 xstep Hc
  have a7 : G0[12]! + 8#64 &&& 0xfffffffffffffff8#64 = sp - 112 := by rw [h12]; exact tsn_al8 sp σ hal hσ
  xstep Hc with Hb writes (tsPut B σ 8 (leBytes 8 fun j => L.getD (16 + j) 0))
  tsbw σ [h12]
  have i14 : BitVec.setWidth 32 (f .GPR)[14]! = BitVec.ofNat 32 n := by tsg32 [h14]
  have i14' : gpr32 f 14 = BitVec.ofNat 32 n := i14
  xstep Hc
  have a0 : (f .GPR)[0]! = BitVec.ofNat 64 n := by tsg32 [i14]
  xstep Hc with Hl (v := leBytes 8 fun j => L.getD (n + 8 + j) 0)
  all_goals try tsbl (n + 8) [h6, a0]
  have ad1 : ∀ x : BitVec 32, x = BitVec.ofNat 32 n →
      G0[12]! + BitVec.setWidth 64 x + 0xfffffffffffffff8#64 = sp - 120 + BitVec.ofNat 64 (σ + n - 8) := by
    intro x hx; rw [hx, h12]; bv_omega
  have hB1 : (tsPut B σ 8 (leBytes 8 fun j => L.getD (16 + j) 0)).length = 64 := by
    simp only [tsPut_len]; omega
  generalize tsPut B σ 8 (leBytes 8 fun j => L.getD (16 + j) 0) = B1 at hB1 ⊢
  xstep Hc with Hb writes (tsPut B1 (σ + n - 8) 8 (leBytes 8 fun j => L.getD (n + 8 + j) 0))
  all_goals try (rw [ad1 _ i14'])
  tsbw (σ + n - 8) [hB1]
  iterate 3 xstep Hc
  have p0 : BitVec.setWidth 32 (f .GPR)[0]! = BitVec.ofNat 32 σ - 8#32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [a7, h12]; exact tsn_ad_p0 sp σ hσ
  have p14 : BitVec.setWidth 32 (f .GPR)[14]! = BitVec.ofNat 32 n := by tsg32n [h14]
  have p10 : (f .GPR)[10]! = sp - 216 + BitVec.ofNat 64 (24 - σ) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [a7, h12, h6]; exact tsn_ad_p10 sp σ hσ
  have p7 : (f .GPR)[7]! = sp - 112 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; exact a7
  xstep Hc
  have q0 : BitVec.setWidth 32 (f .GPR)[0]! = BitVec.ofNat 32 (n + σ - 8) := by
    tsg32n [p0, p14]; exact tsn_ad_q0 σ n hσ hn8 (by omega)
  xstep Hc
  have r0 : gpr32 f 0 = BitVec.ofNat 32 (8 * ((n + σ - 8) / 8)) := by
    tsg32n [q0]; exact tsn_and_f8 _ (by omega)
  xstep Hc
  xstep Hc
  rw [r0] at hrip
  have u4 : (f .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have u5 : (f .GPR)[5]! = sp - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  have u12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have u8 : (f .GPR)[8]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h8
  have u6 : (f .GPR)[6]! = sp - 216 + 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  have u14 : gpr32 f 14 = BitVec.ofNat 32 n := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  have u15 : gpr32 f 15 = BitVec.ofNat 32 K := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  by_cases hM : n + σ < 16
  · rw [if_pos (by rw [ts_ult (by omega) (by omega)]; omega)] at hrip
    iapply tn_92c (B := tsPut B1 (σ + n - 8) 8 (leBytes 8 fun j => L.getD (n + 8 + j) 0))
      (ra := ra) (dq' := dq') (Gr := Gr) σ n K hpr' hsl hcfg hrip u4 u5 u12 u8 u6 u14 u15 hσ hn hK hL
      (by simp only [tsPut_len]; omega) $$ HC HΦ
    unfold nmS; iframe
  rw [if_neg (by rw [ts_ult (by omega) (by omega)]; omega)] at hrip
  have hM8 : 8 * ((n + σ - 8) / 8) = 8 := by omega
  have v0 : BitVec.setWidth 32 (f .GPR)[0]! = 8#32 := by
    tsg32n [q0]; rw [tsn_and_f8 _ (by omega), hM8]; rfl
  xstep Hc
  have w0 : BitVec.setWidth 32 (f .GPR)[0]! = 8#32 := by tsg32n [v0]; decide
  xstep Hc
  have x2 : BitVec.setWidth 32 (f .GPR)[2]! = 0#32 := by tsg32n []; decide
  have x2g : gpr32 f 2 = 0#32 := x2
  xstep Hc
  have x2b : BitVec.setWidth 32 (f .GPR)[2]! = 0#32 := by tsg32n [x2]; try decide
  xstep Hc
  have e1 : G0[6]! - (G0[12]! - (G0[12]! + 8#64 &&& 0xfffffffffffffff8#64)) + BitVec.setWidth 64 0#32 =
      sp - 216 + BitVec.ofNat 64 (24 - σ) := by
    rw [a7, h12, h6, tsn_add_sw0, tsn_ad_p10 sp σ hσ]
  have e2 : (G0[12]! + 8#64 &&& 0xfffffffffffffff8#64) + BitVec.setWidth 64 0#32 =
      sp - 120 + BitVec.ofNat 64 8 := by
    rw [a7, tsn_add_sw0]; exact tsn_ad_e2 sp
  xstep Hc with Hl (v := leBytes 8 fun j => L.getD (24 - σ + j) 0)
  all_goals try rw [x2g]
  all_goals try rw [e1]
  all_goals try tsbls (24 - σ) [hL]
  have y2' : BitVec.setWidth 32 (f .GPR)[2]! = 8#32 := by tsg32n [x2b]; decide
  have y0' : BitVec.setWidth 32 (f .GPR)[0]! = 8#32 := by tsg32n [v0]; decide
  have hB2 : (tsPut B1 (σ + n - 8) 8 (leBytes 8 fun j => L.getD (n + 8 + j) 0)).length = 64 := by
    simp only [tsPut_len]; omega
  generalize tsPut B1 (σ + n - 8) 8 (leBytes 8 fun j => L.getD (n + 8 + j) 0) = B2 at hB2 ⊢
  xstep Hc with Hb writes (tsPut B2 8 8 (leBytes 8 fun j => L.getD (24 - σ + j) 0))
  all_goals try rw [x2g]
  all_goals try rw [e2]
  tsbws 8 [hB2]
  have z2 : gpr32 f 2 = BitVec.ofNat 32 8 := by tsg32n [x2b]; decide
  have z0 : gpr32 f 0 = BitVec.ofNat 32 8 := by tsg32n [v0]; decide
  xstep Hc
  xstep Hc
  rw [z2, z0, if_neg (by decide)] at hrip
  xstep Hc
  have u4 : (f .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have u5 : (f .GPR)[5]! = sp - 120 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  have u12 : (f .GPR)[12]! = sp - 120 + BitVec.ofNat 64 σ := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h12
  have u8 : (f .GPR)[8]! = BitVec.ofNat 64 n := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h8
  have u6 : (f .GPR)[6]! = sp - 216 + 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  have u14 : gpr32 f 14 = BitVec.ofNat 32 n := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h14
  have u15 : gpr32 f 15 = BitVec.ofNat 32 K := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  iapply tn_92c (B := tsPut B2 8 8 (leBytes 8 fun j => L.getD (24 - σ + j) 0))
    (ra := ra) (dq' := dq') (Gr := Gr) σ n K hpr' hsl hcfg hrip u4 u5 u12 u8 u6 u14 u15 hσ hn hK hL
    (by simp only [tsPut_len]; omega) $$ HC HΦ
  unfold nmS; iframe

end heap
end SafeJIT.X86.Sep
