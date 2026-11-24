import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BignumShl

/-!
`__bn_shl`'s spec (`src/libc/bignum.c`).
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable [G : EngineGS]

theorem sh_inc {m : Nat} (h : m < 128) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 m) + 1#32) = BitVec.ofNat 64 (m + 1) := by
  have key : ∀ x : BitVec 64, x < 128#64 →
      BitVec.setWidth 64 (BitVec.setWidth 32 x + 1#32) = x + 1#64 := by
    intro x; bv_decide
  rw [key _ (by bv_omega)]
  bv_omega

set_option maxHeartbeats 8000000 in
spec_holds bn_shl_spec := by
  replace hrip : f .RIP = 0x4085d0#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht ⟨%ha, HL, ⟨%k, %hk, HN⟩⟩ Hs Hr K
  ihave #Hc := bn_shl_code $$ Ht
  have hcs := keep_refl Gr
  rw [ptsN_eq_bytes 4 (Gr[7]! + 512) k]
  xstep Hc with HN (v := k)
  wload 4
  ihave HN : cnt Gr[7]! $$ [HN]
  · iexists k; isplitr; · ipureintro; exact hk
    rw [ptsN_eq_bytes]; iexact HN
  have e0 := hgpr
  xstep Hc
  have e := hgpr
  xstep Hc
  simp (disch := decide) only [gpr32, e, e0, vector_set!_getElem!_ne, vector_set!_getElem!_self] at hrip
  have hk2 : BitVec.setWidth 32 (BitVec.setWidth 64 k) = k := by
    apply BitVec.eq_of_toNat_eq; simp
  simp only [hk2] at hrip
  by_cases hk0 : k = 0#32
  · subst hk0
    rw [if_pos (by decide)] at hrip
    xstep Hc; xret
    iapply K $$ %f %(by xret_k) [HL HN Hs] Hr
    isplitl [HL HN]
    · iapply (bn_pack' ha) $$ HL HN
    · iexact Hs
  rw [if_neg (sh_nz hk0)] at hrip
  have e1 := hgpr
  generalize hsp : Gr[4]! = sp at *
  generalize hav : Gr[7]! = a at *
  ihave ⟨Hs, ⟨%w5, H5⟩, -⟩ := slots_pick (b := sp - 8) 1 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w3, H3⟩, -⟩ := slots_pick (b := sp - 16) 0 0 rfl (by bv_omega) rfl $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 8) w5, ptsN_eq_bytes 8 (sp - 16) w3]
  xstep Hc
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  simp only [gpr32, e1] at hgpr
  have hs8 : (f .GPR)[4]! - 8 = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
  have q5 : (f .GPR)[5]! = b5 := by
    rw [hgpr, hb5]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e2 := hgpr
  generalize hG0 : f .GPR = G0 at *
  xstep Hc with H5 writes (bytesOf 8 b5)
  all_goals try (rw [hs8])
  all_goals try (rw [q5])
  all_goals try mside
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hs8]; bv_omega
  have q3 : (f .GPR)[3]! = b3 := by
    rw [hgpr, e2, hb3]; simp (disch := decide) only [vector_set!_getElem!_ne]
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H3 writes (bytesOf 8 b3)
  all_goals try (rw [hs16])
  all_goals try (rw [q3])
  all_goals try mside
  have e7 := hgpr
  xstep Hc
  have e8 := hgpr
  xstep Hc
  have e9 := hgpr
  xstep Hc
  have e10 := hgpr
  xstep Hc
  have e11 := hgpr
  xstep Hc
  have hkn : BitVec.setWidth 64 k = BitVec.ofNat 64 k.toNat := by apply BitVec.eq_of_toNat_eq; simp
  simp (disch := decide) only [gpr32, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
    vector_set!_getElem!_ne, vector_set!_getElem!_self, hkn] at hgpr hrip
  generalize hs : BitVec.setWidth 32 Gr[6]! = s at *
  have hI : ShI sp a Gr (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp, hav]
    bv_omega
  have g0 : (f .GPR)[0]! = BitVec.ofNat 64 k.toNat := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hn1 : 1 ≤ k.toNat := by
    rcases Nat.lt_or_ge 0 k.toNat with h' | h'
    · exact h'
    exfalso; apply hk0; apply BitVec.eq_of_toNat_eq; simp; omega
  have hQ := sh_qlt s
  have g10 : (f .GPR)[10]! = BitVec.ofNat 64 (s >>> 5).toNat := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, sh_q]
  have g11 : (f .GPR)[11]! = BitVec.ofNat 64 (k.toNat + (s >>> 5).toNat) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, sh_q]
    exact sh_nq hk hQ
  have g9 : (f .GPR)[9]! = BitVec.ofNat 64 (k.toNat + (s >>> 5).toNat - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, sh_q]
    rw [sh_nq hk hQ, sh_nq1 (by omega) (by omega)]
  have g6 : (f .GPR)[6]! = BitVec.setWidth 64 (s &&& 31#32) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  subst hb5 hb3
  ihave HF : shFr sp Gr $$ [H3 H5]
  · isplitl [H3]
    · iexact H3
    · iexact H5
  generalize hQd : (s >>> 5).toNat = Q at *
  clear e0 e e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  split at hrip
  · generalize hG2 : f .GPR = G2 at *
    clear hgpr
    have h8 := hI.2.1
    xstep Hc
    have e1 := hgpr
    xstep Hc
    have e2 := hgpr
    xstep Hc
    have e3 := hgpr
    xstep Hc
    have hn2 := sh_dec hn1 hk
    have hn3 := sh_sx (i := k.toNat - 1) (by omega)
    simp (disch := decide) only [gpr32, e1, e2, e3, g0, hn2, hn3, vector_set!_getElem!_ne,
      vector_set!_getElem!_self] at hgpr
    clear e1 e2 e3
    have k0 : (f .GPR)[0]! = BitVec.ofNat 64 k.toNat := by rg; exact g0
    have k2 : (f .GPR)[2]! = BitVec.ofNat 64 (k.toNat - 1) := by rg
    have k7 : (f .GPR)[7]! = BitVec.ofNat 64 (k.toNat - 1) := by rg
    have k9 : (f .GPR)[9]! = BitVec.ofNat 64 (k.toNat + Q - 1) := by rg; exact g9
    have k10 : (f .GPR)[10]! = BitVec.ofNat 64 Q := by rg; exact g10
    have k11 : (f .GPR)[11]! = BitVec.ofNat 64 (k.toNat + Q) := by rg; exact g11
    have kI : ShI sp a Gr (f .GPR) := by shi
    clear hI g0 g9 g10 g11 g6 hn2 hn3
    have hI := kI; clear kI
    generalize hG3 : f .GPR = G3 at *
    clear hgpr
    have h8 := hI.2.1
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G3[8]! + G3[7]! <<< 2#2) (4 * (k.toNat - 1)) 4
      (by omega) (by rw [h8, k7, shl2_ofNat (by omega)]) $$ HL
    rw [ptsN_eq_bytes 4 _ w]
    xstep Hc with H0 (v := w)
    wload 4
    ihave HL := HW $$ %_ [H0]
    · rw [ptsN_eq_bytes]; iexact H0
    xstep Hc; xstep Hc; xstep Hc
    split at hrip
    · iapply (sh_mid (n := k.toNat) (q := Q) hpr' ha hn1 hk hQ hcfg hrip (by shi) (by rg; exact k0)
        (by rg; exact k11) (by rg; exact k10) (by rg; exact k9)) $$ Hc HL HN HF Hr K
    have q0 : (f .GPR)[0]! = BitVec.ofNat 64 k.toNat := by rg; exact k0
    have q2 : (f .GPR)[2]! = BitVec.ofNat 64 (k.toNat - 1) := by rg; exact k2
    have q9 : (f .GPR)[9]! = BitVec.ofNat 64 (k.toNat + Q - 1) := by rg; exact k9
    have q10 : (f .GPR)[10]! = BitVec.ofNat 64 Q := by rg; exact k10
    have q11 : (f .GPR)[11]! = BitVec.ofNat 64 (k.toNat + Q) := by rg; exact k11
    have qI : ShI sp a Gr (f .GPR) := by shi
    clear hI k0 k2 k7 k9 k10 k11 h8
    have hI := qI; clear qI
    generalize hG4 : f .GPR = G4 at *
    clear hgpr
    xstep Hc; xstep Hc
    simp (disch := decide) only [gpr32, hG4, q9] at hrip
    split at hrip
    · ihave HB := bn_pack' ha $$ HL HN
      iapply (sh_fail hpr' hcfg hrip (by rw [hgpr]; exact hI)) $$ Hc HB HF Hr K
    rename_i hj
    have hnq := sh_jg (m := 126#32) (by decide) (by omega) hj
    simp at hnq
    xstep Hc; xstep Hc
    split at hrip
    · ihave HB := bn_pack' ha $$ HL HN
      iapply (sh_fail hpr' hcfg hrip (by rw [hgpr]; exact hI)) $$ Hc HB HF Hr K
    have e6 := hgpr
    xstep Hc
    have hsx := sh_sx (i := k.toNat + Q) (by omega)
    simp (disch := decide) only [gpr32, e6, q11, hsx] at hgpr
    have e7 := hgpr
    xstep Hc
    simp (disch := decide) only [gpr32, e7, vector_set!_getElem!_ne, vector_set!_getElem!_self, q11,
      sh_inc (show k.toNat + Q < 128 by omega)] at hgpr
    have h8 := hI.2.1
    have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (k.toNat + Q) := by rg
    have r8 : (f .GPR)[8]! = a := by rg; exact h8
    have r2 : (f .GPR)[2]! = BitVec.ofNat 64 (k.toNat - 1) := by rg; exact q2
    have r10 : (f .GPR)[10]! = BitVec.ofNat 64 Q := by rg; exact q10
    have r11 : (f .GPR)[11]! = BitVec.ofNat 64 (k.toNat + Q + 1) := by rg
    have rI : ShI sp a Gr (f .GPR) := by shi
    clear hI q0 q2 q9 q10 q11 h8 e7
    have hI := rI; clear rI
    generalize hG5 : f .GPR = G5 at *
    clear hgpr
    ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := G5[8]! + G5[0]! <<< 2#2) (4 * (k.toNat + Q)) 4
      (by omega) (by rw [r8, r0, shl2_ofNat (by omega)]) $$ HL
    rw [ptsN_eq_bytes 4 _ w]
    xstep Hc with H0 writes (bytesOf 4 (gpr32 f 7))
    wstore 4
    ihave HL := HW $$ %_ [H0]
    · rw [ptsN_eq_bytes]; iexact H0
    have e9 := hgpr
    xstep Hc
    iapply (sh_setup (n := k.toNat) (q := Q) (c := k.toNat + Q + 1) hpr' ha hn1 (by omega) (by omega) hcfg hrip
      (by rw [hgpr]; (try rw [e9]); exact hI) (by rw [hgpr]; (try rw [e9]); exact r11)
      (by rw [hgpr]; (try rw [e9]); exact r10) (by rw [hgpr]; (try rw [e9]); exact r2)) $$ Hc HL HN HF Hr K
  · iapply (sh_mid (n := k.toNat) (q := Q) hpr' ha hn1 hk hQ hcfg hrip hI g0 g11 g10 g9) $$ Hc HL HN HF Hr K


end SafeJIT.X86.Sep
