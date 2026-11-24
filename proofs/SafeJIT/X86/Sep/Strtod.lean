/-
`strtod` (x86): `strtod_spec`.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.StrtodHead

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [SafeJIT.Holds SafeJIT.X86.Sep.make_double_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_set_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_muladd_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_mulpow_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_shl_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_shr1_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_bitlen_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.bn_cmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.bn_sub_spec.Stmt]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
spec_holds strtod_spec := by
  replace hrip : f .RIP = 0x40b040#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp
  iintro #Ht #HR Hs HS HE He Hd HN HM Hr K
  ihave #Hc := strtod_code $$ Ht
  ihave ⟨Hs, ⟨%w8, H8⟩, -⟩ := slots_pick (b := sp - 8) 9 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w16, H16⟩, -⟩ := slots_pick (b := sp - 16) 8 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w24, H24⟩, -⟩ := slots_pick (b := sp - 24) 7 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w32, H32⟩, -⟩ := slots_pick (b := sp - 32) 6 0 rfl (by bv_omega) rfl $$ Hs
  ihave ⟨Hs, ⟨%w40, H40⟩, -⟩ := slots_pick (b := sp - 40) 5 0 rfl (by bv_omega) rfl $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 8) w8, ptsN_eq_bytes 8 (sp - 16) w16, ptsN_eq_bytes 8 (sp - 24) w24,
    ptsN_eq_bytes 8 (sp - 32) w32, ptsN_eq_bytes 8 (sp - 40) w40]
  obtain ⟨b14, hb14⟩ : ∃ v : BitVec 64, v = Gr[14]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H8 writes (bytesOf 8 b14)
  all_goals try (rw [hs8])
  all_goals try (subst hb14; mside)
  have e0 := hgpr
  generalize hG0 : f .GPR = G0 at *
  xstep Hc
  obtain ⟨b13, hb13⟩ : ∃ v : BitVec 64, v = Gr[13]! := ⟨_, rfl⟩
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr, e0]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    rw [BitVec.sub_sub]; rfl
  have q13 : (f .GPR)[13]! = b13 := by
    rw [hgpr, e0, hb13]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H16 writes (bytesOf 8 b13)
  all_goals try (rw [hs16])
  all_goals try (rw [q13])
  all_goals try mside
  obtain ⟨b12, hb12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  have hs24 : (f .GPR)[4]! - 8 = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]; rw [BitVec.sub_sub]; rfl
  have q12 : (f .GPR)[12]! = b12 := by
    rw [hgpr, e1, e0, hb12]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with H24 writes (bytesOf 8 b12)
  all_goals try (rw [hs24])
  all_goals try (rw [q12])
  all_goals try mside
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  have hs32 : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), hs24, BitVec.sub_sub]; rfl
  have q5 : (f .GPR)[5]! = b5 := by
    rw [hgpr, e2, e1, e0, hb5]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with H32 writes (bytesOf 8 b5)
  all_goals try (rw [hs32])
  all_goals try (rw [q5])
  all_goals try mside
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs40 : (f .GPR)[4]! - 8 = sp - 40 := by
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), hs32, BitVec.sub_sub]; rfl
  have q3 : (f .GPR)[3]! = b3 := by
    rw [hgpr, e3, e2, e1, e0, hb3]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with H40 writes (bytesOf 8 b3)
  all_goals try (rw [hs40])
  all_goals try (rw [q3])
  all_goals try mside
  subst hb14 hb13 hb12 hb5 hb3
  ihave HF : sdFr sp Gr $$ [H8 H16 H24 H32 H40]
  · unfold sdFr; simp only [← bytesOf_qword]
    iframe H40; iframe H32; iframe H24; iframe H16; iexact H8
  ihave K' : sdK E Φ sp ra dq' pm' Gr Gr[7]! Gr[6]! dq ps str $$ [K]
  · iintro %f' %hret Hq Hr
    icases Hq with ⟨Hs, ⟨HS, HE, Hd⟩, He, HN, HM⟩
    iapply K $$ %f' %hret [Hs HS HE Hd He HN HM] Hr
    dsimp only; iframe Hs; iframe HS; iframe HE; iframe He; iframe Hd; iframe HN; iexact HM
  have h7 : (f .GPR)[7]! = Gr[7]! := by
    simp (disch := decide) only [hgpr, e4, e3, e2, e1, e0, vector_set!_getElem!_ne]
  have h8 : (f .GPR)[8]! = Gr[6]! := by
    simp (disch := decide) only [hgpr, e4, e3, e2, e1, e0, vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
  have h15 : (f .GPR)[15]! = Gr[15]! := by
    simp (disch := decide) only [hgpr, e4, e3, e2, e1, e0, vector_set!_getElem!_ne]
  have h4 : (f .GPR)[4]! = sp - 40 := by
    rw [hgpr, vector_set!_getElem!_self _ _ _ (by decide), hs40]
  clear e0 e1 e2 e3 e4 hs8 hs16 hs24 hs32 hs40 q13 q12 q5 q3
  generalize hG5 : f .GPR = G5 at *
  xstep Hc with HS (v := (str ++ [0]).getD 0 0)
  all_goals try rw [h7]
  · simpa using (huser 0 (by simp)).canonical
  · simpa using hdat.load1 (i := 0) (by simp)
  · simpa using hdat.readable hfit hr (n := 1) (off := 0) (by simp)
  have k0 : gpr32 f 0 = ((str ++ [0]).getD 0 0).setWidth 32 := by
    simp only [gpr32]; sd_r; simp
  xstep Hc
  rw [k0] at hgpr
  have k0' : gpr32 f 0 = ((str ++ [0]).getD 0 0).setWidth 32 := by
    simp only [gpr32]; sd_r; simp
  xstep Hc
  rw [k0'] at hgpr
  have k0'' : gpr32 f 0 = ((str ++ [0]).getD 0 0).setWidth 32 - 9#32 := by
    simp only [gpr32]; sd_r; simp
  xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · iapply (sd_a12 hpr' hr hpm hl (i := 0) (Nat.zero_le _) (fun h => sd_a00 hpr' hr hpm hl 0 h)
      hcfg hrip (by sd_r; rw [h7]; simp) (by sd_q h7)
      (by sd_q h8) (by sd_r; bv_omega) (by sd_q h4) (by sd_q h15)) $$
      [] Hc Ht HF Hs Hr HS HE Hd He HN HM K'
    iexact HR
  rename_i h
  rw [k0''] at h
  have hc : (str ++ [0]).getD 0 0 ≠ 0 := by
    intro hz; rw [hz] at h; revert h; decide
  xstep Hc
  iapply (sd_a00 hpr' hr hpm hl 0 (sd_nz (Nat.zero_le _) hc) f hcfg hrip
    (by sd_r; rw [h7]; simp) (by sd_q h7)
    (by sd_q h8) (by sd_q h4) (by sd_q h15)) $$ [] Hc Ht HF Hs Hr HS HE Hd He HN HM K'
  iexact HR

end SafeJIT.X86.Sep
