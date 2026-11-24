import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Array

set_option linter.unusedSectionVars false

/-! Strings in separation logic: `str_new` and `str_value`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option hygiene false in
/-- The side conditions of a whole-word access to owned bytes `bytesOf n w`. -/
macro "nside" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp)).canonical)
  | (simpa using hdat.readable hfit rfl (off := 0) (by simp))
  | (simpa using hdat.writable hfit rfl (off := 0) (by simp))
  | exact writes_store _
  | exact hdat.store (by simp) (by decide) _)

def strNewCode : List Byte :=
  [0x41, 0x54, 0x55, 0x53, 0x48, 0x81, 0xfe, 0xe7, 0xff, 0xff, 0x3f, 0x77, 0x44, 0x49, 0x89, 0xfc,
   0x48, 0x8d, 0x7e, 0x09, 0x48, 0x89, 0xf5, 0xe8, 0x64, 0x3d, 0x00, 0x00, 0x48, 0x89, 0xc3, 0x48,
   0x85, 0xc0, 0x74, 0x39, 0x89, 0x68, 0x04, 0x48, 0x89, 0xea, 0x4c, 0x89, 0xe6, 0x48, 0x8d, 0x78,
   0x08, 0xc7, 0x00, 0x00, 0x00, 0x00, 0x00, 0xc6, 0x44, 0x28, 0x08, 0x00, 0xe8, 0xaf, 0x4b, 0x00,
   0x00, 0x48, 0x89, 0xdf, 0xe8, 0xf7, 0xed, 0xff, 0xff, 0x48, 0x89, 0xd8, 0x5b, 0x5d, 0x41, 0x5c,
   0xc3, 0xbf, 0x38, 0x8a, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0xc3, 0xfe, 0xff, 0xff, 0xbf, 0xec, 0x83,
   0x41, 0x00, 0xba, 0x0e, 0x00, 0x00, 0x00, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x0d, 0x3d,
   0xc0, 0x01, 0x00, 0xe8, 0x38, 0x47, 0x00, 0x00, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8, 0xde, 0x56,
   0x00, 0x00]

theorem str_new_code : textCode ⊢ codeAt 0x4060d0#64 strNewCode := textCode_code (by decide +kernel)

def strValCode : List Byte :=
  [0x41, 0x54, 0x55, 0x53, 0x48, 0x81, 0xfe, 0xe7, 0xff, 0xff, 0x3f, 0x77, 0x4e, 0x49, 0x89, 0xfc,
   0x48, 0x8d, 0x7e, 0x09, 0x48, 0x89, 0xf5, 0xe8, 0x74, 0x3b, 0x00, 0x00, 0x48, 0x89, 0xc3, 0x48,
   0x85, 0xc0, 0x74, 0x43, 0x89, 0x68, 0x04, 0x48, 0x89, 0xea, 0x4c, 0x89, 0xe6, 0x48, 0x8d, 0x78,
   0x08, 0xc7, 0x00, 0x00, 0x00, 0x00, 0x00, 0xc6, 0x44, 0x28, 0x08, 0x00, 0xe8, 0xbf, 0x49, 0x00,
   0x00, 0x48, 0x89, 0xdf, 0xe8, 0x07, 0xec, 0xff, 0xff, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0xfc, 0xff, 0x48, 0x09, 0xd8, 0x5b, 0x5d, 0x41, 0x5c, 0xc3, 0xbf, 0x38, 0x8a, 0x41, 0x00,
   0x31, 0xc0, 0xe8, 0xc9, 0xfc, 0xff, 0xff, 0xbf, 0xec, 0x83, 0x41, 0x00, 0xba, 0x0e, 0x00, 0x00,
   0x00, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x0d, 0x43, 0xbe, 0x01, 0x00, 0xe8, 0x3e, 0x45,
   0x00, 0x00, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8, 0xe4, 0x54, 0x00, 0x00]

theorem str_val_code : textCode ⊢ codeAt 0x4062c0#64 strValCode := textCode_code (by decide +kernel)

theorem roImg_fmt {pm : Perm} : roImg pm ⊢ fmtRo pm := by
  iintro #H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl
  · iexists [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70],
      [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]
    isplitr; · ipureintro; decide
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  isplitl
  · isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
    iapply roImg_bytes (by decide +kernel) $$ H
  isplitl; · iapply roImg_bytes (by decide +kernel) $$ H
  iapply roImg_bytes (by decide +kernel) $$ H

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

set_option maxHeartbeats 4000000 in
theorem oom_tail_str {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40613c#64)
    (h7 : (f .GPR)[7]! = 0x4183ec#64) (h2 : (f .GPR)[2]! = 14#64) (h6 : (f .GPR)[6]! = 1#64)
    (h4 : (f .GPR)[4]! = sp - 8) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (sp - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Ht #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  icases HR with ⟨#Hm, -⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 &stderr#64, ptsN_eq_bytes 8 (sp - 16) w0]
  ihave #Hc := str_new_code $$ Ht
  oomtail 0x406148#64 0x406152#64

set_option maxHeartbeats 4000000 in
theorem oom_tail_val {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x406336#64)
    (h7 : (f .GPR)[7]! = 0x4183ec#64) (h2 : (f .GPR)[2]! = 14#64) (h6 : (f .GPR)[6]! = 1#64)
    (h4 : (f .GPR)[4]! = sp - 8) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (sp - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Ht #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  icases HR with ⟨#Hm, -⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 &stderr#64, ptsN_eq_bytes 8 (sp - 16) w0]
  ihave #Hc := str_val_code $$ Ht
  oomtail 0x406342#64 0x40634c#64

theorem sn_sub (x : BitVec 64) : x - 8 - 8 = x - 16 ∧ x - 16 - 8 = x - 24 ∧ x - 24 - 8 = x - 32 ∧
    x - 32 - 32 = x - 64 ∧ x - 8 - 8 - 8 - 8 = x - 32 ∧ x - 32 - 1568 = x - 1600 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem sn_al {x : BitVec 64} (hal : x.toNat % 16 = 8) (hsl : 1608 ≤ x.toNat) :
    (x - 32).toNat % 16 = 8 ∧ 1576 ≤ (x - 32).toNat := by
  constructor <;> bv_omega

theorem sn_off (x : BitVec 64) : x - 144 = x - 1600 + BitVec.ofNat 64 (8 * 182) ∧
    x - 32 - 32 = x - 144 + BitVec.ofNat 64 (8 * 10) ∧ x - 32 = x - 144 + BitVec.ofNat 64 (8 * 14) ∧
    x - 24 = x - 144 + BitVec.ofNat 64 (8 * 15) ∧ x - 32 + 8 = x - 16 - 8 ∧
    x - 64 = x - 1600 + BitVec.ofNat 64 (8 * 192) ∧ x - 16 - 128 = x - 144 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem sn_len (x : BitVec 64) (h : x.toNat ≤ 1073741799) : (x + 9#64).toNat = x.toNat + 9 := by
  bv_omega

theorem sn_ja (x : BitVec 64) : (BitVec.ofBool (x.usubOverflow 1073741799#64) = 0#1 ∧
    BitVec.ofBool (x - 1073741799#64 == 0) = 0#1) ↔ 1073741799 < x.toNat := by
  rw [show (1073741799 < x.toNat) ↔ (1073741799#64 < x) by simp [BitVec.lt_def]]
  bv_decide

theorem sn_p (x : BitVec 64) : x - 32 + 8 - 8 = x - 32 ∧ x - 32 + 8 = x - 24 ∧
    x - 24 + 8 = x - 16 ∧ x - 16 + 8 = x - 8 ∧ x - 8 + 8 = x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem sn_b1 : bytesOf 1 (0 : BitVec (8 * 1)) = [0] := by decide

theorem sn_slots {sp w0 w1 w2 w3 : BitVec 64} :
    ⊢ slots (sp - 1600) 192 -∗ slots (sp - 32 - 32) 4 -∗ bytesAt (sp - 32) rwPerm (qword w0) -∗
      bytesAt (sp - 24) rwPerm (qword w1) -∗ bytesAt (sp - 16) rwPerm (qword w2) -∗
      bytesAt (sp - 8) rwPerm (qword w3) -∗ slots (sp - 1600) 200 := by
  iintro Hs Hs4 H0 H1 H2 H3
  ihave H0 := rna_slot $$ H0
  ihave H1 := rna_slot $$ H1
  ihave H2 := rna_slot $$ H2
  ihave H3 := rna_slot $$ H3
  ihave Hs := slots_cat 192 4 (by bv_omega) $$ Hs Hs4
  ihave Hs := slots_cat 196 1 (by bv_omega) $$ Hs H0
  ihave Hs := slots_cat 197 1 (by bv_omega) $$ Hs H1
  ihave Hs := slots_cat 198 1 (by bv_omega) $$ Hs H2
  iapply slots_cat 199 1 (by bv_omega) $$ Hs H3

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds memcpy_spec.Stmt]
  [SafeJIT.Holds gc_add_spec.Stmt] [SafeJIT.Holds js_error_lit.Stmt]

set_option maxHeartbeats 8000000 in
spec_holds str_new_specL := by
  replace hrip : f .RIP = 0x4060d0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ Hs HW Hb Hra K
  unfold rtCtx rtWorldL
  icases HC with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := str_new_code $$ Ht
  ihave #HR := roImg_rt $$ Hro
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hs, Hf⟩ := (slots_split (a := sp - 1600) (b := sp - 32) 196 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hf
  rw [ptsN_eq_bytes 8 (sp - 32) w3, ptsN_eq_bytes 8 (sp - 32 + 8) w2,
    ptsN_eq_bytes 8 (sp - 32 + 8 + 8) w1, ptsN_eq_bytes 8 (sp - 32 + 8 + 8 + 8) w0,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  obtain ⟨r12, hr12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H0 writes (bytesOf 8 r12)
  all_goals try (rw [hs8])
  all_goals try (subst hr12; mside)
  rw [bytesOf_qword r12]
  have hs16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; bv_omega
  xstep Hc with H1 writes (bytesOf 8 r5)
  all_goals try (rw [hs16])
  all_goals try (subst hr5; mside)
  all_goals try (subst hr5; simp (disch := decide) only [vector_set!_getElem!_ne]; mside)
  rw [bytesOf_qword r5]
  have hs24 : Gr[4]! - 8 - 8 - 8 = sp - 24 := by rw [hsp]; bv_omega
  xstep Hc with H2 writes (bytesOf 8 r3)
  all_goals try (rw [hs24])
  all_goals try (subst hr3; mside)
  all_goals try (subst hr3; simp (disch := decide) only [vector_set!_getElem!_ne]; mside)
  rw [bytesOf_qword r3]
  xstep Hc
  xstep Hc
  by_cases hbig : 1073741799 < Gr[6]!.toNat
  · rw [if_pos ((sn_ja _).2 hbig)] at hrip
    xstep Hc
    xstep Hc
    have h4c : (f .GPR)[4]! - 8 = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; exact (sn_sub sp).2.2.2.2.1
    have h7c : (f .GPR)[7]! = 0x418a38#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    clear hgpr
    generalize hG1 : f .GPR = G1 at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40612d#64 := ⟨_, rfl⟩
    xstep Hc with H3 writes (bytesOf 8 ra1)
    all_goals try (rw [h4c])
    all_goals try (subst hra1; mside)
    have h4' : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4c]
    have h7' : (f .GPR)[7]! = 0x418a38#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7c]
    ihave #HM := roImg_bytes (a := 0x418a38#64) (bs := strLenMsg ++ [0]) (by decide +kernel) $$ Hro
    ihave #HF := roImg_fmt $$ Hro
    have J := js_error_lit (E := E) (Φ := Φ) (os := os) (pm := pm) (pf := pm) (dqf := .discard)
      (fs := strLenMsg) hcfg hrip (by rw [h4']; exact (sn_al hal hsl).1) (by rw [h4']; exact (sn_al hal hsl).2) hpm hpm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [h4', h7', (sn_sub sp).2.2.2.2.2] at J
    iapply J $$ Ht HF HR Hs Hos HS HM Hbn Hd HΦ
  rw [if_neg (fun h => hbig ((sn_ja _).1 h))] at hrip
  have hL : bs.length ≤ 1073741799 := by omega
  xstep Hc
  xstep Hc
  xstep Hc
  have h4c : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    exact (sn_sub sp).2.2.2.2.1
  have h7c : (f .GPR)[7]!.toNat = bs.length + 9 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [sn_len _ (by omega), hlen]
  have h12c : (f .GPR)[12]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h5c : (f .GPR)[5]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hkc : ∀ i ∈ [3, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4060ec#64 := ⟨_, rfl⟩
  xstep Hc with H3 writes (bytesOf 8 ra1)
  all_goals try (rw [h4c])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4' : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4c]
  have h7' : (f .GPR)[7]!.toNat = bs.length + 9 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7c]
  have hk' : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = (Gr.set! 5 Gr[6]! |>.set! 12 Gr[7]!)[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5c, h12c] <;>
      exact hkc _ (by decide)
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := sp - 1600) (b := sp - 64) 192 4 (sn_off sp).2.2.2.2.2.1).1 $$ Hs
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4', h7', (sn_sub sp).2.2.2.1] at M
  iapply M $$ Ht HA Hos He Hs4 H3
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ Hv HA Hs4 Hos He H3
  rw [hra1] at hrip2
  have gk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[i]! = (Gr.set! 5 Gr[6]! |>.set! 12 Gr[7]!)[i]! :=
    fun i hi => (hk2 i hi).trans (hk' i hi)
  clear hk2 hk' hkc hgpr hrip M h4c h7c h4' h7' h12c h5c
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h02]; decide)] at hrip
    xstep Hc; xstep Hc; xstep Hc
    ihave H3 := slot_of_qword' $$ H3
    ihave H2 := slot_of_qword' $$ H2
    ihave ⟨-, Hs⟩ := (slots_split (a := sp - 1600) (b := sp - 144) 182 10 (sn_off sp).1).1 $$ Hs
    ihave Hs := slots_cat 10 4 (sn_off sp).2.1 $$ Hs Hs4
    ihave Hs := slots_cat 14 1 (sn_off sp).2.2.1 $$ Hs H3
    ihave Hs := slots_cat 15 1 (sn_off sp).2.2.2.1 $$ Hs H2
    iapply (oom_tail_str (sp := sp - 16) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42]; exact (sn_off sp).2.2.2.2.1) hpm) $$
      Ht HR [Hs] Hos HS HΦ
    rw [(sn_off sp).2.2.2.2.2.2]; iexact Hs
  rw [if_neg (by rw [h02, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases Hv with (%h0 | Hn)
  · exact absurd h0 hv
  ihave Hn := mblock_eq.1 $$ Hn
  icases Hn with ⟨%hmb, HbS, HbP, Hm⟩
  ihave ⟨Hty, Hl, Hm, Hn⟩ := str_blk $$ Hm
  have b0 : (f2 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h02]
  have b3 : (f2 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h02]
  have b4 : (f2 .GPR)[4]! = sp - 32 + 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]
  have b5 : (f2 .GPR)[5]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [gk 5 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have b12 : (f2 .GPR)[12]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [gk 12 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_self]
  have bk : ∀ i ∈ [13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> rw [gk _ (by decide)] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr gk h02 h42
  generalize hG3 : f2 .GPR = G3 at *
  rw [ptsN_eq_bytes 4 (v + 4#64), ptsN_eq_bytes 4 v]
  have he5 : gpr32 f2 5 = BitVec.ofNat 32 bs.length := by
    have e : (f2 .GPR)[5]! = Gr[6]! := by rw [hG3, b5]
    simp only [gpr32]; rw [hlen]; apply BitVec.eq_of_toNat_eq; simp at e ⊢; rw [e]
  xstep Hc with Hl writes (bytesOf 4 (BitVec.ofNat 32 bs.length))
  all_goals try (rw [b0])
  all_goals try nside
  all_goals try (rw [he5]; nside)
  xstep Hc
  xstep Hc
  xstep Hc
  have c0 : (f2 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b0]
  have c2 : (f2 .GPR)[2]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, b5]
  have c6 : (f2 .GPR)[6]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, b12]
  have c7 : (f2 .GPR)[7]! = v + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, b0]
  have c3 : (f2 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b3]
  have c4 : (f2 .GPR)[4]! = sp - 32 + 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b4]
  have c5 : (f2 .GPR)[5]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b5]
  have ck : ∀ i ∈ [13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact bk _ (by decide)
  clear hgpr b0 b3 b4 b5 b12 bk he5
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc with Hty writes (bytesOf 4 0)
  all_goals try (rw [c0])
  all_goals try nside
  have ea : v + 8#64 + BitVec.ofNat 64 bs.length = v + Gr[6]! + 8#64 := by
    rw [hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]; ac_rfl
  rw [ptsN_eq_bytes 1 (v + 8#64 + BitVec.ofNat 64 bs.length), ea]
  xstep Hc with Hn writes (bytesOf 1 0)
  all_goals try (rw [c0, c5])
  all_goals try nside
  have hs32 : G4[4]! - 8 = sp - 32 := by rw [c4]; exact (sn_p sp).1
  obtain ⟨ra2, hra2⟩ : ∃ w : BitVec 64, w = 0x406111#64 := ⟨_, rfl⟩
  xstep Hc with H3 writes (bytesOf 8 ra2)
  all_goals try (rw [hs32])
  all_goals try (subst hra2; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra2]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra2]
  have h4' : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h2' : (f2 .GPR)[2]!.toNat = bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c2]; exact hlen.symm
  have h6' : (f2 .GPR)[6]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c6]
  have h7' : (f2 .GPR)[7]! = v + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c7]
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := bs) (ds := List.replicate bs.length 0) (ra := ra2)
    (dq := dq) (dq' := .own 1) (pm := ps) (pd := rwPerm) (pm' := rwPerm) hcfg hrip h2' (by simp) hps
    ⟨rfl, rfl⟩ rfl
  rw [h4', h6', h7'] at M
  iapply M $$ Ht Hb Hm H3
  iintro %f3 %⟨hcfg3, hrip3, r1, r8, hg3⟩ Hb Hm H3
  rw [hra2] at hrip3
  have q3 : (f3 .GPR)[3]! = v := by
    rw [hg3, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c3]
  have q4 : (f3 .GPR)[4]! = sp - 24 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_self]; exact (sn_p sp).2.1
  have qk : ∀ i ∈ [13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hg3, hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact ck _ (by decide)
  rw [h6', h7']
  clear hg3 hgpr h4' h2' h6' h7' c0 c2 c3 c4 c5 c6 c7 ck M hs32
  rw [← ea, sn_b1]
  ihave Hm := (bytesQ_append bs [0] (v + 8#64)).2 $$ [Hm Hn]
  · isplitl [Hm]
    · iexact Hm
    · iexact Hn
  iapply wp_bytes_user (by simp [bytesOf_length]) $$ Hty
  iintro %hu Hty
  have hp : v.toNat % 16 = 0 ∧ 16 ≤ v.toNat ∧ v.toNat < 2 ^ 47 :=
    ⟨hmb.1, hmb.2.1, by
      have h1 := hmb.2.2.1
      have h2 : _ := (by simpa [UserAddr, SafeJIT.Proc.Sys.userTop] using hu)
      first | omega | (rw [Nat.mod_eq_of_lt (by omega)] at h2; omega)⟩
  ihave Hl := ptsN_of_bytes $$ Hl
  ihave Hty := ptsN_of_bytes $$ Hty
  ihave Hty := (show ptsN v (.own 1) rwPerm 4 0#32 ⊢ ptsN v (.own 1) rwPerm 4 (Kind.str bs).code
    from .rfl) $$ Hty
  xstep Hc
  have s7 : (f3 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q3]
  have s3 : (f3 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q3]
  have s4 : (f3 .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]; exact (sn_sub sp).2.2.1
  have sk : ∀ i ∈ [13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact qk _ (by decide)
  clear hgpr q3 q4 qk hcfg3 hrip3
  generalize hG8 : f3 .GPR = G8 at *
  obtain ⟨ra3, hra3⟩ : ∃ w : BitVec 64, w = 0x406119#64 := ⟨_, rfl⟩
  xstep Hc with H3 writes (bytesOf 8 ra3)
  all_goals try (rw [s4])
  all_goals try (subst hra3; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra3]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra3]
  have t4 : (f3 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, s4]
  have t7 : (f3 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s7]
  have t3 : (f3 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s3]
  have tk : ∀ i ∈ [13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact sk _ (by decide)
  have GA := gc_add_spec (LS := LS) (k := .str bs) (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl trivial (by rw [t7]; exact hp)
  rw [t4, t7] at GA
  iapply GA $$ Ht HH Hty [Hl Hm] [] [HbS HbP] H3
  · simp only [objRest]
    isplitr
    · ipureintro; simp only [maxStrLen]; omega
    isplitl [Hl]
    · iexact Hl
    · iexact Hm
  · simp only [objBody]; iempintro
  · simp only [newBlk, Kind.bsz]; iframe
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨HH, Ho⟩ H3
  rw [hra3] at hrip4
  have u4 : (f4 .GPR)[4]! = sp - 24 := by rw [h44]; exact (sn_p sp).2.1
  have u3 : (f4 .GPR)[3]! = v := by rw [hk4 3 (by decide), t3]
  have uk : ∀ i ∈ [13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hk4 i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega)]
    exact tk i hi
  clear hk4 h44 t3 t4 t7 s3 s4 s7 sk tk GA
  generalize hG9 : f4 .GPR = G9 at *
  xstep Hc
  have v4 : (f4 .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u4]
  have v0 : (f4 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, u3]
  have vk : ∀ i ∈ [13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact uk _ (by decide)
  clear hgpr u4 u3 uk
  generalize hG10 : f4 .GPR = G10 at *
  xstep Hc with H2 (v := r3)
  all_goals try (rw [v4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  have w4 : (f4 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, v4]
    exact (sn_p sp).2.2.1
  have w0 : (f4 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v0]
  have wk : ∀ i ∈ [3, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hr3] <;>
      exact vk _ (by decide)
  clear hgpr v4 v0 vk
  generalize hG11 : f4 .GPR = G11 at *
  xstep Hc with H1 (v := r5)
  all_goals try (rw [w4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  have x4 : (f4 .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, w4]
    exact (sn_p sp).2.2.2.1
  have x0 : (f4 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, w0]
  have xk : ∀ i ∈ [3, 5, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hr5] <;>
      exact wk _ (by decide)
  clear hgpr w4 w0 wk
  generalize hG12 : f4 .GPR = G12 at *
  xstep Hc with H0 (v := r12)
  all_goals try (rw [x4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  have y4 : (f4 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, x4]
    exact (sn_p sp).2.2.2.2
  have y0 : (f4 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x0]
  have yk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hr12] <;>
      exact xk _ (by decide)
  clear hgpr x4 x0 xk
  generalize hG13 : f4 .GPR = G13 at *
  xstep Hc with Hra (v := ra)
  all_goals try (rw [y4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f4 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, y4]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        exact yk _ (by simp [calleeSaved])
  have z0 : (f4 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, y0]
  iapply K $$ %f4 %hret [Ho Hb Hs Hs4 H0 H1 H2 H3 HH HA Hos HS He Hbn Hd Hsd] Hra
  simp only [z0]
  iframe Ho Hb
  isplitl [Hs Hs4 H0 H1 H2 H3]
  · iapply sn_slots $$ Hs Hs4 H3 H2 H1 H0
  iexists os
  iframe


spec_holds str_new_spec := by
  iintro #HC #HΦ Hs HW Hb Hra K
  iapply str_new_specL (LS := []) hcfg hrip hpr' hal hsl hps hlen $$ HC HΦ Hs [HW] Hb Hra
  · iapply (show rtWorld ⊢ rtWorldL [] from .rfl) $$ HW
  iintro %f' %hc ⟨Ho, Hb, Hs, HW⟩ Hra
  iapply K $$ %f' %hc [Ho Hb Hs HW] Hra
  dsimp only
  iframe Ho Hb Hs
  iapply (show rtWorldL [] ⊢ rtWorld from .rfl) $$ HW

set_option maxHeartbeats 8000000 in
spec_holds str_value_spec := by
  replace hrip : f .RIP = 0x4062c0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ Hs HW Hb Hra K
  ihave HW := (show rtWorld ⊢ rtWorldL [] from .rfl) $$ HW
  unfold rtCtx rtWorldL
  icases HC with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := str_val_code $$ Ht
  ihave #HR := roImg_rt $$ Hro
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  ihave ⟨Hs, Hf⟩ := (slots_split (a := sp - 1600) (b := sp - 32) 196 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hf
  rw [ptsN_eq_bytes 8 (sp - 32) w3, ptsN_eq_bytes 8 (sp - 32 + 8) w2,
    ptsN_eq_bytes 8 (sp - 32 + 8 + 8) w1, ptsN_eq_bytes 8 (sp - 32 + 8 + 8 + 8) w0,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  obtain ⟨r12, hr12⟩ : ∃ v : BitVec 64, v = Gr[12]! := ⟨_, rfl⟩
  obtain ⟨r5, hr5⟩ : ∃ v : BitVec 64, v = Gr[5]! := ⟨_, rfl⟩
  obtain ⟨r3, hr3⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H0 writes (bytesOf 8 r12)
  all_goals try (rw [hs8])
  all_goals try (subst hr12; mside)
  rw [bytesOf_qword r12]
  have hs16 : Gr[4]! - 8 - 8 = sp - 16 := by rw [hsp]; bv_omega
  xstep Hc with H1 writes (bytesOf 8 r5)
  all_goals try (rw [hs16])
  all_goals try (subst hr5; mside)
  all_goals try (subst hr5; simp (disch := decide) only [vector_set!_getElem!_ne]; mside)
  rw [bytesOf_qword r5]
  have hs24 : Gr[4]! - 8 - 8 - 8 = sp - 24 := by rw [hsp]; bv_omega
  xstep Hc with H2 writes (bytesOf 8 r3)
  all_goals try (rw [hs24])
  all_goals try (subst hr3; mside)
  all_goals try (subst hr3; simp (disch := decide) only [vector_set!_getElem!_ne]; mside)
  rw [bytesOf_qword r3]
  xstep Hc
  xstep Hc
  by_cases hbig : 1073741799 < Gr[6]!.toNat
  · rw [if_pos ((sn_ja _).2 hbig)] at hrip
    xstep Hc
    xstep Hc
    have h4c : (f .GPR)[4]! - 8 = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; exact (sn_sub sp).2.2.2.2.1
    have h7c : (f .GPR)[7]! = 0x418a38#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    clear hgpr
    generalize hG1 : f .GPR = G1 at *
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406327#64 := ⟨_, rfl⟩
    xstep Hc with H3 writes (bytesOf 8 ra1)
    all_goals try (rw [h4c])
    all_goals try (subst hra1; mside)
    have h4' : (f .GPR)[4]! = sp - 32 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4c]
    have h7' : (f .GPR)[7]! = 0x418a38#64 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7c]
    ihave #HM := roImg_bytes (a := 0x418a38#64) (bs := strLenMsg ++ [0]) (by decide +kernel) $$ Hro
    ihave #HF := roImg_fmt $$ Hro
    have J := js_error_lit (E := E) (Φ := Φ) (os := os) (pm := pm) (pf := pm) (dqf := .discard)
      (fs := strLenMsg) hcfg hrip (by rw [h4']; exact (sn_al hal hsl).1) (by rw [h4']; exact (sn_al hal hsl).2) hpm hpm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [h4', h7', (sn_sub sp).2.2.2.2.2] at J
    iapply J $$ Ht HF HR Hs Hos HS HM Hbn Hd HΦ
  rw [if_neg (fun h => hbig ((sn_ja _).1 h))] at hrip
  have hL : bs.length ≤ 1073741799 := by omega
  xstep Hc
  xstep Hc
  xstep Hc
  have h4c : (f .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    exact (sn_sub sp).2.2.2.2.1
  have h7c : (f .GPR)[7]!.toNat = bs.length + 9 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [sn_len _ (by omega), hlen]
  have h12c : (f .GPR)[12]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h5c : (f .GPR)[5]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hkc : ∀ i ∈ [3, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4062dc#64 := ⟨_, rfl⟩
  xstep Hc with H3 writes (bytesOf 8 ra1)
  all_goals try (rw [h4c])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4' : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4c]
  have h7' : (f .GPR)[7]!.toNat = bs.length + 9 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7c]
  have hk' : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = (Gr.set! 5 Gr[6]! |>.set! 12 Gr[7]!)[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5c, h12c] <;>
      exact hkc _ (by decide)
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := sp - 1600) (b := sp - 64) 192 4 (sn_off sp).2.2.2.2.2.1).1 $$ Hs
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4', h7', (sn_sub sp).2.2.2.1] at M
  iapply M $$ Ht HA Hos He Hs4 H3
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ Hv HA Hs4 Hos He H3
  rw [hra1] at hrip2
  have gk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f2 .GPR)[i]! = (Gr.set! 5 Gr[6]! |>.set! 12 Gr[7]!)[i]! :=
    fun i hi => (hk2 i hi).trans (hk' i hi)
  clear hk2 hk' hkc hgpr hrip M h4c h7c h4' h7' h12c h5c
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h02]; decide)] at hrip
    xstep Hc; xstep Hc; xstep Hc
    ihave H3 := slot_of_qword' $$ H3
    ihave H2 := slot_of_qword' $$ H2
    ihave ⟨-, Hs⟩ := (slots_split (a := sp - 1600) (b := sp - 144) 182 10 (sn_off sp).1).1 $$ Hs
    ihave Hs := slots_cat 10 4 (sn_off sp).2.1 $$ Hs Hs4
    ihave Hs := slots_cat 14 1 (sn_off sp).2.2.1 $$ Hs H3
    ihave Hs := slots_cat 15 1 (sn_off sp).2.2.2.1 $$ Hs H2
    iapply (oom_tail_val (sp := sp - 16) hcfg hrip
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42]; exact (sn_off sp).2.2.2.2.1) hpm) $$
      Ht HR [Hs] Hos HS HΦ
    rw [(sn_off sp).2.2.2.2.2.2]; iexact Hs
  rw [if_neg (by rw [h02, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases Hv with (%h0 | Hn)
  · exact absurd h0 hv
  ihave Hn := mblock_eq.1 $$ Hn
  icases Hn with ⟨%hmb, HbS, HbP, Hm⟩
  ihave ⟨Hty, Hl, Hm, Hn⟩ := str_blk $$ Hm
  have b0 : (f2 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h02]
  have b3 : (f2 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h02]
  have b4 : (f2 .GPR)[4]! = sp - 32 + 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]
  have b5 : (f2 .GPR)[5]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [gk 5 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have b12 : (f2 .GPR)[12]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [gk 12 (by decide)]; simp (disch := decide) only [vector_set!_getElem!_self]
  have bk : ∀ i ∈ [13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> rw [gk _ (by decide)] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr gk h02 h42
  generalize hG3 : f2 .GPR = G3 at *
  rw [ptsN_eq_bytes 4 (v + 4#64), ptsN_eq_bytes 4 v]
  have he5 : gpr32 f2 5 = BitVec.ofNat 32 bs.length := by
    have e : (f2 .GPR)[5]! = Gr[6]! := by rw [hG3, b5]
    simp only [gpr32]; rw [hlen]; apply BitVec.eq_of_toNat_eq; simp at e ⊢; rw [e]
  xstep Hc with Hl writes (bytesOf 4 (BitVec.ofNat 32 bs.length))
  all_goals try (rw [b0])
  all_goals try nside
  all_goals try (rw [he5]; nside)
  xstep Hc
  xstep Hc
  xstep Hc
  have c0 : (f2 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b0]
  have c2 : (f2 .GPR)[2]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, b5]
  have c6 : (f2 .GPR)[6]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, b12]
  have c7 : (f2 .GPR)[7]! = v + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, b0]
  have c3 : (f2 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b3]
  have c4 : (f2 .GPR)[4]! = sp - 32 + 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b4]
  have c5 : (f2 .GPR)[5]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, b5]
  have ck : ∀ i ∈ [13, 14, 15], (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact bk _ (by decide)
  clear hgpr b0 b3 b4 b5 b12 bk he5
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc with Hty writes (bytesOf 4 0)
  all_goals try (rw [c0])
  all_goals try nside
  have ea : v + 8#64 + BitVec.ofNat 64 bs.length = v + Gr[6]! + 8#64 := by
    rw [hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]; ac_rfl
  rw [ptsN_eq_bytes 1 (v + 8#64 + BitVec.ofNat 64 bs.length), ea]
  xstep Hc with Hn writes (bytesOf 1 0)
  all_goals try (rw [c0, c5])
  all_goals try nside
  have hs32 : G4[4]! - 8 = sp - 32 := by rw [c4]; exact (sn_p sp).1
  obtain ⟨ra2, hra2⟩ : ∃ w : BitVec 64, w = 0x406301#64 := ⟨_, rfl⟩
  xstep Hc with H3 writes (bytesOf 8 ra2)
  all_goals try (rw [hs32])
  all_goals try (subst hra2; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra2]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra2]
  have h4' : (f2 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs32]
  have h2' : (f2 .GPR)[2]!.toNat = bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c2]; exact hlen.symm
  have h6' : (f2 .GPR)[6]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c6]
  have h7' : (f2 .GPR)[7]! = v + 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c7]
  have M := memcpy_spec (E := E) (Φ := Φ) (bs := bs) (ds := List.replicate bs.length 0) (ra := ra2)
    (dq := dq) (dq' := .own 1) (pm := ps) (pd := rwPerm) (pm' := rwPerm) hcfg hrip h2' (by simp) hps
    ⟨rfl, rfl⟩ rfl
  rw [h4', h6', h7'] at M
  iapply M $$ Ht Hb Hm H3
  iintro %f3 %⟨hcfg3, hrip3, r1, r8, hg3⟩ Hb Hm H3
  rw [hra2] at hrip3
  have q3 : (f3 .GPR)[3]! = v := by
    rw [hg3, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, c3]
  have q4 : (f3 .GPR)[4]! = sp - 24 := by
    rw [hg3]; simp (disch := decide) only [vector_set!_getElem!_self]; exact (sn_p sp).2.1
  have qk : ∀ i ∈ [13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hg3, hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact ck _ (by decide)
  rw [h6', h7']
  clear hg3 hgpr h4' h2' h6' h7' c0 c2 c3 c4 c5 c6 c7 ck M hs32
  rw [← ea, sn_b1]
  ihave Hm := (bytesQ_append bs [0] (v + 8#64)).2 $$ [Hm Hn]
  · isplitl [Hm]
    · iexact Hm
    · iexact Hn
  iapply wp_bytes_user (by simp [bytesOf_length]) $$ Hty
  iintro %hu Hty
  have hp : v.toNat % 16 = 0 ∧ 16 ≤ v.toNat ∧ v.toNat < 2 ^ 47 :=
    ⟨hmb.1, hmb.2.1, by
      have h1 := hmb.2.2.1
      have h2 : _ := (by simpa [UserAddr, SafeJIT.Proc.Sys.userTop] using hu)
      first | omega | (rw [Nat.mod_eq_of_lt (by omega)] at h2; omega)⟩
  ihave Hl := ptsN_of_bytes $$ Hl
  ihave Hty := ptsN_of_bytes $$ Hty
  ihave Hty := (show ptsN v (.own 1) rwPerm 4 0#32 ⊢ ptsN v (.own 1) rwPerm 4 (Kind.str bs).code
    from .rfl) $$ Hty
  xstep Hc
  have s7 : (f3 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q3]
  have s3 : (f3 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q3]
  have s4 : (f3 .GPR)[4]! - 8 = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]; exact (sn_sub sp).2.2.1
  have sk : ∀ i ∈ [13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact qk _ (by decide)
  clear hgpr q3 q4 qk hcfg3 hrip3
  generalize hG8 : f3 .GPR = G8 at *
  obtain ⟨ra3, hra3⟩ : ∃ w : BitVec 64, w = 0x406309#64 := ⟨_, rfl⟩
  xstep Hc with H3 writes (bytesOf 8 ra3)
  all_goals try (rw [s4])
  all_goals try (subst hra3; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra3]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra3]
  have t4 : (f3 .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, s4]
  have t7 : (f3 .GPR)[7]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s7]
  have t3 : (f3 .GPR)[3]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s3]
  have tk : ∀ i ∈ [13, 14, 15], (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact sk _ (by decide)
  have GA := gc_add_spec (LS := []) (k := .str bs) (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1)
    (pm' := rwPerm) hcfg hrip rfl trivial (by rw [t7]; exact hp)
  rw [t4, t7] at GA
  iapply GA $$ Ht HH Hty [Hl Hm] [] [HbS HbP] H3
  · simp only [objRest]
    isplitr
    · ipureintro; simp only [maxStrLen]; omega
    isplitl [Hl]
    · iexact Hl
    · iexact Hm
  · simp only [objBody]; iempintro
  · simp only [newBlk, Kind.bsz]; iframe
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨HH, Ho⟩ H3
  rw [hra3] at hrip4
  have u4 : (f4 .GPR)[4]! = sp - 24 := by rw [h44]; exact (sn_p sp).2.1
  have u3 : (f4 .GPR)[3]! = v := by rw [hk4 3 (by decide), t3]
  have uk : ∀ i ∈ [13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hk4 i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega)]
    exact tk i hi
  clear hk4 h44 t3 t4 t7 s3 s4 s7 sk tk GA
  generalize hG9 : f4 .GPR = G9 at *
  xstep Hc
  xstep Hc
  have v4 : (f4 .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, u4]
  have v0 : (f4 .GPR)[0]! = objTag ||| v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, u3]
    exact rna_tag v
  have vk : ∀ i ∈ [13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact uk _ (by decide)
  clear hgpr u4 u3 uk
  generalize hG10 : f4 .GPR = G10 at *
  xstep Hc with H2 (v := r3)
  all_goals try (rw [v4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  have w4 : (f4 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, v4]
    exact (sn_p sp).2.2.1
  have w0 : (f4 .GPR)[0]! = objTag ||| v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, v0]
  have wk : ∀ i ∈ [3, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hr3] <;>
      exact vk _ (by decide)
  clear hgpr v4 v0 vk
  generalize hG11 : f4 .GPR = G11 at *
  xstep Hc with H1 (v := r5)
  all_goals try (rw [w4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  have x4 : (f4 .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, w4]
    exact (sn_p sp).2.2.2.1
  have x0 : (f4 .GPR)[0]! = objTag ||| v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, w0]
  have xk : ∀ i ∈ [3, 5, 13, 14, 15], (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hr5] <;>
      exact wk _ (by decide)
  clear hgpr w4 w0 wk
  generalize hG12 : f4 .GPR = G12 at *
  xstep Hc with H0 (v := r12)
  all_goals try (rw [x4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  have y4 : (f4 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, x4]
    exact (sn_p sp).2.2.2.2
  have y0 : (f4 .GPR)[0]! = objTag ||| v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, x0]
  have yk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hr12] <;>
      exact xk _ (by decide)
  clear hgpr x4 x0 xk
  generalize hG13 : f4 .GPR = G13 at *
  xstep Hc with Hra (v := ra)
  all_goals try (rw [y4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f4 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, y4]
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;>
        exact yk _ (by simp [calleeSaved])
  have z0 : (f4 .GPR)[0]! = objTag ||| v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, y0]
  iapply K $$ %f4 %hret [Ho Hb Hs Hs4 H0 H1 H2 H3 HH HA Hos HS He Hbn Hd Hsd] Hra
  simp only [z0]
  iexists v
  isplitr
  · ipureintro; rfl
  iframe Ho Hb
  isplitl [Hs Hs4 H0 H1 H2 H3]
  · iapply sn_slots $$ Hs Hs4 H3 H2 H1 H0
  iapply (show rtWorldL [] ⊢ rtWorld from .rfl)
  unfold rtWorldL
  iexists os
  iframe

end heap

end SafeJIT.X86.Sep
