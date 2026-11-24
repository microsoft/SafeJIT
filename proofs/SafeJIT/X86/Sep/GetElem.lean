import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.GetElemErr

set_option linter.unusedSectionVars false
/-! `rt_get_elem` (at `0x407ac0`) satisfies `rt_get_elem_spec`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds to_number_spec.Stmt] [SafeJIT.Holds str_new_specL.Stmt]
variable [SafeJIT.Holds to_string_spec.Stmt] [SafeJIT.Holds js_error_spec.Stmt]

omit J HG in
theorem ge_pers3 {A B C : IP} : ⊢ □ A -∗ □ B -∗ □ C -∗ □ iprop(A ∗ B ∗ C) := by
  iintro #HA #HB #HC !>
  isplitl []
  · iexact HA
  isplitl []
  · iexact HB
  iexact HC

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
spec_holds rt_get_elem_spec := by
  replace hrip : f .RIP = 0x407ac0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Ha #Hi Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := ge_code $$ Ht
  have hS := slots_split (a := sp - BitVec.ofNat 64 (8 * geWx nj)) (b := sp - 8) (tnWx nj + 1) 1
    (by unfold geWx at hsl ⊢; bv_omega)
  rw [show tnWx nj + 1 + 1 = geWx nj from rfl] at hS
  ihave ⟨Hs, H3⟩ := hS.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ H3
  rw [ptsN_eq_bytes 8 (sp - 8) w3]
  xstep Hc
  have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h4 : (f .GPR)[4]! = sp := (g 4 (by decide)).trans hsp
  have h0 : (f .GPR)[0]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  clear hgpr
  generalize hF1 : f .GPR = F1 at *
  have hs8 : F1[4]! - 8 = sp - 8 := by rw [h4]
  have hs8' : F1[4]! - 8#64 = sp - 8 := by rw [h4]; rfl
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = F1[3]! := ⟨_, rfl⟩
  xstep Hc with H3 writes (bytesOf 8 b3)
  all_goals pl_noniris (try (rw [hs8]))
  all_goals pl_noniris (try (rw [hs8']))
  all_goals pl_noniris (try (subst hb3; mside))
  rw [bytesOf_qword b3, show b3 = Gr[3]! from hb3.trans (g 3 (by decide))]
  clear hb3 b3
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  have g2 : ∀ i, i ≠ 0 → i ≠ 3 → i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
    intro i h0 h3 h4'; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact g i h0
  have h4c : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs8]
  have h3c : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact g 7 (by decide)
  have hk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3; simp [calleeSaved] at hi; exact g2 i (by omega) h3 (by omega)
  have h6c := g2 6 (by decide) (by decide) (by decide)
  have h0c : (f .GPR)[0]! = Gr[7]! >>> 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h0]; first | rfl | bv_decide
  have hal' : sp.toNat % 16 = 8 := hal
  have h7c := g2 7 (by decide) (by decide) (by decide)
  clear g2 hgpr
  generalize hF2 : f .GPR = F2 at *
  split at hrip
  · rename_i ho
    simp (disch := decide) only [Functions.RAX, vector_set!_getElem!_self, h0] at ho
    have hx : Gr[7]! >>> 48 = 0xFFFC#64 := by revert ho; generalize Gr[7]! = v; bv_decide
    clear ho
    ihave Hv' := (show valOk Gr[7]! ⊢ iprop(⌜IsNum Gr[7]!⌝ ∨ ⌜IsSpecial Gr[7]!⌝ ∨
      ∃ k, ⌜Gr[7]! >>> 48 = 0xFFFC#64⌝ ∗ objAt (Gr[7]! &&& ptrMask) k) from .rfl) $$ Ha
    icases Hv' with (%hn | %hs | ⟨%k, -, #Ho⟩)
    · exfalso; unfold IsNum at hn; revert hx hn; generalize Gr[7]! = v; bv_decide
    · exfalso; obtain ⟨hs, -⟩ := hs; revert hx hs; generalize Gr[7]! = v; bv_decide
    ihave %hpa := objAt_pure $$ Ho
    xstep Hc; xstep Hc
    have h3p : (f .GPR)[3]! = Gr[7]! &&& ptrMask := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3c]
      first | rfl | (unfold ptrMask; bv_decide)
    have g3 : ∀ i, i ≠ 0 → i ≠ 3 → (f .GPR)[i]! = F2[i]! := by
      intro i h0 h3; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h4d : (f .GPR)[4]! = sp - 8 := (g3 4 (by decide) (by decide)).trans h4c
    have h6d : (f .GPR)[6]! = Gr[6]! := (g3 6 (by decide) (by decide)).trans h6c
    have hkd : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3; rw [g3 i (by simp [calleeSaved] at hi; omega) h3]; exact hk i hi h3
    clear g3 hgpr
    generalize hpp : Gr[7]! &&& ptrMask = p at *
    generalize hF3 : f .GPR = F3 at *
    ihave ⟨%dq, Htt, Hret⟩ := rtWorld_ty $$ HW Ho
    rw [ptsN_eq_bytes 4 p]
    xstep Hc with Htt (v := k.code)
    all_goals pl_noniris (try (rw [h3p]))
    all_goals pl_noniris pside
    have g4 : ∀ i, i ≠ 0 → (f .GPR)[i]! = F3[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h0e : (f .GPR)[0]! = BitVec.setWidth 64 k.code := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    clear hgpr
    rw [← ptsN_eq_bytes 4 p]
    ihave HW := Hret $$ Htt
    generalize hF4 : f .GPR = F4 at *
    xstep Hc; xstep Hc
    have e : f .GPR = F4 := hgpr
    have h3e : F4[3]! = p := (g4 3 (by decide)).trans h3p
    have h4e : F4[4]! = sp - 8 := (g4 4 (by decide)).trans h4d
    have h6e : F4[6]! = Gr[6]! := (g4 6 (by decide)).trans h6d
    have hke : ∀ i ∈ calleeSaved, i ≠ 3 → F4[i]! = Gr[i]! := by
      intro i hi h3; rw [g4 i (by simp [calleeSaved] at hi; omega)]; exact hkd i hi h3
    clear g4 h3p h4d h6d hkd
    split at hrip
    · rename_i hb
      simp only [gpr32, hF4, h0e] at hb
      cases k
      case arr =>
        clear hgpr
        have NEXT : geNext E Φ Gr sp ra dq' pm' nj p 0x407bf0#64 iprop(rtCtx pm ∗ Φ 1 ∗ objAt p .arr) := by
          intro f' hc' hr' h4' h3' h0' hk'
          iintro #HR H3 Hs HW HJ Hra K
          icases HR with ⟨#HC, #HΦ, #Ho⟩
          ihave #Ht := rtCtx_text $$ HC
          ihave #Hc := ge_code $$ Ht
          iapply (ge_arrI hpr' hc' hsl hr' h4' h3' h0' hk') $$ Hc Ho H3 Hs HW HJ Hra K
        ihave #HR := ge_pers3 $$ HC HΦ Ho
        xstep Hc; xstep Hc; xstep Hc; xstep Hc
        have g5 : ∀ i, i ≠ 0 → (f .GPR)[i]! = F4[i]! := by
          intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; try rw [e]
        have hk5 : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
          intro i hi h3; rw [g5 i (by simp [calleeSaved] at hi; omega)]; exact hke i hi h3
        have h35 := (g5 3 (by decide)).trans h3e
        have h45 := (g5 4 (by decide)).trans h4e
        have h65 := (g5 6 (by decide)).trans h6e
        split at hrip
        · iapply (ge_int (Or.inl ⟨rfl, rfl⟩) hpr' hcfg hsl hrip h45 h35 hk5 NEXT) $$ Hc HR H3 Hs HW HJ Hra K
        · iapply (ge_num (pm := pm) (Or.inr ⟨rfl, rfl⟩) hpr' hcfg hsl hal' hrip h45 h35 h65 hk5 NEXT) $$
            HC HΦ Hc Hi HR H3 Hs HW HJ Hra K
      all_goals (exfalso; simp only [Kind.code] at hb; revert hb; decide)
    · rename_i hb
      simp only [gpr32, hF4, h0e] at hb
      clear hgpr
      xstep Hc
      have e1 : f .GPR = F4 := by first | exact hgpr | exact hgpr.trans e
      xstep Hc
      have e2 : f .GPR = F4 := by first | exact hgpr | exact hgpr.trans e1
      split at hrip
      · rw [← e2] at h4e hke
        iapply (ge_undef hpr' hcfg hsl hrip h4e hke) $$ Hc H3 Hs HW HJ Hra K
      rename_i hz
      simp only [gpr32, e, e1, h0e] at hz
      clear e
      cases k
      case str cs =>
        replace e := e2
        clear hgpr
        have NEXT : geNext E Φ Gr sp ra dq' pm' nj p 0x407b68#64
            iprop(rtCtx pm ∗ Φ 1 ∗ objAt p (.str cs)) := by
          intro f' hc' hr' h4' h3' h0' hk'
          iintro #HR H3 Hs HW HJ Hra K
          icases HR with ⟨#HC, #HΦ, #Ho⟩
          ihave #Ht := rtCtx_text $$ HC
          ihave #Hc := ge_code $$ Ht
          iapply (ge_strI hpr' hc' hsl hal' hr' h4' h3' h0' hk') $$ HC HΦ Hc Ho H3 Hs HW HJ Hra K
        ihave #HR := ge_pers3 $$ HC HΦ Ho
        xstep Hc; xstep Hc; xstep Hc; xstep Hc
        have g5 : ∀ i, i ≠ 0 → (f .GPR)[i]! = F4[i]! := by
          intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; try rw [e]
        have hk5 : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
          intro i hi h3; rw [g5 i (by simp [calleeSaved] at hi; omega)]; exact hke i hi h3
        have h35 := (g5 3 (by decide)).trans h3e
        have h45 := (g5 4 (by decide)).trans h4e
        have h65 := (g5 6 (by decide)).trans h6e
        split at hrip
        · iapply (ge_int (Or.inr ⟨rfl, rfl⟩) hpr' hcfg hsl hrip h45 h35 hk5 NEXT) $$ Hc HR H3 Hs HW HJ Hra K
        · iapply (ge_num (pm := pm) (Or.inl ⟨rfl, rfl⟩) hpr' hcfg hsl hal' hrip h45 h35 h65 hk5 NEXT) $$
            HC HΦ Hc Hi HR H3 Hs HW HJ Hra K
      all_goals (exfalso; simp only [Kind.code] at hz; revert hz; decide)
  · rename_i ho
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have g3 : ∀ i, i ≠ 0 → (f .GPR)[i]! = F2[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h4d : (f .GPR)[4]! = sp - 8 := (g3 4 (by decide)).trans h4c
    have h3d : (f .GPR)[3]! = Gr[7]! := (g3 3 (by decide)).trans h3c
    have h6d : (f .GPR)[6]! = Gr[6]! := (g3 6 (by decide)).trans h6c
    have hkd : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
      intro i hi h3; rw [g3 i (by simp [calleeSaved] at hi; omega)]; exact hk i hi h3
    split at hrip
    · rename_i hb
      rw [h7c] at hb
      have hv : Gr[7]! = 0xfffa000000000002#64 ∨ Gr[7]! = 0xfffa000000000003#64 := by
        revert hb; generalize Gr[7]! = v; bv_decide
      iapply (ge_err hcfg hsl hal' hrip h4d h3d h6d hv) $$ HC HΦ Hc Hi Hs HW HJ
    · iapply (ge_undef hpr' hcfg hsl hrip h4d hkd) $$ Hc H3 Hs HW HJ Hra K

end heap
end SafeJIT.X86.Sep
