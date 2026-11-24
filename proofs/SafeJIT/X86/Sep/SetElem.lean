import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.SetElemIdx

set_option linter.unusedSectionVars false
/-! `rt_set_elem` (at `0x407c50`) satisfies `rt_set_elem_spec`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Open `rt_set_elem`'s four save slots at the top of its frame. -/
theorem se_open {sp : Addr} {nj : Nat} (_hsl : 8 * seWx nj ≤ sp.toNat) :
    slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (seWx nj) ⊢
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) ∗
      (∃ w : BitVec 64, ptsN (sp - 32) (.own 1) rwPerm 8 w) ∗
      (∃ w : BitVec 64, ptsN (sp - 24) (.own 1) rwPerm 8 w) ∗
      (∃ w : BitVec 64, ptsN (sp - 16) (.own 1) rwPerm 8 w) ∗
      (∃ w : BitVec 64, ptsN (sp - 8) (.own 1) rwPerm 8 w) := by
  rw [show seWx nj = tnWx nj + 2 + 4 from rfl]
  iintro Hs
  ihave ⟨Hs, H⟩ := (slots_split (b := sp - 32) (tnWx nj + 2) 4
    (by unfold seWx at _hsl; bv_omega)).1 $$ Hs
  ihave ⟨H1, H⟩ := slots_succ.1 $$ H
  ihave ⟨H2, H⟩ := slots_succ.1 $$ H
  ihave ⟨H3, H⟩ := slots_succ.1 $$ H
  ihave ⟨H4, -⟩ := slots_succ.1 $$ H
  rw [show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  iframe

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds js_error_spec.Stmt] [SafeJIT.Holds js_error_lit.Stmt]
variable [SafeJIT.Holds realloc_spec.Stmt] [SafeJIT.Holds oom_part.Stmt]
variable [SafeJIT.Holds to_number_spec.Stmt]

set_option hygiene false in
local macro "se_push " H:ident v:term : tactic => `(tactic| (
  obtain ⟨b, hb⟩ : ∃ w : BitVec 64, w = $v := ⟨_, rfl⟩
  xstep Hc with $H:ident writes (bytesOf 8 b)
  all_goals pl_noniris (try (rw [hs]))
  all_goals pl_noniris (try (rw [hs']))
  all_goals pl_noniris (try (subst hb; mside))
  rw [bytesOf_qword b]
  subst hb))

set_option hygiene false in
local macro "se_simp" : tactic => `(tactic|
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
spec_holds rt_set_elem_spec := by
  replace hrip : f .RIP = 0x407c50#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #HΦ #Ha #Hi #Hv Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := seEl_code $$ Ht
  ihave ⟨Hs, ⟨%w3, H3⟩, ⟨%w5, H5⟩, ⟨%w12, H12⟩, ⟨%w13, H13⟩⟩ := se_open hsl $$ Hs
  rw [ptsN_eq_bytes 8 (sp - 8) w13, ptsN_eq_bytes 8 (sp - 16) w12, ptsN_eq_bytes 8 (sp - 24) w5,
    ptsN_eq_bytes 8 (sp - 32) w3]
  have hs : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  have hs' : Gr[4]! - 8#64 = sp - 8 := by rw [hsp]; rfl
  se_push H13 Gr[13]!
  clear hs hs'
  have e1 := hgpr
  generalize hF1 : f .GPR = F1 at *
  xstep Hc
  have e2 := hgpr
  generalize hF2 : f .GPR = F2 at *
  have hs : F2[4]! - 8 = sp - 16 := by rw [e2, e1]; se_simp; bv_omega
  have hs' : F2[4]! - 8#64 = sp - 16 := hs
  have hv : F2[12]! = Gr[12]! := by rw [e2, e1]; se_simp
  se_push H12 F2[12]!
  rw [hv]; clear hs hs' hv
  have e3 := hgpr
  generalize hF3 : f .GPR = F3 at *
  xstep Hc
  have e4 := hgpr
  generalize hF4 : f .GPR = F4 at *
  have hs : F4[4]! - 8 = sp - 24 := by rw [e4, e3, e2, e1]; se_simp; bv_omega
  have hs' : F4[4]! - 8#64 = sp - 24 := hs
  have hv : F4[5]! = Gr[5]! := by rw [e4, e3, e2, e1]; se_simp
  se_push H5 F4[5]!
  rw [hv]; clear hs hs' hv
  have e5 := hgpr
  generalize hF5 : f .GPR = F5 at *
  xstep Hc
  have e6 := hgpr
  generalize hF6 : f .GPR = F6 at *
  have hs : F6[4]! - 8 = sp - 32 := by rw [e6, e5, e4, e3, e2, e1]; se_simp; bv_omega
  have hs' : F6[4]! - 8#64 = sp - 32 := hs
  have hv : F6[3]! = Gr[3]! := by rw [e6, e5, e4, e3, e2, e1]; se_simp
  se_push H3 F6[3]!
  rw [hv]; clear hs hs' hv
  have e7 := hgpr
  generalize hF7 : f .GPR = F7 at *
  xstep Hc
  have e8 := hgpr
  generalize hF8 : f .GPR = F8 at *
  have h4 : F8[4]! = sp - 40 := by rw [e8, e7, e6, e5, e4, e3, e2, e1]; se_simp; bv_omega
  have h5 : F8[5]! = Gr[2]! := by rw [e8, e7, e6, e5, e4, e3, e2, e1]; se_simp
  have h0 : F8[0]! = Gr[7]! >>> 48 := by rw [e8, e7, e6, e5, e4, e3, e2, e1]; se_simp; first | rfl | bv_decide
  have hk : ∀ j, j ≠ 0 → j ≠ 4 → j ≠ 5 → F8[j]! = Gr[j]! := by
    intro j a b c; rw [e8, e7, e6, e5, e4, e3, e2, e1]
    simp (disch := omega) only [vector_set!_getElem!_ne]
  clear e1 e2 e3 e4 e5 e6 e7 e8 hF1 hF2 hF3 hF4 hF5 hF6 hF7
  ihave Fr : seFr sp Gr $$ [H3 H5 H12 H13]
  · isplitl [H3]; · iexact H3
    isplitl [H5]; · iexact H5
    isplitl [H12]; · iexact H12
    iexact H13
  clear hsp
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i ho
    simp only [Functions.RAX, h0] at ho
    have hx : Gr[7]! >>> 48 = 0xFFFC#64 := by revert ho; generalize Gr[7]! = v; bv_decide
    clear ho
    ihave Hv' := (show valOk Gr[7]! ⊢ iprop(⌜IsNum Gr[7]!⌝ ∨ ⌜IsSpecial Gr[7]!⌝ ∨
      ∃ k, ⌜Gr[7]! >>> 48 = 0xFFFC#64⌝ ∗ objAt (Gr[7]! &&& ptrMask) k) from .rfl) $$ Ha
    icases Hv' with (%hn | %hs | ⟨%k, -, #Ho⟩)
    · exfalso; unfold IsNum at hn; revert hx hn; generalize Gr[7]! = v; bv_decide
    · exfalso; obtain ⟨hs, -⟩ := hs; revert hx hs; generalize Gr[7]! = v; bv_decide
    ihave %hpa := objAt_pure $$ Ho
    xstep Hc; xstep Hc; xstep Hc
    have h3p : (f .GPR)[3]! = Gr[7]! &&& ptrMask := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [hk 7 (by decide) (by decide) (by decide)]
      first | rfl | (unfold ptrMask; bv_decide)
    have g3 : ∀ i, i ≠ 0 → i ≠ 3 → (f .GPR)[i]! = F8[i]! := by
      intro i h0 h3; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    have h4d := (g3 4 (by decide) (by decide)).trans h4
    have h5d := (g3 5 (by decide) (by decide)).trans h5
    have h6d := (g3 6 (by decide) (by decide)).trans (hk 6 (by decide) (by decide) (by decide))
    have h14d := (g3 14 (by decide) (by decide)).trans (hk 14 (by decide) (by decide) (by decide))
    have h15d := (g3 15 (by decide) (by decide)).trans (hk 15 (by decide) (by decide) (by decide))
    clear g3 hgpr
    generalize hpp : Gr[7]! &&& ptrMask = p at *
    generalize hF9 : f .GPR = F9 at *
    ihave ⟨%dq, Htt, Hret⟩ := rtWorld_ty $$ HW Ho
    rw [ptsN_eq_bytes 4 p]
    xstep Hc with Htt (v := k.code)
    all_goals pl_noniris (try (rw [h3p]))
    all_goals pl_noniris pside
    rw [← ptsN_eq_bytes 4 p]
    ihave HW := Hret $$ Htt
    xstep Hc
    split at hrip
    · iapply (se_ret hpr' hcfg hsl hrip (by rw [hgpr]; exact h4d) (by rw [hgpr]; exact h5d)
        (by rw [hgpr]; exact h14d) (by rw [hgpr]; exact h15d)) $$ Hc Fr Hs HW HJ Hra K
    · rename_i hb
      cases k
      case arr =>
        have e := hgpr
        xstep Hc; xstep Hc; xstep Hc; xstep Hc
        have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F9[i]! := by
          intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; try rw [e]
        split at hrip
        · iapply (se_int (pm := pm) hpr' hcfg hsl hal hrip ((g 3 (by decide)).trans h3p)
            ((g 4 (by decide)).trans h4d) ((g 5 (by decide)).trans h5d) ((g 6 (by decide)).trans h6d)
            ((g 14 (by decide)).trans h14d) ((g 15 (by decide)).trans h15d)) $$
            HC HΦ Hv Hc Ho HW Fr Hs HJ Hra K
        · iapply (seEl_num (pm := pm) hpr' hcfg hsl hal hrip ((g 3 (by decide)).trans h3p)
            ((g 4 (by decide)).trans h4d) ((g 5 (by decide)).trans h5d) ((g 6 (by decide)).trans h6d)
            ((g 14 (by decide)).trans h14d) ((g 15 (by decide)).trans h15d)) $$
            HC HΦ Hv Hi Hc Ho HW Fr Hs HJ Hra K
      all_goals (exfalso; simp only [Kind.code] at hb; revert hb; decide)
  · rename_i ho
    have e := hgpr
    xstep Hc; xstep Hc; xstep Hc; xstep Hc
    have g : ∀ i, i ≠ 0 → (f .GPR)[i]! = F8[i]! := by
      intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; try rw [e]
    have h4d := (g 4 (by decide)).trans h4
    have h5d := (g 5 (by decide)).trans h5
    have h7d := (g 7 (by decide)).trans (hk 7 (by decide) (by decide) (by decide))
    have h14d := (g 14 (by decide)).trans (hk 14 (by decide) (by decide) (by decide))
    have h15d := (g 15 (by decide)).trans (hk 15 (by decide) (by decide) (by decide))
    split at hrip
    · rename_i hb
      rw [hk 7 (by decide) (by decide) (by decide)] at hb
      have hv : Gr[7]! = 0xfffa000000000002#64 ∨ Gr[7]! = 0xfffa000000000003#64 := by
        revert hb; generalize Gr[7]! = v; bv_decide
      iapply (se_tyErr hcfg hsl hal hrip h4d h7d hv) $$ HC HΦ Hc Hs HW
    · iapply (se_ret hpr' hcfg hsl hrip h4d h5d h14d h15d) $$ Hc Fr Hs HW HJ Hra K

end heap
end SafeJIT.X86.Sep
