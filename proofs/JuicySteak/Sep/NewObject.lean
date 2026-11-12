import JuicySteak.Sep.Object

/-! `rt_new_object`: a fresh empty object of the root shape. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

set_option maxHeartbeats 4000000 in
/-- `rt_new_object`'s out-of-memory exit (as `oom_exit`). -/
theorem oom_exit_obj {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (x 2 - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run ⟨&rt_new_object+0x70#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply fwrite_spec (bs := oomMsg) (fd := fe) (by sl_simp; try exact hx0) (by sl_simp; try exact hsp) hout.2.1 (by sl_simp; rfl) hpm $$ Hc [Hs] Hos [HFe] []
  · sl_simp; iexact Hs
  · sl_simp; iexact HFe
  · icases HR with ⟨#HR, -⟩; sl_simp; iexact HR
  iintro %os' %x' %pos' %⟨hc, hs⟩ Hs Hos HFe -
  sl_simp
  sl_step Hc
  sl_step Hc
  have h2 : x' 2 = x 2 := by rw [hc 2 (by decide)]; sl_simp
  ihave ⟨-, Hs⟩ := (slots_split (a := x 2 - 128) (b := x 2 - 80) 6 10 (by bv_omega)).1 $$ Hs
  iapply libc_exit_spec (by sl_simp; rw [hc 0 (by decide)]; sl_simp; try exact hx0)
    (by sl_simp; rw [h2]; exact hsp) (by sl_simp; rw [hc 3 (by decide)]; sl_simp; exact hgp) $$ Hc [Hs] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; rw [h2]; iexact Hs
  · iexists po, pe, fo, uo, ao, fe, ue, ae, qo, pos'
    iframe Hpo Hpe HFo HFe
    ipureintro; exact ⟨hout.1.of_same hs, hout.2.1.of_same hs, hout.2.2⟩
  · have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
    sl_simp; (try rw [h0]); iexact HΦ

theorem obj_blk {p : Addr} :
    bytesAt p rwPerm (List.replicate 24 0) ⊢
      ptsN p (.own 1) rwPerm 8 0 ∗ ptsN (p + 8#64) (.own 1) rwPerm 8 0 ∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 0 := by
  have hr : List.replicate 24 (0 : Byte) = bytesOf 8 0 ++ (bytesOf 8 0 ++ bytesOf 8 0) := rfl
  rw [hr]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp [bytesOf_length]
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length]
    rw [show p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = p + 16#64 by bv_omega]

section heap
variable [HG : HeapGS]

/-- The continuation of `rt_new_object`. -/
abbrev newObjK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' p, ⌜Clobbers x x' callerSaved⌝ -∗ ⌜x' 10 = objTag ||| p⌝ -∗ objAt p .obj -∗
    slots (x 2 - 144) 18 -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxHeartbeats 8000000 in
/-- `rt_new_object()` (`4000aa6c`): a new empty object of the root shape. -/
theorem rt_new_object_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 144 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ shapeAt rootShapeA [] -∗ slots (x 2 - 144) 18 -∗ rtWorld -∗
      newObjK x f Φ -∗ WP (AExpr.run ⟨&rt_new_object#64, x, f⟩) {{ Φ }} := by
  unfold rtCtx rtWorld
  iintro #⟨%hpm, Hc, HF, HR, -, HI⟩ #HΦ #Hsh Hs ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ K
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 144) (b := x 2 - 16) 16 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 144) (b := x 2 - 64) 10 6 (by bv_omega)).1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply malloc_spec _ f os (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
    (by sl_simp; bv_omega) $$ Hc Hos He HA [H6]
  · sl_simp; iapply slots_mv (by bv_omega) $$ H6
  iintro %x' %hc Hm HA H6 Hos He
  have h2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
  have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; try exact hgp
  have h8 : x' 8 = x 8 := by rw [hc 8 (by decide)]; sl_simp
  sl_simp
  sl_step Hc
  sl_cases hz
  · ihave Hs := (slots_split (a := x 2 - 144) (b := x 2 - 64) 10 6 (by bv_omega)).2 $$ [Hs H6]
    · iframe Hs; iapply slots_mv (by bv_omega) $$ H6
    iapply oom_exit_obj (Φ := Φ) (by sl_simp; try exact h0) (by sl_simp; try exact h3)
      (by sl_simp; rw [h2]; bv_omega) hpm $$ Hc HR [Hs] Hos HS HΦ
    sl_simp; iapply slots_mv (by rw [h2]; bv_omega) $$ Hs
  icases Hm with (%hm | Hm)
  · exact absurd hm hz
  ihave Hm := mblock_eq.1 $$ Hm
  icases Hm with ⟨%hmb, HbS, HbP, Hm⟩
  ihave ⟨Ht, Hsh0, Hdp⟩ := obj_blk $$ Hm
  have hp8 : (x' 10 + 8#64).toNat % 8 = 0 := by bv_omega
  have hp16 : (x' 10 + 16#64).toNat % 8 = 0 := by bv_omega
  have hp0 : (x' 10).toNat % 8 = 0 := by bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply malloc_spec _ f os (by sl_simp; try exact h0) (by sl_simp; try exact h3)
    (by sl_simp; rw [h2]; bv_omega) $$ Hc Hos He HA [H6]
  · sl_simp; iapply slots_mv (by rw [h2]; bv_omega) $$ H6
  iintro %y %hc2 Hm2 HA H6 Hos He
  have g2 : y 2 = x 2 - 16 := by rw [hc2 2 (by decide)]; sl_simp; exact h2
  have g0 : y 0 = 0 := by rw [hc2 0 (by decide)]; sl_simp; try exact h0
  have g3 : y 3 = gpAddr := by rw [hc2 3 (by decide)]; sl_simp; try exact h3
  have g8 : y 8 = x' 10 := by rw [hc2 8 (by decide)]; sl_simp
  sl_simp
  sl_step Hc
  sl_step Hc
  sl_cases hy
  · ihave Hs := (slots_split (a := x 2 - 144) (b := x 2 - 64) 10 6 (by bv_omega)).2 $$ [Hs H6]
    · iframe Hs; iapply slots_mv (by rw [h2]; bv_omega) $$ H6
    iapply oom_exit_obj (Φ := Φ) (by sl_simp; try exact g0) (by sl_simp; try exact g3)
      (by sl_simp; rw [g2]; bv_omega) hpm $$ Hc HR [Hs] Hos HS HΦ
    sl_simp; iapply slots_mv (by rw [g2]; bv_omega) $$ Hs
  icases Hm2 with (%hm | Hm2)
  · exact absurd hm hy
  ihave Hdp := ptsN_mv (b := y 8 + 16#64) (by rw [g8]) $$ Hdp
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hw10 : w 10 = x' 10 := by subst hw; sl_simp; exact g8
  ihave Ht := ptsN_cast (n := 8) (w' := ((4#32 ++ 4#32).cast (by decide) : BitVec (8 * 8))) rfl (by decide) $$ Ht
  ihave ⟨Ht, Hcap⟩ := (spec_join (x' 10) 4#32 4#32).2 $$ Ht
  iapply wp_ptsN_user (n := 3) $$ Ht
  iintro %hu Ht
  have hpb : (w 10).toNat % 16 = 0 ∧ 16 ≤ (w 10).toNat ∧ (w 10).toNat < 2 ^ 38 := by
    rw [hw10]; exact ⟨hmb.1, hmb.2.1, by simpa [UserAddr, Sys.userTop] using hu.1⟩
  ihave HB : objBody (y 8) .obj $$ [Hcap Hsh0 Hdp Hm2]
  · rw [g8]; simp only [objBody, objBodyO, objRaw]
    iexists rootShapeA, [], []
    isplitl [Hcap Hsh0 Hdp Hm2]
    · iexists 4, y 10, List.replicate 32 0
      isplitr; · ipureintro; decide
      isplitl [Hcap]; · iapply ptsN_cast (by bv_omega) rfl $$ Hcap
      isplitl [Hsh0]; · iexact Hsh0
      isplitl [Hdp]; · iexact Hdp
      iapply (show mblock (y 10) 32 (List.replicate 32 0) ⊢
        mblock (y 10) (8 * 4) (wordsBytes [] ++ List.replicate 32 0) from .rfl) $$ Hm2
    isplitl; · iexact Hsh
    simp only [bigSepL]; iempintro
  have GA := gc_add_spec (LS := []) (x := w) (f := f) (Φ := Φ) (k := .obj) trivial
    (by subst hw; sl_simp <;> exact g0) (by subst hw; sl_simp; exact g3) hpb
  subst hw
  try simp (disch := decide) only [updX_same, updX_ne] at GA hw10
  iapply GA $$ Hc HH [Ht] [] HB [HbS HbP]
  · iapply (show ptsN (x' 10) (.own 1) rwPerm 4 4#32 ⊢ ptsN (y 8) (.own 1) rwPerm 4 Kind.obj.code by
      rw [g8]; exact .rfl) $$ Ht
  · simp only [objRest]; iempintro
  · rw [g8]; simp only [newBlk, Kind.bsz]; iframe
  iintro %z %hcz HH #Ho
  rw [clobbers_eq hcz (by decide)]
  simp only [callerSaved, List.foldl]
  sl_simp
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hcz : Clobbers x z callerSaved := by
    intro j hj
    by_cases h2j : j = 2
    · subst h2j hz; simp [updX, g2]; try bv_omega
    have e2 := hc2 j hj; have e1 := hc j hj
    subst hz
    unfold callerSaved at hj
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    simp only [updX] at e1 e2 ⊢
    by_cases a1 : j = 15 <;> by_cases a2 : j = 8 <;> by_cases a3 : j = 10 <;>
      by_cases a4 : j = 1 <;> simp [*] at e1 e2 ⊢ <;> omega
  have hz10 : z 10 = objTag ||| x' 10 := by subst hz; sl_simp; rw [g8]; simp only [objTag]; bv_decide
  iapply K $$ %z %(x' 10) %hcz %hz10 [Ho] [Hs H6 H0 H1] [Hos HS He HA HH Hbn Hd Hsd]
  · rw [g8]; iexact Ho
  · iapply (slots_split (a := x 2 - 144) (b := x 2 - 16) 16 2 (by bv_omega)).2
    isplitl [Hs H6]
    · iapply (slots_split (a := x 2 - 144) (b := x 2 - 64) 10 6 (by bv_omega)).2
      iframe Hs; iapply slots_mv (by rw [h2]; bv_omega) $$ H6
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
    simp only [slots]; iempintro
  · unfold rtWorld; iexists os; iframe

end heap

end JuicySteak.Sep
