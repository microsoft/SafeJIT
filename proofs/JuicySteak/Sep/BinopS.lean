/-
`rt_binop`'s `+` on strings: concatenation.
-/
import JuicySteak.Sep.BinopE

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

omit HG in
/-- Split `rt_binop`'s callee area into 10 low words and `to_string`'s stack. -/
theorem bo_ts (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * boW nj ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) ⊣⊢
      slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) 10 ∗
      slots (x 2 - 80 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj) := by
  have := tsW_ge nj
  rw [show t32W nj = 10 + tsW nj by unfold t32W tnW; omega]
  exact slots_split 10 (tsW nj) (by unfold boW t32W tnW at hsl ⊢; bv_omega)

omit G HG in
theorem clob_ext {x y : Nat → BitVec 64} {L : List Nat} (h : Clobbers x y L) :
    Clobbers x y (18 :: 19 :: 20 :: 21 :: L) :=
  h.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ hj)))

omit G HG in
theorem clob_cs {x y : Nat → BitVec 64} (h : Clobbers x y callerSaved) :
    Clobbers x y (18 :: 19 :: 20 :: 21 :: 1 :: 2 :: 8 :: 9 :: callerSaved) :=
  clob_ext (h.mono fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ hj))))

theorem objAt_str_open {p : Addr} {cs : List Byte} : objAt p (.str cs) ⊢
    ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 38⌝ ∗ ⌜cs.length ≤ maxStrLen⌝ := by
  unfold objAt objRo
  iintro ⟨%hp, -, %hl⟩
  isplitr; · ipureintro; exact hp
  ipureintro; exact hl

omit HG in
theorem rtCtx_open {pm : Perm} : rtCtx pm ⊢ ⌜pm.r = true⌝ ∗ fmtRo pm ∗ rtRo pm ∗ roImg pm := by
  unfold rtCtx
  iintro ⟨%h, -, #HF, #HR, -, HI⟩
  isplitr; · ipureintro; exact h
  isplitl []; · iexact HF
  isplitl []; · iexact HR
  iexact HI

theorem rtWorld_open : rtWorld ⊣⊢ ∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗
    bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld := .rfl

omit HG in
set_option maxHeartbeats 4000000 in
/-- `rt_binop`'s out-of-memory exit, which spills `fs0` before the `fwrite`. -/
theorem oom_exit_fs {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {w : BitVec 64}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (x 2 - 128) 16 -∗ ptsN (x 2 + 8) (.own 1) rwPerm 8 w -∗
      osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run ⟨&rt_binop+0x5bc#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR Hs Hw Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_fregs g hg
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

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 16000000 in
/-- String concatenation: `to_string` both sides, then a fresh string with both contents. -/
theorem bo_cat {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_binop+0x454#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨HU, ⟨%w0, H1⟩, ⟨⟨%w1, HS1⟩, ⟨%w2, HS2⟩, ⟨%w3, HS3⟩, ⟨%w4, HS4⟩⟩, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hyA 3 (by decide)).trans hgp
  have := tsW_ge nj
  ihave ⟨Hlo, Hl⟩ := (bo_ts x nj hsl).1 $$ Hl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact hy3
  have hz2 : z 2 = x 2 - 80 := by subst hz; sl_simp; exact hy2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hz9 : z 9 = x 12 := by subst hz; sl_simp; exact h9
  have hzA : Clobbers x z (18 :: 19 :: 20 :: 21 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
    subst hz; eclobu (clob_ext hyA)
  iapply to_string_spec (pm := pm) nj hnj z g Φ hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold boW t32W tnW at hsl; bv_omega) $$ HC HΦ [] [Hl] HW HJ
    [HU H1 HS1 HS2 HS3 HS4 H7 H8 H9 Hlo K]
  · rw [hz10]; iexact Ha
  · iapply slots_mv (by rw [hz2]) $$ Hl
  iintro %x1 %f1 %csA %⟨hc1, hf1⟩ #HoA Hl HW HJ
  sl_ret hz
  have hx1A := hzA.trans (clob_cs hc1)
  have hx12 : x1 2 = x 2 - 80 := by rw [hc1 2 (by decide)]; exact hz2
  have hx19 : x1 9 = x 12 := by rw [hc1 9 (by decide)]; exact hz9
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have hu0 : u 0 = 0 := by subst hu; sl_simp; exact (hx1A 0 (by decide)).trans hx0
  have hu3 : u 3 = gpAddr := by subst hu; sl_simp; exact (hx1A 3 (by decide)).trans hgp
  have hu2 : u 2 = x 2 - 80 := by subst hu; sl_simp; exact hx12
  have hu10 : u 10 = x 12 := by subst hu; sl_simp; exact hx19
  have hu18 : u 18 = x1 10 := by subst hu; sl_simp
  have huA : Clobbers x u (18 :: 19 :: 20 :: 21 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
    subst hu; eclobu hx1A
  iapply to_string_spec (pm := pm) nj hnj u f1 Φ hu0 hu3 (by rw [hu2]; bv_omega)
    (by rw [hu2]; unfold boW t32W tnW at hsl; bv_omega) $$ HC HΦ [] [Hl] HW HJ
    [HU H1 HS1 HS2 HS3 HS4 H7 H8 H9 Hlo K]
  · rw [hu10]; iexact Hb
  · iapply slots_mv (by rw [hu2, hz2]) $$ Hl
  iintro %x2 %f2 %csB %⟨hc2, hf2⟩ #HoB Hl HW HJ
  sl_ret hu
  have hx2A := huA.trans (clob_cs hc2)
  have hx22 : x2 2 = x 2 - 80 := by rw [hc2 2 (by decide)]; exact hu2
  have hx218 : x2 18 = x1 10 := by rw [hc2 18 (by decide)]; exact hu18
  ihave ⟨%hpA, %hlA⟩ := objAt_str_open $$ HoA
  ihave ⟨%hpB, %hlB⟩ := objAt_str_open $$ HoB
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨%dqA, HH, HtA, HlA, HbA, HretA⟩ := heap_borrow_str (LS := []) $$ HH HoA
  ihave ⟨%dqB, HH, HtB, HlB, HbB, HretB⟩ := heap_borrow_str $$ HH HoB
  sl_step Hc with HlB
  ihave HlA' := ptsN_mv (b := x2 18 + 4#64) (by rw [hx218]) $$ HlA
  sl_step Hc with HlA'
  ihave HlA := ptsN_mv (b := x1 10 + 4#64) (by rw [hx218]) $$ HlA'
  iterate 9 sl_step Hc
  sl_cases hbig
  · -- RangeError
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    have hv0 : v 0 = 0 := by subst hv; sl_simp; exact (hx2A 0 (by decide)).trans hx0
    have hv3 : v 3 = gpAddr := by subst hv; sl_simp; exact (hx2A 3 (by decide)).trans hgp
    have hv2 : v 2 = x 2 - 80 := by subst hv; sl_simp; exact hx22
    have hv10 : v 10 = &_etext#64 + BitVec.ofNat 64 3008 := by subst hv; sl_simp
    ihave HM := roImg_str (pm := pm) 3008 strLenMsg (by decide +kernel) (by decide) $$ HI
    ihave ⟨-, Hl⟩ := (slots_split_top 170 (by omega)
      (b := x 2 - 80 - 1360) (by rw [hu2]; unfold boW t32W tnW at hsl; bv_omega)).1 $$ Hl
    iapply js_error_lit (x := v) (fs := strLenMsg) hv0 hv3 (by rw [hv2]; bv_omega)
      (by rw [hv2]; unfold boW t32W tnW at hsl; bv_omega) hpm hpm (by decide) (by decide) (by decide)
      $$ Hc HF HR [Hl] Hos HS [HM] Hbn Hd HΦ
    · rw [hv2]; iexact Hl
    · rw [hv10]; iexact HM
  -- malloc(len + 9)
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have hv0 : v 0 = 0 := by subst hv; sl_simp; exact (hx2A 0 (by decide)).trans hx0
  have hv3 : v 3 = gpAddr := by subst hv; sl_simp; exact (hx2A 3 (by decide)).trans hgp
  have hv2 : v 2 = x 2 - 80 := by subst hv; sl_simp; exact hx22
  have hlA' : csA.length < 2 ^ 31 := by unfold maxStrLen at hlA; omega
  have hlB' : csB.length < 2 ^ 31 := by unfold maxStrLen at hlB; omega
  have hv9 : v 9 = BitVec.ofNat 64 (csA.length + csB.length) := by
    subst hv; sl_simp; rw [sext_zext hlA', sext_zext hlB', BitVec.ofNat_add]
  rw [sext_zext hlA', sext_zext hlB', ← BitVec.ofNat_add] at hbig
  have hL : csA.length + csB.length ≤ 1073741799 := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat] at hbig; unfold maxStrLen at hlA hlB; omega
  have hv10 : (v 10).toNat = csA.length + csB.length + 9 := by
    rw [show v 10 = v 9 + 9#64 by subst hv; sl_simp, hv9]; bv_omega
  have hv20 : v 20 = (BitVec.ofNat 32 csA.length).signExtend 64 := by subst hv; sl_simp
  have hv21 : v 21 = (BitVec.ofNat 32 csB.length).signExtend 64 := by subst hv; sl_simp
  have hv18 : v 18 = x1 10 := by subst hv; sl_simp; exact hx218
  have hv19 : v 19 = x2 10 := by subst hv; sl_simp
  ihave ⟨Hl, H6⟩ := (slots_split_top 6 (by omega)
    (b := x 2 - 80 - 48) (by rw [hu2]; unfold boW t32W tnW at hsl; bv_omega)).1 $$ Hl
  iapply malloc_spec v _ os hv0 hv3 (by rw [hv2]; bv_omega) $$ Hc Hos He HA [H6]
  · rw [hv2]; iexact H6
  iintro %x3 %hc3 Hm HA H6 Hos He
  have hx3A : Clobbers x x3 (18 :: 19 :: 20 :: 21 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
    refine (show Clobbers x v _ by subst hv; eclobu hx2A).trans (clob_cs hc3)
  have hx32 : x3 2 = x 2 - 80 := by rw [hc3 2 (by decide)]; exact hv2
  sl_ret hv
  sl_step Hc
  sl_step Hc
  sl_cases hz
  · -- out of memory
    sl_regs v hv'
    ihave Hl := (slots_split_top 6 (by omega) (k := tsW nj) (a := u 2 - BitVec.ofNat 64 (8 * tsW nj))
      (b := x 2 - 80 - 48) (by rw [hu2]; unfold boW t32W tnW at hsl; bv_omega)).2 $$ [Hl H6]
    · iframe Hl; rw [hv2]; iexact H6
    ihave ⟨-, Hl⟩ := (slots_split_top 16 (by omega) (k := tsW nj) (a := u 2 - BitVec.ofNat 64 (8 * tsW nj))
      (b := x 2 - 80 - 128) (by rw [hu2]; unfold boW t32W tnW at hsl; bv_omega)).1 $$ Hl
    iapply oom_exit_fs (x := v) (by subst hv'; sl_simp; exact (hx3A 0 (by decide)).trans hx0)
      (by subst hv'; sl_simp; exact (hx3A 3 (by decide)).trans hgp)
      (by subst hv'; sl_simp; rw [hx32]; bv_omega) hpm $$ Hc HR [Hl] [H1] Hos HS HΦ
    · subst hv'; sl_simp; rw [hx32]; iexact Hl
    · subst hv'; sl_simp; rw [hx32]; iapply ptsN_mv (by bv_omega) $$ H1
  icases Hm with (%hm | Hm)
  · exact absurd (hm.trans ((hx3A 0 (by decide)).trans hx0).symm) hz
  rw [hv10]
  unfold mblock
  icases Hm with ⟨%hmb, Hsz, Hpad, Hm⟩
  ihave ⟨Ht, Hn4, Hm, Hz⟩ := str_blk $$ Hm
  have hx39 : x3 9 = BitVec.ofNat 64 (csA.length + csB.length) := by rw [hc3 9 (by decide)]; exact hv9
  have hx318 : x3 18 = x1 10 := by rw [hc3 18 (by decide)]; exact hv18
  have hx319 : x3 19 = x2 10 := by rw [hc3 19 (by decide)]; exact hv19
  have hx320 : x3 20 = (BitVec.ofNat 32 csA.length).signExtend 64 := by rw [hc3 20 (by decide)]; exact hv20
  have hx321 : x3 21 = (BitVec.ofNat 32 csB.length).signExtend 64 := by rw [hc3 21 (by decide)]; exact hv21
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave Hz := ptsN_mv (b := x3 10 + x3 9 + 8#64) (by rw [hx39]; bv_omega) $$ Hz
  sl_step Hc
  ihave HlA2 := ptsN_mv (b := x3 18 + 4#64) (by rw [hx318]) $$ HlA
  sl_step Hc
  ihave HlA := ptsN_mv (b := x1 10 + 4#64) (by rw [hx318]) $$ HlA2
  have hx30 : x3 0 = 0 := (hx3A 0 (by decide)).trans hx0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  ihave ⟨HsA, HzA⟩ := (bytesQ_append csA [0] _).1 $$ HbA
  ihave Hm := (show bytesAt (x3 10 + 8#64) rwPerm (List.replicate (csA.length + csB.length) 0) ⊢
    bytesAt (x3 10 + 8#64) rwPerm (List.replicate csA.length 0 ++ List.replicate csB.length 0) by
      rw [List.replicate_append_replicate]; try exact .rfl) $$ Hm
  ihave ⟨HdA, HdB⟩ := (bytesQ_append _ _ _).1 $$ Hm
  have M := memcpy_spec w f2 dqA rwPerm rwPerm rfl rfl rfl csA (List.replicate csA.length 0)
    (by simp) (by omega) (by subst hw; sl_simp; try (apply BitVec.eq_of_toNat_eq; simp; omega))
    (by subst hw; sl_simp; try exact hx30) Φ
  subst hw
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
  ihave HsA := bytesQ_mv (b := x3 18 + 8#64) (by rw [hx318]) $$ HsA
  iapply M $$ Hc HsA HdA
  iintro HsA HdA %x4 %hc4
  ihave HsA := bytesQ_mv (b := x1 10 + 8#64) (by rw [hx318]) $$ HsA
  rw [clobbers_eq hc4 (by decide)]
  simp only [List.foldl]
  sl_simp
  ihave HlB3 := ptsN_mv (b := x3 19 + 4#64) (by rw [hx319]) $$ HlB
  sl_step Hc
  ihave HlB := ptsN_mv (b := x2 10 + 4#64) (by rw [hx319]) $$ HlB3
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  ihave ⟨HsB, HzB⟩ := (bytesQ_append csB [0] _).1 $$ HbB
  have M := memcpy_spec w f2 dqB rwPerm rwPerm rfl rfl rfl csB (List.replicate csB.length 0)
    (by simp) (by omega) (by subst hw; sl_simp; try (apply BitVec.eq_of_toNat_eq; simp; omega))
    (by subst hw; sl_simp; try exact hx30) Φ
  subst hw
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
  ihave HsB := bytesQ_mv (b := x3 19 + 8#64) (by rw [hx319]) $$ HsB
  ihave HdB := bytesQ_mv (b := x3 10 + 8#64 + BitVec.setWidth 64 (BitVec.ofNat 32 csA.length))
    (by simp; apply BitVec.eq_of_toNat_eq; simp; omega) $$ HdB
  iapply M $$ Hc HsB HdB
  iintro HsB HdB %x5 %hc5
  ihave HsB := bytesQ_mv (b := x2 10 + 8#64) (by rw [hx319]) $$ HsB
  ihave HH := HretB $$ HtB HlB [HsB HzB] HH
  · iapply (bytesQ_append csB [0] _).2; iframe
  ihave HH := HretA $$ HtA HlA [HsA HzA] HH
  · iapply (bytesQ_append csA [0] _).2; iframe
  rw [clobbers_eq hc5 (by decide)]
  simp only [List.foldl]
  sl_simp
  -- the new string object
  have hval : BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (x3 20) + BitVec.extractLsb' 0 32 (x3 21))) =
      BitVec.ofNat 32 (csA ++ csB).length := by
    have : ∀ a b : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64
        (BitVec.extractLsb' 0 32 (a.signExtend 64) + BitVec.extractLsb' 0 32 (b.signExtend 64))) =
        a + b := by intro a b; bv_decide
    rw [hx320, hx321, this, List.length_append, BitVec.ofNat_add]
  ihave HdB := bytesQ_mv (b := x3 10 + 8#64 + BitVec.ofNat 64 csA.length)
    (by simp; apply BitVec.eq_of_toNat_eq; simp; omega) $$ HdB
  ihave Hm := (bytesQ_append csA csB _).2 $$ [HdA HdB]
  · iframe
  ihave Hz := (show ptsN (x3 10 + x3 9 + 8#64) (.own 1) rwPerm 1 0#8 ⊢
      bytesQ (x3 10 + 8#64 + BitVec.ofNat 64 (csA ++ csB).length) (.own 1) rwPerm [0] from by
    rw [ptsN_eq_bytes, hx39, show x3 10 + BitVec.ofNat 64 (csA.length + csB.length) + 8#64 =
      x3 10 + 8#64 + BitVec.ofNat 64 (csA ++ csB).length by simp; bv_omega]; exact .rfl) $$ Hz
  ihave Hm := (bytesQ_append (csA ++ csB) [0] _).2 $$ [Hm Hz]
  · iframe
  iapply wp_ptsN_user (n := 3) $$ Ht
  iintro %hu Ht
  have hp : (x3 10).toNat % 16 = 0 ∧ 16 ≤ (x3 10).toNat ∧ (x3 10).toNat < 2 ^ 38 := by
    refine ⟨hmb.1, hmb.2.1, ?_⟩
    simpa [UserAddr, Sys.userTop] using hu.1
  ihave Ht := (show ptsN (x3 10) (.own 1) rwPerm (3+1) 0#32 ⊢
    ptsN (x3 10) (.own 1) rwPerm 4 (Kind.str (csA ++ csB)).code from .rfl) $$ Ht
  sl_step Hc
  sl_step Hc
  sl_regs u hu'
  have GA := gc_add_spec (LS := []) (x := u) (f := f2) (Φ := Φ) (k := .str (csA ++ csB)) trivial
    (by subst hu'; sl_simp; try exact hx30) (by subst hu'; sl_simp; try exact (hx3A 3 (by decide)).trans hgp)
    (by subst hu'; sl_simp; exact hp)
  subst hu'
  try simp (disch := decide) only [updX_same, updX_ne] at GA
  iapply GA $$ Hc HH [Ht] [Hn4 Hm] [] [Hsz Hpad]
  · sl_simp; iexact Ht
  · simp only [objRest]
    sl_simp
    isplitr
    · ipureintro; simp only [List.length_append, maxStrLen]; omega
    isplitl [Hn4]
    · rw [hval]; iexact Hn4
    · iexact Hm
  · simp only [objBody]; iempintro
  · simp only [newBlk, Kind.bsz]; sl_simp; simp only [List.length_append]; iframe
  iintro %y' %hcy HH #Ho
  rw [clobbers_eq hcy (by decide)]
  simp only [callerSaved, List.foldl]
  sl_simp
  -- restore `s2`-`s5` and return the tagged pointer
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs r hr
  have hrA : Clobbers x r (1 :: 2 :: 8 :: 9 :: callerSaved) := by
    have h : Clobbers x r (18 :: 19 :: 20 :: 21 :: 1 :: 2 :: 8 :: 9 :: callerSaved) := by
      subst hr; eclobu hx3A
    refine clob_fix (clob_fix (clob_fix (clob_fix h ?_) ?_) ?_) ?_ <;> subst hr <;> sl_simp <;>
      exact hyA _ (by decide)
  iapply bo_ret hx0 hgp hsp hsl (y := r) ⟨hrA, by subst hr; sl_simp; exact hx32⟩
    ((hg.trans (FAgS.fkeep hf1)).trans (FAgS.fkeep hf2)) (P := fun _ => True) trivial $$ Hc []
  · rw [show r 10 = objTag ||| x3 10 by
      subst hr; sl_simp; rw [BitVec.or_comm]; first | rfl | (unfold objTag; decide)]
    iapply objAt_valOk $$ Ho
  isplitl [HU H1 HS1 HS2 HS3 HS4 H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexists _; iexact H1
    isplitl [HS1 HS2 HS3 HS4]
    · isplitl [HS1]; · iexists _; iexact HS1
      isplitl [HS2]; · iexists _; iexact HS2
      isplitl [HS3]; · iexists _; iexact HS3
      iexists _; iexact HS4
    iframe H7 H8 H9
  isplitl [Hlo Hl H6]
  · iapply (bo_ts x nj hsl).2
    iframe Hlo
    iapply (slots_split_top 6 (by omega) (k := tsW nj) (a := x 2 - 80 - BitVec.ofNat 64 (8 * tsW nj))
      (b := x 2 - 80 - 48) (by unfold boW t32W tnW at hsl; bv_omega)).2
    isplitl [Hl]
    · iapply slots_mv (by rw [hu2]) $$ Hl
    · iapply slots_mv (by rw [hv2]) $$ H6
  isplitl [Hos HS He HA HH Hbn Hd Hsd]
  · iapply rtWorld_open.2; iexists os; iframe
  iframe HJ K

end bo

end JuicySteak.Sep
