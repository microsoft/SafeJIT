/-
`rt_binop`'s numeric handlers.
-/
import JuicySteak.Sep.BinopF

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- Split `rt_binop`'s callee area into 4 low words and `to_number`'s stack. -/
theorem bo_lo (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * boW nj ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) ⊣⊢
      slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) 4 ∗
      slots (x 2 - 80 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) := by
  have := tsW_ge nj
  rw [show t32W nj = 4 + tnW nj by unfold t32W; omega]
  exact slots_split 4 (tnW nj) (by unfold boW t32W tnW at hsl ⊢; bv_omega)

set_option hygiene false in
/-- `fsd fs0; a0 = to_number(a); fs0 = fa0; a0 = to_number(b)`, ending after the second call. -/
macro "bo_tn2" : tactic => `(tactic| (
  sl_step Hc with H1
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact hy3
  have hz2 : z 2 = x 2 - 80 := by subst hz; sl_simp; exact hy2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hz9 : z 9 = x 12 := by subst hz; sl_simp; exact h9
  have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu hyA
  iapply to_number_spec (x := z) (pm := pm) hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold boW t32W at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [HU H1 HS H7 H8 H9 Hlo K]
  · rw [hz10]; iexact Ha
  · iapply slots_mv (by rw [hz2]) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
  sl_ret hz
  have hx1A : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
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
  have huA : Clobbers x u (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hu; eclobu hx1A
  iapply to_number_spec (x := u) (pm := pm) hu0 hu3 (by rw [hu2]; bv_omega)
    (by rw [hu2]; unfold boW t32W at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [HU H1 HS H7 H8 H9 Hlo K]
  · rw [hu10]; iexact Hb
  · iapply slots_mv (by rw [hu2, hz2]) $$ Hl
  iintro %x2 %f2 %⟨hc2, hf2⟩ Hl HW HJ
  sl_ret hu
  have hx2A : Clobbers x x2 (1 :: 2 :: 8 :: 9 :: callerSaved) := huA.trans (hc2.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hx22 : x2 2 = x 2 - 80 := by rw [hc2 2 (by decide)]; exact hu2))

set_option hygiene false in
/-- At `400094f0` with registers `v` (from `hvA`), close via `bo_num`. -/
macro "bo_tn_fin" hvA:ident hv2:ident : tactic => `(tactic| (
  sl_regs v hv
  sl_fregs gv hgv
  have hfk : FKeep f gv := by
    subst hgv; intro r hr
    by_cases h8 : r = 8
    · subst h8; simp [updF]; exact hg 8 (by omega)
    · have e1 := hf1 r (by omega) (by omega) (by omega)
      have e2 := hf2 r (by omega) (by omega) (by omega)
      have n10 : r ≠ 10 := by omega
      have n11 : r ≠ 11 := by omega
      simp [updF, h8, n10, n11] at e1 e2 ⊢
      rw [e2, e1]; exact hg r hr
  iapply bo_num hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu $hvA, by subst hv; sl_simp; exact $hv2⟩ hfk $$ HC
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexists _; iexact H1
    iframe HS H7 H8 H9
  iframe HW HJ K
  iapply (bo_lo x nj hsl).2
  iframe Hlo
  iapply slots_mv (by rw [hu2]) $$ Hl))

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 16000000 in
/-- `+` (numbers), `-`, `*`, `/`: `mk_number(to_number(a) op to_number(b))`. -/
theorem bo_arith {y g : Nat → BitVec 64} {pc : Addr} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11)
    (hpc : pc = &rt_binop+0x31c#64 ∨ pc = &rt_binop+0x33c#64 ∨ pc = &rt_binop+0x35c#64 ∨ pc = &rt_binop+0xe8#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨HU, ⟨%w1, H1⟩, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hyA 3 (by decide)).trans hgp
  have := tsW_ge nj
  ihave ⟨Hlo, Hl⟩ := (bo_lo x nj hsl).1 $$ Hl
  rcases hpc with rfl | rfl | rfl | rfl
  · bo_tn2
    sl_step Hc
    sl_step Hc with H1
    sl_step Hc
    bo_tn_fin hx2A hx22
  · bo_tn2
    sl_step Hc
    sl_step Hc with H1
    sl_step Hc
    bo_tn_fin hx2A hx22
  · bo_tn2
    sl_step Hc
    sl_step Hc with H1
    sl_step Hc
    bo_tn_fin hx2A hx22
  · bo_tn2
    sl_step Hc
    sl_step Hc with H1
    bo_tn_fin hx2A hx22

set_option maxHeartbeats 16000000 in
/-- `%`: `mk_number(fmod(to_number(a), to_number(b)))`. -/
theorem bo_mod {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_binop+0x118#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨HU, ⟨%w1, H1⟩, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave #HN := rtCtx_num $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hyA 3 (by decide)).trans hgp
  have := tsW_ge nj
  ihave ⟨Hlo, Hl⟩ := (bo_lo x nj hsl).1 $$ Hl
  bo_tn2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by subst hw; sl_simp; exact (hx2A 0 (by decide)).trans hx0
  have hw3 : w 3 = gpAddr := by subst hw; sl_simp; exact (hx2A 3 (by decide)).trans hgp
  have hw2 : w 2 = x 2 - 80 := by subst hw; sl_simp; exact hx22
  have hwA : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hw; eclobu hx2A
  iapply fmod_spec w _ Φ hw0 hw3 $$ Hc [] [HU H1 HS H7 H8 H9 Hlo Hl HW HJ K]
  · unfold roWord; iapply numRo_at &sdata+0x30#64 (by simp) $$ HN
  unfold mathK
  iintro %x3 %r3 %hc3
  sl_ret hw
  have hx3A : Clobbers x x3 (1 :: 2 :: 8 :: 9 :: callerSaved) := hwA.trans (hc3.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (math_sub j hj)))))
  have hx32 : x3 2 = x 2 - 80 := by rw [hc3 2 (by decide)]; exact hw2
  sl_step Hc with H1
  sl_step Hc
  bo_tn_fin hx3A hx32

end bo

end JuicySteak.Sep
