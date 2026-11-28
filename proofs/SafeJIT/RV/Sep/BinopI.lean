/-
`rt_binop`'s `int32` handlers.
-/
import SafeJIT.RV.Sep.Intf.BinopI
import SafeJIT.RV.Sep.Intf.BinopF

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.bo_int.Stmt]
variable [Holds SafeJIT.Sep.bo_num.Stmt]
variable [Holds SafeJIT.Sep.to_int32_spec.Stmt]
variable [HG : HeapGS]

set_option hygiene false in
/-- Continue in `bo_i2` at `pc`. -/
macro "bo_to2" pc:term:max o:term:max hk:tacticSeq : tactic => `(tactic| (
  sl_regs v hv
  ihave K := boK_mono (Q := fun r => Bc.IsInt (x 12) → ioQ $o (v 8) (x 12) r) (by $hk) $$ K
  iapply bo_i2 hx0 hgp hsp hsl (y := v) (pc := $pc) (o := $o) hnj ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩
    hgK (by subst hv; sl_simp; first | exact h9 | exact hc9) (by simp) $$ HC HΦ Hb
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    iframe HS H7 H8 H9
  iframe Hl HW HJ K))

set_option hygiene false in
macro "bo_iopp" pc:term:max o:term:max : tactic => `(tactic| (
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases h1
  · bo_to2 $pc $o (intro r hq ha hb w hw; refine hq hb w ?_; rw [← hw]; congr 1; subst hv; sl_simp; rw [h11]; unfold Bc.lo32; bv_decide)
  bo_t32 (x 11) Ha
  sl_step Hc
  bo_to2 $pc $o (intro r _ ha; exfalso; unfold Bc.IsInt at ha; rw [h11] at h1; exact h1 ha)))

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 16000000 in
/-- The second halves of `&`, `|`, `^`, `>>`, `<<`: `to_int32(b)`, then the operation. -/
theorem bo_i2 {y g : Nat → BitVec 64} {pc : Addr} {o : Nat} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12)
    (hpc : (pc = &rt_binop+0x15c#64 ∧ o = 13) ∨ (pc = &rt_binop+0x1c0#64 ∧ o = 14) ∨ (pc = &rt_binop+0x200#64 ∧ o = 15) ∨
      (pc = &rt_binop+0x240#64 ∧ o = 17) ∨ (pc = &rt_binop+0x280#64 ∧ o = 16)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 12) -∗
      boM x f nj Φ (fun r => Bc.IsInt (x 12) → ioQ o (y 8) (x 12) r) -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hc2 := hy.2
  have hcA := hy.1
  have hgK := hg
  have hg0 := hg
  rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · bo_i2p 13
  · bo_i2p 14
  · bo_i2p 15
  · bo_i2p 17
  · sl_step Hc
    bo_i2p 16

set_option maxHeartbeats 16000000 in

spec_holds bo_iop := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hc2 := hy.2
  have hcA := hy.1
  have hgK := hg
  have hg0 := hg
  rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · bo_iopp &rt_binop+0x15c#64 13
  · bo_iopp &rt_binop+0x1c0#64 14
  · bo_iopp &rt_binop+0x200#64 15
  · bo_iopp &rt_binop+0x240#64 17
  · bo_iopp &rt_binop+0x280#64 16

set_option maxHeartbeats 16000000 in
/-- The second half of `>>>`. -/
theorem bo_ushr2 {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : Bc.IsInt (x 11) → Bc.lo32 (y 10) = Bc.lo32 (x 11)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 12) -∗ boM x f nj Φ (arQ 18 (x 11) (x 12)) -∗
      WP (AExpr.run ⟨&rt_binop+0x2bc#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hc2 := hy.2
  have hcA := hy.1
  have hgK := hg
  have hg0 := hg
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases h1
  · sl_step Hc; sl_step Hc; sl_step Hc
    bo_nfin (arQ 18 (x 11) (x 12))
      intro r hM hF m n hm hn h18 w hw hi
      obtain ⟨ha, hb⟩ := h18 rfl
      rw [hm.int ha, hn.int hb] at hw
      refine (hM hF w hi ?_).1
      have e := h10 ha
      rw [Bc.arith_18 hw, BitVec.ofInt_toInt, BitVec.ofInt_toInt, ← hF.cvtU]
      subst hgv hv; simp only [updF, if_true]; sl_simp
      rw [← h9, ← e]
      congr 2; unfold Bc.lo32; bv_decide
  sl_step Hc
  bo_t32 (x 12) Hb
  sl_step Hc; sl_step Hc; sl_step Hc
  bo_nfin (arQ 18 (x 11) (x 12))
    intro r _ _ _ _ _ _ h18
    have hb := (h18 rfl).2
    exfalso; unfold Bc.IsInt at hb; rw [h9] at h1; bv_decide

set_option maxHeartbeats 16000000 in

spec_holds bo_ushr := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hc2 := hy.2
  have hcA := hy.1
  have hgK := hg
  have hg0 := hg
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases h1
  · sl_step Hc; sl_step Hc
    sl_regs v hv
    iapply bo_ushr2 hx0 hgp hsp hsl (y := v) hnj ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩
      hgK (by subst hv; sl_simp; exact h9) (fun _ => by subst hv; sl_simp; rw [h11]; unfold Bc.lo32; bv_decide)
      $$ HC HΦ Hb
    isplitl [HU H1 HS H7 H8 H9]
    · isplitl [HU]; · iexact HU
      isplitl [H1]; · iexact H1
      iframe HS H7 H8 H9
    iframe Hl HW HJ K
  bo_t32 (x 11) Ha
  sl_regs v hv
  iapply bo_ushr2 hx0 hgp hsp hsl (y := v) hnj ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩
    hgK (by subst hv; sl_simp; exact hc9)
    (fun ha => by exfalso; unfold Bc.IsInt at ha; rw [h11] at h1; bv_decide) $$ HC HΦ Hb
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    iframe HS H7 H8 H9
  iframe Hl HW HJ K

end bo

end SafeJIT.Sep
