/-
`rt_binop`'s `+` dispatch: string concatenation or numeric addition.
-/
import JuicySteak.Sep.BinopS
import JuicySteak.Sep.BinopC

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option hygiene false in
/-- Continue with `bo_cat`. -/
macro "bo_acat" : tactic => `(tactic| (
  sl_regs v hv
  iapply bo_cat hx0 hgp hsp hsl hnj ⟨by subst hv; eclobu hyA, by subst hv; sl_simp; exact hy2⟩ hg
    (by subst hv; sl_simp; exact h9) (by subst hv; sl_simp; exact h10) $$ HC HΦ Ha Hb Hm))

set_option hygiene false in
/-- Continue with `bo_arith`'s addition. -/
macro "bo_aar" : tactic => `(tactic| (
  sl_regs v hv
  iapply bo_arith hx0 hgp hsp hsl hnj ⟨by subst hv; eclobu hyA, by subst hv; sl_simp; exact hy2⟩ hg
    (by subst hv; sl_simp; exact h9) (by subst hv; sl_simp; exact h10) (.inl rfl) $$ HC HΦ Ha Hb Hm))

set_option hygiene false in
/-- Open `valOk (x 12)` knowing its tag is the object tag. -/
macro "bo_openb" : tactic => `(tactic| (
  ihave #Hb' := valOk_open _ $$ Hb
  icases Hb' with (%hn | %hs | ⟨%k', %ht', #Ho'⟩)
  · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
  · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
  ihave %hp' := objAt_pure $$ Ho'
  ihave ⟨%dq', Ht', HretB⟩ := boM_ty $$ Hm Ho'))

set_option maxHeartbeats 8000000 in
/-- `400096f0`: `+` concatenates if either side is a string, an array or an object, else adds numbers. -/
theorem bo_add {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11) (h11 : y 11 = x 11) (h12 : y 12 = x 12) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_binop+0x304#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hb Hm
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hm : ∀ v : BitVec 64, v &&& 18446744073709551615#64 >>> 16#6 = v &&& ptrMask := fun v => by
    unfold ptrMask; bv_decide
  have hm2 : ∀ v : BitVec 64, v <<< 16#6 >>> 16#6 = v &&& ptrMask := fun v => by
    unfold ptrMask; bv_decide
  iterate 4 sl_step Hc
  sl_cases hb1
  · try rw [h11] at hb1
    ihave #Ha' := valOk_open _ $$ Ha
    icases Ha' with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
    ihave %hp := objAt_pure $$ Ho
    ihave ⟨%dq, Ht, HretA⟩ := boM_ty $$ Hm Ho
    iterate 3 sl_step Hc
    rw [hm, h11]; sl_step Hc with Ht
    ihave Hm := HretA $$ Ht
    sl_step Hc
    sl_cases hb2
    · bo_acat
    sl_step Hc
    sl_step Hc
    sl_cases hb3
    · try rw [h12] at hb3
      try rw [h11] at hb3
      bo_openb
      sl_step Hc
      rw [hm, h9]; sl_step Hc with Ht'
      ihave Hm := HretB $$ Ht'
      sl_step Hc
      sl_step Hc
      sl_cases hb4
      · bo_acat
      sl_step Hc
      sl_cases hb5
      · bo_acat
      sl_step Hc
      sl_step Hc
      sl_cases hb6
      · sl_step Hc
        sl_step Hc
        sl_cases hb7
        · bo_aar
        sl_step Hc
        bo_acat
      sl_step Hc
      bo_acat
    sl_step Hc
    sl_step Hc
    sl_cases hb5
    · bo_acat
    sl_step Hc
    sl_step Hc
    sl_cases hb6
    · bo_aar
    bo_acat
  sl_step Hc
  sl_step Hc
  sl_cases hb3
  · try rw [h12] at hb3
    bo_openb
    sl_step Hc
    sl_step Hc
    rw [hm2, h12]; sl_step Hc with Ht'
    ihave Hm := HretB $$ Ht'
    sl_step Hc
    sl_step Hc
    sl_cases hb4
    · bo_acat
    sl_step Hc
    sl_step Hc
    sl_cases hb5
    · bo_aar
    sl_step Hc
    bo_acat
  bo_aar

end bo

end JuicySteak.Sep
