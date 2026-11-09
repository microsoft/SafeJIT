/-
`rt_binop`'s equality handlers.
-/
import JuicySteak.Sep.BinopF
import JuicySteak.Sep.Eq

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

omit HG in
theorem slots_mvk {a b : Addr} {k k' : Nat} (h : a = b) (hk : k = k') : slots a k ⊢ slots b k' := by
  subst h hk; exact .rfl

omit HG in
theorem slots_split_top {a b : Addr} {k : Nat} (j : Nat) (hj : j ≤ k)
    (hb : b = a + BitVec.ofNat 64 (8 * (k - j))) : slots a k ⊣⊢ slots a (k - j) ∗ slots b j := by
  have h := slots_split (a := a) (b := b) (k - j) j hb
  rwa [Nat.sub_add_cancel hj] at h

omit G HG in
theorem addr_split96 (x2 : BitVec 64) (t : Nat) (ht : 2 ≤ t) (hsl : 8 * (t + 10) ≤ x2.toNat) :
    x2 - 80 - 16 = x2 - BitVec.ofNat 64 (8 * (t + 10)) + BitVec.ofNat 64 (8 * (t - 2)) := by
  bv_omega

theorem special_valOk {v : BitVec 64} (h : IsSpecial v) : ⊢ valOk v := by
  unfold valOk; iright; ileft; ipureintro; exact h

set_option hygiene false in
/-- At `400094c0` (possibly after one `j`): close via `bo_ret` with a boolean in `a0`. -/
macro "bo_bfin" : tactic => `(tactic| (
  sl_regs v hv
  iapply bo_ret hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩ hgK
    (P := isBoolV) (by subst hv; sl_simp
                       rcases hb1 with hb1 | hb1 <;> simp only [hb1, hx10] <;> unfold isBoolV <;> decide) $$ Hc []
  · iapply special_valOk; subst hv; sl_simp
    rcases hb1 with hb1 | hb1 <;> simp only [hb1, hx10] <;> unfold IsSpecial ptrMask <;> decide
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    iframe HS H7 H8 H9
  iframe Hl HW HJ K))

set_option hygiene false in
/-- `loose_eq(a, b)` at `jal`, then return the (possibly negated) boolean. -/
macro "bo_leq" : tactic => `(tactic| (
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; exact (hcA 0 (by decide)).trans hx0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hcA 3 (by decide)).trans hgp
  have hz2 : z 2 = x 2 - 80 := by subst hz; sl_simp; exact hc2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hz11 : z 11 = x 12 := by subst hz; sl_simp; exact h12
  have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu hcA
  iapply loose_eq_spec (x := z) (pm := pm) hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold boW at hsl; unfold leW; unfold t32W at hsl; bv_omega) hnj
    $$ HC HΦ [] [] [Hl] HW HJ [HU H1 HS H7 H8 H9 K]
  · rw [hz10]; iexact Ha
  · rw [hz11]; iexact Hb
  · iapply slots_mvk (a := x 2 - BitVec.ofNat 64 (8 * boW nj)) (k := t32W nj)
      (by rw [hz2]; unfold boW leW at *; unfold t32W at *; bv_omega) (by unfold leW t32W; rfl) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1, hb1⟩ Hl HW HJ
  sl_ret hz
  ihave Hl := slots_mvk (a := z 2 - BitVec.ofNat 64 (8 * leW nj)) (k := leW nj)
    (b := x 2 - BitVec.ofNat 64 (8 * boW nj)) (k' := t32W nj)
    (by rw [hz2]; unfold boW leW at *; unfold t32W at *; bv_omega) (by unfold leW t32W; rfl) $$ Hl
  clear hcA hc2 hgK
  have hcA : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hc2 : x1 2 = x 2 - 80 := by rw [hc1 2 (by decide)]; exact hz2
  have hgK : FKeep f f1 := hg.trans hf1.fkeep
  have hx10 : x1 0 = 0 := (hcA 0 (by decide)).trans hx0))

set_option hygiene false in
/-- `strict_eq(a, b)` at `jal`, then return the (possibly negated) boolean. -/
macro "bo_seq" : tactic => `(tactic| (
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; exact (hcA 0 (by decide)).trans hx0
  have hz2 : z 2 = x 2 - 80 := by subst hz; sl_simp; exact hc2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hz11 : z 11 = x 12 := by subst hz; sl_simp; exact h12
  have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu hcA
  ihave ⟨Hl, Hs⟩ := (show slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj - 2) ∗ slots (z 2 - 16) 2 from by
      refine (slots_split_top 2 (by unfold t32W; omega) ?_).1
      rw [hz2]; exact addr_split96 _ _ (by unfold t32W; omega) hsl) $$ Hl
  have := boW_ge nj
  iapply strict_eq_spec (x := z) (pm := pm) hz0 (by rw [hz2]; bv_omega) (by rw [hz2]; bv_omega)
    $$ HC [] [] Hs [HU H1 HS H7 H8 H9 K Hl HW HJ]
  · rw [hz10]; iexact Ha
  · rw [hz11]; iexact Hb
  iintro %x1 %f1 %⟨hc1, hf1, hb1⟩ Hs
  sl_ret hz
  ihave Hl := (show slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj - 2) ∗ slots (z 2 - 16) 2 ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) from by
      refine (slots_split_top 2 (by unfold t32W; omega) ?_).2
      rw [hz2]; exact addr_split96 _ _ (by unfold t32W; omega) hsl) $$ [Hl Hs]
  · iframe
  clear hcA hc2 hgK
  have hcA : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hc2 : x1 2 = x 2 - 80 := by rw [hc1 2 (by decide)]; exact hz2
  have hgK : FKeep f f1 := hg.trans hf1.fkeep
  have hx10 : x1 0 = 0 := (hcA 0 (by decide)).trans hx0))

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 16000000 in
/-- `==`, `!=`, `===`, `!==`. -/
theorem bo_eq {y g : Nat → BitVec 64} {pc : Addr} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h10 : y 10 = x 11) (h12 : y 12 = x 12)
    (hpc : pc = &rt_binop+0xc0#64 ∨ pc = &rt_binop+0x37c#64 ∨ pc = &rt_binop+0x398#64 ∨ pc = &rt_binop+0x2e8#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ isBoolV -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hc2 := hy.2
  have hcA := hy.1
  have hgK := hg
  rcases hpc with rfl | rfl | rfl | rfl
  · bo_leq; iterate 3 sl_step Hc
    bo_bfin
  · bo_leq; iterate 5 sl_step Hc
    bo_bfin
  · bo_seq; iterate 4 sl_step Hc
    bo_bfin
  · bo_seq; iterate 5 sl_step Hc
    bo_bfin

end bo

end JuicySteak.Sep
