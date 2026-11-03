/-
`rt_binop` and its helper `to_int32` in separation logic.
-/
import JuicySteak.Sep.Eq
import JuicySteak.Sep.Math

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- Float registers agree except the argument/scratch registers `fa0`, `fa1`, `fa4`, `fa5`. -/
def FAg4 (f g : Nat → BitVec 64) : Prop := ∀ r, r ≠ 10 → r ≠ 11 → r ≠ 14 → r ≠ 15 → g r = f r

omit G in
theorem FAgS.fag4 {f g : Nat → BitVec 64} (h : FAgS f g) : FAg4 f g := fun r a _ c d => h r a c d

omit G in
theorem math_sub : ∀ j, j ∈ mathRegs → j ∈ callerSaved := by
  intro j hj
  simp only [mathRegs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `FAg4 f g` for a float file `g` that only differs from `g₀` (with `FAgS f g₀`)
in scratch registers and in `fs0`, which holds `g₀ 8` again. -/
macro "fag4_tac" hf:ident : tactic => `(tactic| (
  intro r a b c d
  by_cases h8 : r = 8
  · subst h8; simp [updF]; exact $hf 8 (by decide) (by decide) (by decide)
  · simp [updF, a, b, c, d, h8]; try exact $hf r a c d))

/-! ## `to_int32.part.0` (`4000907c`) -/

/-- `to_int32`'s stack: its 4-word frame above `to_number`'s. -/
def t32W (nj : Nat) : Nat := tnW nj + 4

/-- The continuation of `to_int32`: some `int32` in `a0`. -/
abbrev t32K (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAg4 f f'⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (t32W nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

set_option hygiene false in
/-- Return from `to_int32`'s frame (after `ld ra`): close the frame and apply `K`. -/
macro "t32_fin" hxA:ident hf:term : tactic => `(tactic| (
  sl_regs w hw
  iapply K $$ %w %_ [] [H0 H1 H2 H3 Hl] HW HJ
  · ipureintro
    exact ⟨by subst hw; restore_clob $hxA, $hf⟩
  iapply (show slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (tnW nj) ∗ slots (x 2 - 32) 4 ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (t32W nj) from
    (slots_split (tnW nj) 4 (by unfold t32W tnW at hsl ⊢; bv_omega)).2)
  isplitl [Hl]; · iapply slots_mv (by unfold t32W; bv_omega) $$ Hl
  iapply slots_succ.2; isplitl [H0]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  simp only [slots]; iempintro))

set_option maxHeartbeats 8000000 in
theorem to_int32_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {nj : Nat} (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * t32W nj ≤ (x 2).toNat) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (t32W nj) -∗ rtWorld -∗ joinSt nj -∗ t32K x f nj Φ -∗
      WP (AExpr.run ⟨0x4000907c#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hv Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave #HN := rtCtx_num $$ HC
  have hW' := tsW_le nj
  ihave ⟨Hl, Hs⟩ := (show slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (t32W nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (tnW nj) ∗ slots (x 2 - 32) 4 from
    (slots_split (tnW nj) 4 (by unfold t32W tnW at hsl ⊢; bv_omega)).1) $$ Hl
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc with H3
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hx0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact hgp
  have hz2 : z 2 = x 2 - 32 := by subst hz; sl_simp; bv_omega
  have hz10 : z 10 = x 10 := by subst hz; sl_simp
  have hzA : Clobbers x z (1 :: 2 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
  iapply to_number_spec (x := z) (f := f) (pm := pm) hz0 hz3 (by rw [hz2]; unfold t32W at hsl; bv_omega)
    (by rw [hz2]; unfold t32W at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [H0 H1 H2 H3 K]
  · rw [hz10]; iexact Hv
  · iapply slots_mv (by rw [hz2]; unfold t32W; bv_omega) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
  rw [show z 1 &&& 18446744073709551614#64 = 0x40009088#64 by subst hz; sl_simp; try rfl]
  ihave Hl := (show slots (z 2 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (tnW nj) from slots_mv (by rw [hz2]; unfold t32W; bv_omega))
    $$ Hl
  have hx1A : Clobbers x x1 (1 :: 2 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
  have hx12 : x1 2 = x 2 - 32 := by rw [hc1 2 (by decide)]; exact hz2
  have hx13 : x1 3 = gpAddr := (hx1A 3 (by decide)).trans hgp
  sl_step Hc
  sl_step Hc
  sl_cases h1
  · sl_step Hc with H3
    sl_step Hc
    sl_step Hc
    sl_step Hc
    t32_fin hx1A (FAgS.fag4 hf1)
  ihave ⟨%wa, #Hna⟩ := numRo_at 0x4001e2a8#64 (by simp) $$ HN
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hna
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h2
  rotate_left
  · sl_step Hc with H3
    sl_step Hc
    sl_step Hc
    sl_step Hc
    t32_fin hx1A (by fag4_tac hf1)
  sl_step Hc with H1
  sl_step Hc
  sl_regs u hu
  have hu0 : u 0 = 0 := by subst hu; sl_simp; exact (hx1A 0 (by decide)).trans hx0
  have hu2 : u 2 = x 2 - 32 := by subst hu; sl_simp; exact hx12
  have huA : Clobbers x u (1 :: 2 :: callerSaved) := by subst hu; eclobu hx1A
  iapply trunc_spec u _ Φ hu0 $$ Hc [H0 H1 H2 H3 Hl HW HJ K]
  unfold mathK
  iintro %x2 %r2 %hc2
  rw [show u 1 &&& 18446744073709551614#64 = 0x400090c0#64 by subst hu; sl_simp; try rfl]
  have hx2A : Clobbers x x2 (1 :: 2 :: callerSaved) := huA.trans (hc2.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (math_sub j hj)))
  have hx22 : x2 2 = x 2 - 32 := by rw [hc2 2 (by decide)]; exact hu2
  have hx23 : x2 3 = gpAddr := (hx2A 3 (by decide)).trans hgp
  ihave ⟨%wb, #Hnb⟩ := numRo_at 0x4001e2b0#64 (by simp) $$ HN
  sl_step Hc with Hnb
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have hv0 : v 0 = 0 := by subst hv; sl_simp; exact (hx2A 0 (by decide)).trans hx0
  have hv3 : v 3 = gpAddr := by subst hv; sl_simp; exact (hx2A 3 (by decide)).trans hgp
  have hv2 : v 2 = x 2 - 32 := by subst hv; sl_simp; exact hx22
  have hvA : Clobbers x v (1 :: 2 :: callerSaved) := by subst hv; eclobu hx2A
  iapply fmod_spec v _ Φ hv0 hv3 $$ Hc [] [H0 H1 H2 H3 Hl HW HJ K]
  · unfold roWord; iapply numRo_at 0x4001e298#64 (by simp) $$ HN
  unfold mathK
  iintro %x3 %r3 %hc3
  rw [show v 1 &&& 18446744073709551614#64 = 0x400090cc#64 by subst hv; sl_simp; try rfl]
  have hx3A : Clobbers x x3 (1 :: 2 :: callerSaved) := hvA.trans (hc3.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (math_sub j hj)))
  have hx32 : x3 2 = x 2 - 32 := by rw [hc3 2 (by decide)]; exact hv2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h3
  · sl_step Hc
    sl_step Hc with H1
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with H3
    sl_step Hc
    sl_step Hc
    t32_fin hx3A (by fag4_tac hf1)
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  t32_fin hx3A (by fag4_tac hf1)

end JuicySteak.Sep
