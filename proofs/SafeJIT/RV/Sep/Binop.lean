/-
`rt_binop` and its helper `to_int32` in separation logic.
-/
import SafeJIT.RV.Sep.Intf.Binop
import SafeJIT.RV.Sep.Intf.ToNum

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.fmod_spec.Stmt]
variable [Holds SafeJIT.Sep.to_number_spec.Stmt]
variable [Holds SafeJIT.Sep.trunc_spec.Stmt]
variable [HG : HeapGS]

omit G in
theorem FAgS.fag4 {f g : Nat → BitVec 64} (h : FAgS f g) : FAg4 f g := fun r a _ c d => h r a c d

/-! ## `to_int32.part.0` (`4000907c`) -/

set_option maxHeartbeats 8000000 in
spec_holds to_int32_spec := by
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
  sl_step Hc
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
  iintro %x1 %f1 %⟨hc1, hf1, _, -⟩ Hl HW HJ
  rw [show z 1 &&& 18446744073709551614#64 = &to_int32+0xc#64 by subst hz; sl_simp; try rfl]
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
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    t32_fin hx1A (FAgS.fag4 hf1)
  ihave ⟨%wa, #Hna⟩ := numRo_at &sdata+0x40#64 (by simp) $$ HN
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hna
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h2
  rotate_left
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    t32_fin hx1A (by fag4_tac hf1)
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have hu0 : u 0 = 0 := by subst hu; sl_simp; exact (hx1A 0 (by decide)).trans hx0
  have hu2 : u 2 = x 2 - 32 := by subst hu; sl_simp; exact hx12
  have huA : Clobbers x u (1 :: 2 :: callerSaved) := by subst hu; eclobu hx1A
  iapply trunc_spec u _ Φ hu0 $$ Hc [H0 H1 H2 H3 Hl HW HJ K]
  unfold mathK
  iintro %x2 %r2 %hc2
  rw [show u 1 &&& 18446744073709551614#64 = &to_int32+0x44#64 by subst hu; sl_simp; try rfl]
  have hx2A : Clobbers x x2 (1 :: 2 :: callerSaved) := huA.trans (hc2.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (math_sub j hj)))
  have hx22 : x2 2 = x 2 - 32 := by rw [hc2 2 (by decide)]; exact hu2
  have hx23 : x2 3 = gpAddr := (hx2A 3 (by decide)).trans hgp
  ihave ⟨%wb, #Hnb⟩ := numRo_at &sdata+0x48#64 (by simp) $$ HN
  sl_step Hc with Hnb
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have hv0 : v 0 = 0 := by subst hv; sl_simp; exact (hx2A 0 (by decide)).trans hx0
  have hv3 : v 3 = gpAddr := by subst hv; sl_simp; exact (hx2A 3 (by decide)).trans hgp
  have hv2 : v 2 = x 2 - 32 := by subst hv; sl_simp; exact hx22
  have hvA : Clobbers x v (1 :: 2 :: callerSaved) := by subst hv; eclobu hx2A
  iapply fmod_spec v _ Φ hv0 hv3 $$ Hc [] [H0 H1 H2 H3 Hl HW HJ K]
  · unfold roWord; iapply numRo_at &sdata+0x30#64 (by simp) $$ HN
  unfold mathK
  iintro %x3 %r3 %hc3
  rw [show v 1 &&& 18446744073709551614#64 = &to_int32+0x50#64 by subst hv; sl_simp; try rfl]
  have hx3A : Clobbers x x3 (1 :: 2 :: callerSaved) := hvA.trans (hc3.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (math_sub j hj)))
  have hx32 : x3 2 = x 2 - 32 := by rw [hc3 2 (by decide)]; exact hv2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h3
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    t32_fin hx3A (by fag4_tac hf1)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  t32_fin hx3A (by fag4_tac hf1)

end SafeJIT.Sep
