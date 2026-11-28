import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.BinopF

/-! The interface of `SafeJIT.Sep.BinopA`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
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
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact hy3
  have hz2 : z 2 = x 2 - 80 := by subst hz; sl_simp; exact hy2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h10
  have hz9 : z 9 = x 12 := by subst hz; sl_simp; exact h9
  have hz8 : z 8 = y 8 := by subst hz; sl_simp
  have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu hyA
  iapply to_number_spec (x := z) (pm := pm) hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold boW t32W at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [HU H1 HS H7 H8 H9 Hlo K]
  · rw [hz10]; iexact Ha
  · iapply slots_mv (by rw [hz2]) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1, hn1, hd1⟩ Hl HW HJ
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
  have hu8 : u 8 = x1 8 := by subst hu; sl_simp
  have huA : Clobbers x u (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hu; eclobu hx1A
  iapply to_number_spec (x := u) (pm := pm) hu0 hu3 (by rw [hu2]; bv_omega)
    (by rw [hu2]; unfold boW t32W at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [HU H1 HS H7 H8 H9 Hlo K]
  · rw [hu10]; iexact Hb
  · iapply slots_mv (by rw [hu2, hz2]) $$ Hl
  iintro %x2 %f2 %⟨hc2, hf2, hn2, hd2⟩ Hl HW HJ
  sl_ret hu
  have hx2A : Clobbers x x2 (1 :: 2 :: 8 :: 9 :: callerSaved) := huA.trans (hc2.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hx22 : x2 2 = x 2 - 80 := by rw [hc2 2 (by decide)]; exact hu2
  have hx28 : x2 8 = y 8 := by rw [hc2 8 (by decide), hu8, hc1 8 (by decide), hz8]))
set_option hygiene false in
/-- At `400094f0` with registers `v` (from `hvA`), close via `bo_num`. -/
macro "bo_tn_fin" hvA:ident hv2:ident P:term:max tac:tacticSeq : tactic => `(tactic| (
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
  iapply bo_num hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu $hvA, by subst hv; sl_simp; exact $hv2⟩ hfk (P := $P) (by $tac) $$ HC
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexists _; iexact H1
    iframe HS H7 H8 H9
  iframe HW HJ K
  iapply (bo_lo x nj hsl).2
  iframe Hlo
  iapply slots_mv (by rw [hu2]) $$ Hl))
/-- The result `r` of the arithmetic operator `o` on the integer numbers `a` and `b` (int32s for `>>>`)
is the number `arith` (given the floating-point facts). -/
def arQ (o : Nat) (a b r : BitVec 64) : Prop :=
  Bc.FpExact → ∀ m n, Bc.NumOf a m → Bc.NumOf b n → (o = 18 → Bc.IsInt a ∧ Bc.IsInt b) →
    ∀ v, Bc.arith o m n = some v → Bc.Exact53 v → Bc.NumIs r v

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

/-- `+` (numbers), `-`, `*`, `/`: `mk_number(to_number(a) op to_number(b))`. -/
spec_theorem bo_arith {y g : Nat → BitVec 64} {pc : Addr} {o : Nat} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11)
    (hpc : (pc = &rt_binop+0x31c#64 ∧ o = 8) ∨ (pc = &rt_binop+0x33c#64 ∧ o = 9) ∨
      (pc = &rt_binop+0x35c#64 ∧ o = 10) ∨ (pc = &rt_binop+0xe8#64 ∧ o = 11)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ (arQ o (x 11) (x 12)) -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }}

/-- `%`: `mk_number(fmod(to_number(a), to_number(b)))`. -/
spec_theorem bo_mod {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_binop+0x118#64, y, g⟩) {{ Φ }}

end bo

end SafeJIT.Sep
