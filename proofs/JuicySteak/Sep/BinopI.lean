/-
`rt_binop`'s `int32` handlers.
-/
import JuicySteak.Sep.BinopF

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

set_option hygiene false in
/-- Call `to_int32` on `a0 = v` (with `□ valOk v` in `Hv`), at registers named `z`;
continue with `x1`, `f1`, `hcA : Clobbers x x1 _`, `hc2 : x1 2 = x 2 - 80`, `hgK : FKeep f f1`. -/
macro "bo_t32" hv:term:max Hv:ident : tactic => `(tactic| (
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; exact (hcA 0 (by decide)).trans hx0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hcA 3 (by decide)).trans hgp
  have hz2 : z 2 = x 2 - 80 := by subst hz; sl_simp; exact hc2
  have hz10 : z 10 = $hv := by subst hz; sl_simp; first | assumption | (rw [hcA 9 (by decide)]; assumption)
  have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: callerSaved) := by subst hz; eclobu hcA
  have hz9 : z 9 = x 12 := by subst hz; sl_simp; first | assumption | (rw [hcA 9 (by decide)]; assumption)
  iapply to_int32_spec (x := z) (pm := pm) hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold boW at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [HU H1 HS H7 H8 H9 K]
  · rw [hz10]; iexact $Hv
  · iapply slots_mv (by rw [hz2]; unfold boW; bv_omega) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
  sl_ret hz
  ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * boW nj)) (by rw [hz2]; unfold boW; bv_omega) $$ Hl
  clear hcA hc2 hgK
  have hcA : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
  have hc2 : x1 2 = x 2 - 80 := by rw [hc1 2 (by decide)]; exact hz2
  have hc9 : x1 9 = x 12 := by rw [hc1 9 (by decide)]; exact hz9
  have hgK : FKeep f f1 := hg0.trans hf1.fkeep
  clear hz0 hz3 hz2 hz10 hzA hz9))

set_option hygiene false in
/-- Close at `40009568` (possibly after one `j`) via `bo_int`. -/
macro "bo_ifin" : tactic => `(tactic| (
  first
  | (sl_regs v hv
     iapply bo_int hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩ hgK $$ Hc
     isplitl [HU H1 HS H7 H8 H9]
     · isplitl [HU]; · iexact HU
       isplitl [H1]; · iexact H1
       iframe HS H7 H8 H9
     iframe Hl HW HJ K)
  | (sl_step Hc
     sl_regs v hv
     iapply bo_int hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩ hgK $$ Hc
     isplitl [HU H1 HS H7 H8 H9]
     · isplitl [HU]; · iexact HU
       isplitl [H1]; · iexact H1
       iframe HS H7 H8 H9
     iframe Hl HW HJ K)))

set_option hygiene false in
macro "bo_i2p" : tactic => `(tactic| (
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases h1
  · sl_step Hc; bo_ifin
  sl_step Hc
  bo_t32 (x 12) Hb
  sl_step Hc; bo_ifin))

set_option hygiene false in
/-- Continue in `bo_i2` at `pc`. -/
macro "bo_to2" pc:term:max : tactic => `(tactic| (
  sl_regs v hv
  iapply bo_i2 hx0 hgp hsp hsl (y := v) (pc := $pc) hnj ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩
    hgK (by subst hv; sl_simp; first | exact h9 | exact hc9) (by simp) $$ HC HΦ Hb
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    iframe HS H7 H8 H9
  iframe Hl HW HJ K))

set_option hygiene false in
macro "bo_iopp" pc:term:max : tactic => `(tactic| (
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases h1
  · bo_to2 $pc
  bo_t32 (x 11) Ha
  sl_step Hc
  bo_to2 $pc))

set_option hygiene false in
/-- Close at `400094f0` (after `fcvt.d.wu` and `j`) via `bo_num`. -/
macro "bo_nfin" : tactic => `(tactic| (
  sl_regs v hv
  sl_fregs gv hgv
  iapply bo_num hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩
    (by subst hgv; intro r hr; simp [updF, show r ≠ 10 by omega]; exact hgK r hr) $$ HC
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    iframe HS H7 H8 H9
  iframe Hl HW HJ K))

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 16000000 in
/-- The second halves of `&`, `|`, `^`, `>>`, `<<`: `to_int32(b)`, then the operation. -/
theorem bo_i2 {y g : Nat → BitVec 64} {pc : Addr} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12)
    (hpc : pc = &rt_binop+0x15c#64 ∨ pc = &rt_binop+0x1c0#64 ∨ pc = &rt_binop+0x200#64 ∨ pc = &rt_binop+0x240#64 ∨
      pc = &rt_binop+0x280#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 12) -∗ boM x f nj Φ -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hc2 := hy.2
  have hcA := hy.1
  have hgK := hg
  have hg0 := hg
  rcases hpc with rfl | rfl | rfl | rfl | rfl
  · bo_i2p
  · bo_i2p
  · bo_i2p
  · bo_i2p
  · sl_step Hc
    bo_i2p

set_option maxHeartbeats 16000000 in
/-- `&`, `|`, `^`, `>>`, `<<`: `to_int32(a)`, then `bo_i2`. -/
theorem bo_iop {y g : Nat → BitVec 64} {pc : Addr} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11)
    (hpc : pc = &rt_binop+0x140#64 ∨ pc = &rt_binop+0x1a4#64 ∨ pc = &rt_binop+0x1e4#64 ∨ pc = &rt_binop+0x224#64 ∨
      pc = &rt_binop+0x264#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hc2 := hy.2
  have hcA := hy.1
  have hgK := hg
  have hg0 := hg
  rcases hpc with rfl | rfl | rfl | rfl | rfl
  · bo_iopp &rt_binop+0x15c#64
  · bo_iopp &rt_binop+0x1c0#64
  · bo_iopp &rt_binop+0x200#64
  · bo_iopp &rt_binop+0x240#64
  · bo_iopp &rt_binop+0x280#64

set_option maxHeartbeats 16000000 in
/-- The second half of `>>>`. -/
theorem bo_ushr2 {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 12) -∗ boM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_binop+0x2bc#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hc2 := hy.2
  have hcA := hy.1
  have hgK := hg
  have hg0 := hg
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases h1
  · sl_step Hc; sl_step Hc; sl_step Hc; bo_nfin
  sl_step Hc
  bo_t32 (x 12) Hb
  sl_step Hc; sl_step Hc; sl_step Hc; bo_nfin

set_option maxHeartbeats 16000000 in
/-- `>>>`: `mk_number((uint32_t)to_int32(a) >> (to_int32(b) & 31))`. -/
theorem bo_ushr {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_binop+0x2a8#64, y, g⟩) {{ Φ }} := by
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
      hgK (by subst hv; sl_simp; exact h9) $$ HC HΦ Hb
    isplitl [HU H1 HS H7 H8 H9]
    · isplitl [HU]; · iexact HU
      isplitl [H1]; · iexact H1
      iframe HS H7 H8 H9
    iframe Hl HW HJ K
  bo_t32 (x 11) Ha
  sl_regs v hv
  iapply bo_ushr2 hx0 hgp hsp hsl (y := v) hnj ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩
    hgK (by subst hv; sl_simp; exact hc9) $$ HC HΦ Hb
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    iframe HS H7 H8 H9
  iframe Hl HW HJ K

end bo

end JuicySteak.Sep
