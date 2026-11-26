import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.BinopF
import SafeJIT.RV.Sep.Intf.BinopA
import SafeJIT.Sep.BcSem

/-! The interface of `SafeJIT.Sep.BinopI`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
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
/-- `r` is the int32 result of the bitwise operator `o` on `a` and `b`. -/
def ioQ (o : Nat) (a b r : BitVec 64) : Prop :=
  ∀ w, Bc.bitOp o (Bc.lo32 a) (Bc.lo32 b) = some w → r = Bc.mkInt w
set_option hygiene false in
/-- Close at `40009568` (possibly after one `j`) via `bo_int`, proving its `P` with `tac`. -/
macro "bo_ifinP " o:term:max tac:tacticSeq : tactic => `(tactic| (
  first
  | (sl_regs v hv
     iapply bo_int hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩ hgK (P := fun r => Bc.IsInt (x 12) → ioQ $o (y 8) (x 12) r) (hP := by $tac) $$ Hc
     · isplitl [HU H1 HS H7 H8 H9]
       · isplitl [HU]; · iexact HU
         isplitl [H1]; · iexact H1
         iframe HS H7 H8 H9
       iframe Hl HW HJ K)
  | (sl_step Hc
     sl_regs v hv
     iapply bo_int hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩ hgK (P := fun r => Bc.IsInt (x 12) → ioQ $o (y 8) (x 12) r) (hP := by $tac) $$ Hc
     · isplitl [HU H1 HS H7 H8 H9]
       · isplitl [HU]; · iexact HU
         isplitl [H1]; · iexact H1
         iframe HS H7 H8 H9
       iframe Hl HW HJ K)))
set_option hygiene false in
macro "bo_i2p" o:term:max : tactic => `(tactic| (
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases h1
  · sl_step Hc
    bo_ifinP $o (intro hI w hw; simp only [Bc.bitOp, Option.some.injEq, reduceIte, Nat.reduceEqDiff] at hw; subst hw; subst hv; sl_simp; rw [h9]; unfold Bc.mkInt Bc.lo32; bv_decide)
  sl_step Hc
  bo_t32 (x 12) Hb
  sl_step Hc
  bo_ifinP $o (intro hI; exfalso; unfold Bc.IsInt at hI; rw [h9] at h1; bv_decide)))
set_option hygiene false in
/-- Close at `400094f0` (after `fcvt.d.wu` and `j`) via `bo_num`, proving its `hP` with `tac`. -/
macro "bo_nfin" P:term:max tac:tacticSeq : tactic => `(tactic| (
  sl_regs v hv
  sl_fregs gv hgv
  iapply bo_num hx0 hgp hsp hsl (y := v) (P := $P) ⟨by subst hv; eclobu hcA, by subst hv; sl_simp; exact hc2⟩
    (by subst hgv; intro r hr; simp [updF, show r ≠ 10 by omega]; exact hgK r hr) (by $tac) $$ HC
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    iframe HS H7 H8 H9
  iframe Hl HW HJ K))
section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

/-- `&`, `|`, `^`, `>>`, `<<`: `to_int32(a)`, then `bo_i2`. -/
spec_theorem bo_iop {y g : Nat → BitVec 64} {pc : Addr} {o : Nat} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11) (h11 : y 11 = x 11)
    (hpc : (pc = &rt_binop+0x140#64 ∧ o = 13) ∨ (pc = &rt_binop+0x1a4#64 ∧ o = 14) ∨ (pc = &rt_binop+0x1e4#64 ∧ o = 15) ∨
      (pc = &rt_binop+0x224#64 ∧ o = 17) ∨ (pc = &rt_binop+0x264#64 ∧ o = 16)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗
      boM x f nj Φ (fun r => Bc.IsInt (x 11) → Bc.IsInt (x 12) → ioQ o (x 11) (x 12) r) -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }}

/-- `>>>`: `mk_number((uint32_t)to_int32(a) >> (to_int32(b) & 31))`, which on int32s is `arith`
(given the floating-point facts). -/
spec_theorem bo_ushr {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11) (h11 : y 11 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ (arQ 18 (x 11) (x 12)) -∗
      WP (AExpr.run ⟨&rt_binop+0x2a8#64, y, g⟩) {{ Φ }}

end bo

end SafeJIT.Sep
