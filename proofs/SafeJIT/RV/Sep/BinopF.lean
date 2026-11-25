/-
`rt_binop` (`400093ec`): its frame and exits.
-/
import SafeJIT.RV.Sep.Intf.BinopF
import SafeJIT.RV.Sep.Intf.Binop

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.mk_number_spec.Stmt]
variable [HG : HeapGS]

section tac
open Lean Meta Elab Tactic

end tac

theorem bo_close (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * boW nj ≤ (x 2).toNat) {a b c : BitVec 64} :
    iprop(boU x ∗ word8 (x 2 - 72) ∗ boS x ∗ sv (x 2 - 24) a ∗ sv (x 2 - 16) b ∗ sv (x 2 - 8) c) ∗
      slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (boW nj) := by
  have := boW_ge nj
  iintro ⟨⟨⟨H0, H2⟩, H1, ⟨H3, H4, H5, H6⟩, H7, H8, H9⟩, Hl⟩
  iapply (show slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (t32W nj) ∗ slots (x 2 - 80) 10 ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (boW nj) from
    (slots_split (t32W nj) 10 (by unfold boW at hsl ⊢; bv_omega)).2)
  iframe Hl
  iapply slots_succ.2; isplitl [H0]; · iexact H0
  iapply slots_succ.2; isplitl [H1]; · icases H1 with ⟨%w, H1⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · icases H2 with ⟨%w, H2⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · icases H3 with ⟨%w, H3⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H3
  iapply slots_succ.2; isplitl [H4]; · icases H4 with ⟨%w, H4⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H4
  iapply slots_succ.2; isplitl [H5]; · icases H5 with ⟨%w, H5⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H5
  iapply slots_succ.2; isplitl [H6]; · icases H6 with ⟨%w, H6⟩; iexists w; iapply ptsN_mv (by bv_omega) $$ H6
  iapply slots_succ.2; isplitl [H7]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H7
  iapply slots_succ.2; isplitl [H8]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H8
  iapply slots_succ.2; isplitl [H9]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H9
  simp only [slots]; iempintro

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in

spec_holds bo_ret := by
  iintro #Hc #Hv ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  have hy2 := hy.2
  have hyA := hy.1
  sl_step Hc with H9
  sl_step Hc with H8
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g [] [] [] [HU H1 HS H7 H8 H9 Hl] HW HJ
  · ipureintro; exact ⟨by subst hz; restore_clob hyA, hg⟩
  · rw [show z 10 = y 10 by subst hz; sl_simp]; iexact Hv
  · ipureintro; rw [show z 10 = y 10 by subst hz; sl_simp]; exact hP
  iapply bo_close x nj hsl
  iframe Hl
  isplitl [HU]; · iexact HU
  isplitl [H1]; · iexact H1
  isplitl [HS]; · iexact HS
  isplitl [H7]; · iapply ptsN_mv (by bv_omega) $$ H7
  isplitl [H8]; · iapply ptsN_mv (by bv_omega) $$ H8
  iapply ptsN_mv (by bv_omega) $$ H9

set_option maxHeartbeats 8000000 in

spec_holds bo_num := by
  iintro #HC ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave #HM := rtCtx_mk $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  sl_step Hc with H8
  sl_step Hc with H9
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hzA : Clobbers x z callerSaved := by subst hz; restore_clob hyA
  iapply mk_number_spec (x := z) (f := g) (pm := rwPerm) (by rw [hzA 0 (by decide)]; exact hx0) rfl $$ Hc HM
  iintro %x' %f' %⟨hc, hf, hn, he⟩
  rw [show z 1 = x 1 by subst hz; sl_simp]
  iapply K $$ %x' %f' [] [] [] [HU H1 HS H7 H8 H9 Hl] HW HJ
  · ipureintro; exact ⟨hzA.trans hc, hg.trans hf⟩
  · iapply isNum_valOk hn
  · ipureintro; exact hP _ he
  iapply bo_close x nj hsl
  iframe Hl
  isplitl [HU]; · iexact HU
  isplitl [H1]; · iexact H1
  isplitl [HS]; · iexact HS
  isplitl [H7]; · iapply ptsN_mv (by bv_omega) $$ H7
  isplitl [H8]; · iapply ptsN_mv (by bv_omega) $$ H8
  iapply ptsN_mv (by bv_omega) $$ H9

set_option maxHeartbeats 8000000 in

spec_holds bo_int := by
  iintro #Hc ⟨⟨HU, H1, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  have hy2 := hy.2
  have hyA := hy.1
  sl_step Hc with H9
  sl_step Hc with H8
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z %g [] [] [] [HU H1 HS H7 H8 H9 Hl] HW HJ
  · ipureintro; exact ⟨by subst hz; restore_clob hyA, hg⟩
  · iapply isNum_valOk; subst hz; sl_simp; rw [(hyA 0 (by decide)).trans hx0]; unfold IsNum; right; bv_decide
  · ipureintro
    have e : z 10 = Bc.mkInt (Bc.lo32 (y 10)) := by
      subst hz; sl_simp; rw [(hyA 0 (by decide)).trans hx0]; unfold Bc.mkInt Bc.lo32; bv_decide
    rw [e]; exact hP
  iapply bo_close x nj hsl
  iframe Hl
  isplitl [HU]; · iexact HU
  isplitl [H1]; · iexact H1
  isplitl [HS]; · iexact HS
  isplitl [H7]; · iapply ptsN_mv (by bv_omega) $$ H7
  isplitl [H8]; · iapply ptsN_mv (by bv_omega) $$ H8
  iapply ptsN_mv (by bv_omega) $$ H9

end bo

end SafeJIT.Sep
