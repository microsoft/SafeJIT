/-
`rt_binop`'s numeric handlers.
-/
import SafeJIT.RV.Sep.Intf.BinopA
import SafeJIT.RV.Sep.Intf.BinopF

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [Holds SafeJIT.Sep.bo_num.Stmt]
variable [Holds SafeJIT.Sep.fmod_spec.Stmt]
variable [Holds SafeJIT.Sep.to_number_spec.Stmt]
variable [HG : HeapGS]

set_option hygiene false in
/-- `arQ` of `mk_number` of the floating-point result. -/
local macro "bo_arP" : tactic => `(tactic| (
  intro r hm hF m n ha hb _ v hv hi
  refine (hm hF v hi ?_).1
  obtain ⟨e1, em⟩ := Bc.NumOf.fval (g := f1 10) hF ha (fun h => by have := hn1 (by rw [hz10]; exact h); rwa [hz10] at this)
    (fun h => by have := hd1 (by rw [hz10]; exact h); rwa [hz10] at this)
  obtain ⟨e2, en⟩ := Bc.NumOf.fval (g := f2 10) hF hb (fun h => by have := hn2 (by rw [hu10]; exact h); rwa [hu10] at this)
    (fun h => by have := hd2 (by rw [hu10]; exact h); rwa [hu10] at this)
  subst hgv
  simp only [updF, if_neg (show (10 : Nat) ≠ 8 by decide), if_true]
  rw [hf2 8 (by omega) (by omega) (by omega), e2]
  simp only [updF, if_true]
  rw [e1, show ∀ a : BitVec 64, a &&& 9223372036854775808#64 ||| a &&& 9223372036854775807#64 = a by
    intro a; bv_decide]
  have := hF.arith_eqZ em en hv hi
  first | exact this.1 rfl | exact this.2.1 rfl | exact this.2.2.1 rfl | exact this.2.2.2 rfl))

section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 16000000 in

spec_holds bo_arith := by
  iintro #HC #HΦ #Ha #Hb ⟨⟨HU, ⟨%w1, H1⟩, HS, H7, H8, H9⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  have hy2 := hy.2
  have hyA := hy.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hyA 3 (by decide)).trans hgp
  have := tsW_ge nj
  ihave ⟨Hlo, Hl⟩ := (bo_lo x nj hsl).1 $$ Hl
  rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · bo_tn2
    sl_step Hc
    sl_step Hc
    sl_step Hc
    bo_tn_fin hx2A hx22 (arQ 8 (x 11) (x 12)) bo_arP
  · bo_tn2
    sl_step Hc
    sl_step Hc
    sl_step Hc
    bo_tn_fin hx2A hx22 (arQ 9 (x 11) (x 12)) bo_arP
  · bo_tn2
    sl_step Hc
    sl_step Hc
    sl_step Hc
    bo_tn_fin hx2A hx22 (arQ 10 (x 11) (x 12)) bo_arP
  · bo_tn2
    sl_step Hc
    sl_step Hc
    bo_tn_fin hx2A hx22 (arQ 11 (x 11) (x 12)) bo_arP

set_option maxHeartbeats 16000000 in

spec_holds bo_mod := by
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
  sl_step Hc
  sl_step Hc
  bo_tn_fin hx3A hx32 (fun _ => True) exact fun _ _ => trivial

end bo

end SafeJIT.Sep
