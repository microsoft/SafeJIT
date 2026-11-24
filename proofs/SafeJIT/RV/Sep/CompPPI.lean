/-
`parse_prec_inner` (`40002114`): the operator tables, the frame, and the shared steps.
-/
import SafeJIT.RV.Sep.Intf.CompPPI
import SafeJIT.RV.Sep.Intf.CompPPLoop

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.syntax_error_lit.Stmt]
open Em

/-! ## The operator tables -/

omit G HG in
theorem binP_22 : binP 22 = 0 := rfl

omit G HG in
theorem binP_0 : binP 0 = &"?"#64 := rfl

omit G HG in
theorem asgP_12 : asgP 12 = 0 := rfl

omit G HG in
theorem asgP_0 : asgP 0 = &"="#64 := rfl

/-! ## The frame -/

section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxHeartbeats 16000000 in

spec_holds pi_ret := by
  obtain ⟨hR, h2, h8⟩ := R
  iintro #Hc ⟨Hlo, ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20, S19, S18, S9, S8, S1⟩,
    HW, HG, HV, HN, K⟩ HP
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S18
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S20
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S23
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S24
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S25
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S26
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S27
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S21
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S22
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w piL := by rw [← hw]; eclobu hR
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix
      (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    rw [h2]; bv_omega
  iapply K $$ %w %g %e' %⟨hC, hF, hok⟩ [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1]
    HW HG HV HP HN
  iapply pi_lo_frame hsl $$ Hlo
  iapply pi_frame $$ [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1]
  iframe

set_option maxHeartbeats 4000000 in

spec_holds pi_err64 := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW ⟨%a, S⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc with S
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_regs w hw
  ihave ⟨-, Hs⟩ := (pi_carve 180 (by omega) hsl).1 $$ Hlo
  iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 496 _
    (by rw [← hw]; sl_simp; try exact hu0) (by rw [← hw]; sl_simp; exact hu3)
    (by rw [← hw]; sl_simp; rw [h2]; bv_omega) (by rw [← hw]; sl_simp; rw [h2]; bv_omega)
    (by rw [← hw]; sl_simp; try rfl) nest_img (by unfold postTextLen; omega) (by decide) (by decide) (by decide) $$ HC HV [Hs] HW HΦ
  rw [← hw]; sl_simp; rw [h2, show x 2 - 192 - BitVec.ofNat 64 (8 * 180) = x 2 - 192 - 1440 by rfl]
  iexact Hs

end pi

end SafeJIT.Sep
