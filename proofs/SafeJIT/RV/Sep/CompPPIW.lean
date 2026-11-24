/-
`parse_prec_inner`: its calls, with the stack below its frame carved for the callee.
-/
import SafeJIT.RV.Sep.Intf.CompPPIW
import SafeJIT.RV.Sep.Intf.CompPPI
import SafeJIT.RV.Sep.Intf.CompPPId

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.emit_byte_em.Stmt]
variable [Holds SafeJIT.Sep.emit_op_effect_spec.Stmt]
variable [Holds SafeJIT.Sep.emit_op_spec.Stmt]
variable [Holds SafeJIT.Sep.expect_spec.Stmt]
variable [Holds SafeJIT.Sep.increment_spec.Stmt]
variable [Holds SafeJIT.Sep.load_lv_spec.Stmt]
variable [Holds SafeJIT.Sep.pp_spec.Stmt]
open Em

section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
include hx0 hgp hsp hsl hal hals hbs hsrc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds pi_eoe := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (pi_carve 190 (by omega) hsl).1 $$ Hlo
  iapply emit_op_effect_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 h12 h13 hop hpo hpu $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %hb %y' %hc Hs HW HV Hfs HE
  iapply K $$ %y' %⟨hc, hb⟩ [Hlo Hs] HW HV [Hfs] HE
  · iapply (pi_carve 190 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds pi_eop := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (pi_carve 190 (by omega) hsl).1 $$ Hlo
  iapply emit_op_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 hop hpo $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %hb %y' %hc Hs HW HV Hfs HE
  iapply K $$ %y' %⟨hc, hb⟩ [Hlo Hs] HW HV [Hfs] HE
  · iapply (pi_carve 190 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds pi_eb := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW HE K
  ihave ⟨Hlo, Hs⟩ := (pi_carve 184 (by omega) hsl).1 $$ Hlo
  iapply emit_byte_em (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hals) $$ HC HΦ HV [Hs] HW [HE] [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HE
  iintro %y' %hc Hs HW HV HE
  iapply K $$ %y' %hc [Hlo Hs] HW HV [HE]
  · iapply (pi_carve 184 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10, ← h11]; iexact HE

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds pi_lvl := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #HPN HV Hlo HW Hfs HE Hcs K
  ihave ⟨Hlo, Hs⟩ := (pi_carve 198 (by omega) hsl).1 $$ Hlo
  iapply load_lv_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals hk hi hi16 hpo hp4 $$ HC HΦ HPN HV [Hs] HW [Hfs] HE Hcs [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %y' %hc Hs HW HV Hfs HE Hcs
  iapply K $$ %y' %hc [Hlo Hs] HW HV [Hfs] HE Hcs
  · iapply (pi_carve 198 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds pi_inc := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #HPN HV Hlo HW Hfs HE Hcs K
  ihave ⟨Hlo, Hs⟩ := (pi_carve 206 (by omega) hsl).1 $$ Hlo
  iapply increment_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals hk hi hi16 hk4 hb h12 h13 hI hl hg h3 h4 $$ HC HΦ HPN HV [Hs] HW [Hfs] HE Hcs [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %hk0 %hB %y' %hc Hs HW HV Hfs HE Hcs
  iapply K $$ %y' %⟨hc, hk0, hB⟩ [Hlo Hs] HW HV [Hfs] HE Hcs
  · iapply (pi_carve 206 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in

spec_holds pi_exp := by
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (pi_carve 202 (by omega) hsl).1 $$ Hlo
  iapply expect_spec (x := y) (f := g) (p := pm) (s := str) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hbs hpm (by rw [h11]; unfold postTextLen at hj; bv_omega)
    (by have := congrArg List.length himg; simp [postText_length, postTextLen] at this; omega) hsrc $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %y' %g' %hc Hs HW HV HT
    iapply K $$ %y' %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (pi_carve 202 (by omega) hsl).2; iframe Hlo; rw [← hy2]; iexact Hs
    · rw [← hy10]; iexact HT
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds pi_pp := by
  have h1 := ppW_ge n
  have hWl := ppW_le n
  iintro #HC #HΦ #Hb #HPI Hlo HW HG HV HP HN K
  ihave Hs := (piLo_pp hsl).1 $$ Hlo
  have hsl' : 8 * (ppW n - 24) ≤ (y 2).toNat := by rw [hy2]; bv_omega
  iapply pp_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) hsl' (by rw [hy10]; exact hal) hals
    hbs hsrc hn hI $$ HC HΦ Hb HPI [Hs] HW HG HV [HP] [HN] [K]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HP
  · rw [hy10]; iexact HN
  simp only [ppK]
  iintro %y' %g' %e2 %kd %i %hok #HPN Hs HW HG HV HP HN
  iapply K $$ %y' %g' %e2 %kd %i %hok HPN [Hs] HW HG HV [HP] [HN]
  · iapply (piLo_pp hsl).2; rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact HP
  · rw [← hy10]; iexact HN

end pi

end SafeJIT.Sep
