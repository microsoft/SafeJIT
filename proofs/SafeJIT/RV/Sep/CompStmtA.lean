/-
`statement_inner(c)` (`40003520`): the frame, the common exits, and the simple statements.
-/
import SafeJIT.RV.Sep.Intf.CompStmtA
import SafeJIT.RV.Sep.CompStmtDef
import SafeJIT.RV.Sep.Intf.CompStmtPP

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.accept_spec.Stmt]
variable [Holds SafeJIT.Sep.emit_const_spec.Stmt]
variable [Holds SafeJIT.Sep.emit_jump_back_spec.Stmt]
variable [Holds SafeJIT.Sep.emit_jump_spec.Stmt]
variable [Holds SafeJIT.Sep.emit_op_effect_spec.Stmt]
variable [Holds SafeJIT.Sep.emit_pop_spec.Stmt]
variable [Holds SafeJIT.Sep.expect_spec.Stmt]
variable [Holds SafeJIT.Sep.pp_wrap_spec.Stmt]
variable [Holds SafeJIT.Sep.vd_spec.Stmt]
open Em

/-! ## String literals -/

omit G HG in
theorem unfor_img : (postText.drop 1016).take ((cMsg "unterminated for").length + 1) =
    cMsg "unterminated for" ++ [0] := by
  decide +kernel

/-! ## The frame -/

omit G HG in
theorem SR.cs1 {x v w : Nat → BitVec 64} (h : SR x v) (hc : Clobbers v w (1 :: callerSaved)) :
    SR x w :=
  h.mono hc fun j hj => by
    simp only [List.mem_cons] at hj; rcases hj with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

omit G HG in
theorem SR.cs19 {x v w : Nat → BitVec 64} (h : SR x v) (hc : Clobbers v w (1 :: 9 :: callerSaved)) :
    SR x w :=
  h.mono hc fun j hj => by
    simp only [List.mem_cons] at hj; rcases hj with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

omit G HG in
theorem SR.r0 {x v : Nat → BitVec 64} (h : SR x v) (hx0 : x 0 = 0) : v 0 = 0 := by
  rw [h.1 0 (by decide)]; exact hx0

omit G HG in
theorem SR.r3 {x v : Nat → BitVec 64} (h : SR x v) (hgp : x 3 = gpAddr) : v 3 = gpAddr := by
  rw [h.1 3 (by decide)]; exact hgp

/-! ## The exits -/

section st
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {B : List (Nat × Nat)} {L : List Lp}
  {n : Nat} {tb : BitVec 8} (hE : pEnv x src bs s (stW n tb)) (hn : n ≤ 1000)
include hE hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_ret := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  obtain ⟨hR, h2, h8⟩ := R
  iintro #Hc ⟨Hlo, H49, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hw]; eclobu hR
    refine clob_fix (clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    rw [h2]; bv_omega
  iapply K $$ %w %g %e' %ls' %L' %⟨hC, hF, hok⟩ [Hlo H49 S9 S8 S1] HW HG HV HP HN HTl HLp HX
  iapply st_join hsl
  iframe Hlo H49
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_tail := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  obtain ⟨hR, h2, h8⟩ := R
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb ⟨Hlo, H49, S9, S8, S1, HW, HG, HV, HN, HTl, HX, K⟩ HP HLp
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w (1 :: 2 :: 8 :: 9 :: callerSaved) := by rw [← hw]; eclobu hR
    refine clob_fix (clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    rw [h2]; bv_omega
  have w2 : w 2 = x 2 := by rw [hC 2 (by decide)]
  have w10 : w 10 = x 10 := by rw [← hw]; sl_simp; exact h10
  ihave #HQ : cstrQ (w 11) .discard pm (cMsg ";") $$ []
  · rw [show w 11 = &_etext#64 + BitVec.ofNat 64 952 by rw [← hw]; sl_simp; rw [h11]]
    unfold cstrQ; isplitl; · ipureintro; decide
    iapply roImg_str (pm := pm) 952 _ semi_img (by unfold postTextLen; omega); iexact HI
  ihave Hs := st_join hsl $$ [Hlo H49 S9 S8 S1]
  · iframe Hlo H49; iframe
  ihave ⟨Hs, H202⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * stW n tb)) (b := x 2 - 1616)
    (k := stW n tb) 202 (by omega) (by bv_omega)).1 $$ Hs
  ihave ⟨HT, HP⟩ := (show pSt (x 10) src bs s e' ls' ⊢ cTk (x 10) src bs ∗
    iprop(ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e' ∗
      (∃ cs, ⌜e'.nconsts = cs.length⌝ ∗ csAt s cs e'.nics) ∗ lcAt s ls' e'.nlocals) from .rfl) $$ HP
  iapply accept_spec (x := w) (f := g) (p := pm) (s := cMsg ";")
    (by rw [hC 0 (by decide)]; exact hx0) (by rw [hC 3 (by decide)]; exact hgp) (by rw [w2]; exact hsp)
    (by rw [w2]; omega) (by rw [w10]; exact hal) hbs hpm $$ HC HΦ Hb HQ
    [K Hs HG HN HTl HLp HX HP] [H202] HW HV [HT]
  · iintro %x' %g' %⟨hc', hg'⟩ H202 HW HV HT
    rw [show w 1 = x 1 by rw [← hw]; sl_simp]
    iapply K $$ %x' %g' %e' %ls' %L' %⟨hC.trans hc', hF.trans hg', hok⟩ [Hs H202] HW HG HV
      [HT HP] HN HTl HLp HX
    · rw [w2]
      iapply (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * stW n tb)) (b := x 2 - 1616)
        (k := stW n tb) 202 (by omega) (by bv_omega)).2; iframe
    · rw [w10]; unfold pSt; iframe
  · rw [w2]; iexact H202
  · rw [w10]; iexact HT

/-! ## Calls from the body -/

section calls
variable {y g : Nat → BitVec 64} (hy2 : y 2 = x 2 - 416) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
  (hy10 : y 10 = x 10)
include hy2 hy0 hy3 hy10

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_acc := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 202 (by omega) hsl).1 $$ Hlo
  iapply accept_spec (x := y) (f := g) (p := pm) (s := str) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hbs hpm $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %w %g' %hc Hs HW HV HT
    iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (st_carve (x := x) (n := n) (tb := tb) 202 (by omega) hsl).2; iframe Hlo
      rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 202) = x 2 - 416 - 1616 by rfl, ← hy2]; iexact Hs
    · rw [← hy10]; iexact HT
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 202) = x 2 - 416 - 1616 by rfl]; iexact Hs
  · rw [hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_exp := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (y 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 202 (by omega) hsl).1 $$ Hlo
  iapply expect_spec (x := y) (f := g) (p := pm) (s := str) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hbs hpm
    (by rw [h11]; unfold postTextLen at hj; bv_omega) hsl32 ⟨hsrc1, hsrc2⟩ $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %w %g' %hc Hs HW HV HT
    iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (st_carve (x := x) (n := n) (tb := tb) 202 (by omega) hsl).2; iframe Hlo
      rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 202) = x 2 - 416 - 1616 by rfl, ← hy2]; iexact Hs
    · rw [← hy10]; iexact HT
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 202) = x 2 - 416 - 1616 by rfl]; iexact Hs
  · rw [hy10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_pp := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo HW HG HV HP HN K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) (ppW n) (by omega) hsl).1 $$ Hlo
  iapply pp_wrap_spec (x := y) (f := g) (prec := 1) (opn := opn)
    ⟨hy0, hy3, by rw [hy2]; bv_omega, by rw [hy2]; bv_omega, by rw [hy10]; exact hal, hals, hbs,
      hsrc1, hsrc2⟩ (by rw [h11]) (by omega) hn hI $$ HC HΦ Hb [Hs] HW HG HV [HP] [HN] [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HP
  · rw [hy10]; iexact HN
  iintro %w %g' %e2 %hc Hs HW HG HV HP HN
  iapply K $$ %w %g' %e2 %hc [Hlo Hs] HW HG HV [HP] [HN]
  · iapply (st_carve (x := x) (n := n) (tb := tb) (ppW n) (by omega) hsl).2; iframe Hlo
    rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact HP
  · rw [← hy10]; iexact HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_vd := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hb Hlo HW HG HV HP HN HTl K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) (ppW n) (by omega) hsl).1 $$ Hlo
  iapply vd_spec (x := y) (f := g) (opn := opn) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals hbs ⟨hsrc1, hsrc2⟩ hn hI $$ HC HΦ Hb [Hs] HW HG HV [HP] [HN] HTl
    [K Hlo]
  · rw [hy2]; iexact Hs
  · rw [hy10]; iexact HP
  · rw [hy10]; iexact HN
  iintro %w %g' %e2 %ls' %⟨hc, hg, hok, -⟩ Hs HW HG HV HP HN HTl
  iapply K $$ %w %g' %e2 %ls' %⟨hc, hg, hok⟩ [Hlo Hs] HW HG HV [HP] [HN] HTl
  · iapply (st_carve (x := x) (n := n) (tb := tb) (ppW n) (by omega) hsl).2; iframe Hlo
    rw [← hy2]; iexact Hs
  · rw [← hy10]; iexact HP
  · rw [← hy10]; iexact HN

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_pop := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ Hlo HW HV Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 190 (by omega) hsl).1 $$ Hlo
  iapply emit_pop_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals hI hs1 $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 190) = x 2 - 416 - 1520 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %w %hc Hs HW HV Hfs HE
  iapply K $$ %w %hc [Hlo Hs] HW HV [Hfs] HE
  · iapply (st_carve (x := x) (n := n) (tb := tb) 190 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 190) = x 2 - 416 - 1520 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_eoe := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ Hlo HW HV Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 190 (by omega) hsl).1 $$ Hlo
  iapply emit_op_effect_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 h12 h13 hop hpo hpu $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 190) = x 2 - 416 - 1520 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %- %w %hc Hs HW HV Hfs HE
  iapply K $$ %w %hc [Hlo Hs] HW HV [Hfs] HE
  · iapply (st_carve (x := x) (n := n) (tb := tb) 190 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 190) = x 2 - 416 - 1520 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_ec := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ #Hv HV Hlo HW Hfs HE Hcs K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 196 (by omega) hsl).1 $$ Hlo
  iapply emit_const_spec (x := y) (f := g) (cs := cs) (val := val) hy0 hy3 (by rw [hy2]; bv_omega)
    (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) hals h11 $$ HC HΦ Hv HV [Hs] HW [Hfs] HE Hcs [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 196) = x 2 - 416 - 1568 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %w %hc %- Hs HW HV Hfs Hcs HE
  iapply K $$ %w %hc [Hlo Hs] HW HV [Hfs] Hcs HE
  · iapply (st_carve (x := x) (n := n) (tb := tb) 196 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 196) = x 2 - 416 - 1568 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_ej := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ Hlo HW HV Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 192 (by omega) hsl).1 $$ Hlo
  iapply emit_jump_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 hop hpo $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 192) = x 2 - 416 - 1536 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %w %hc %h10 %hsp Hs HW HV Hfs HE
  iapply K $$ %w %⟨hc, h10, hsp⟩ [Hlo Hs] HW HV [Hfs] HE
  · iapply (st_carve (x := x) (n := n) (tb := tb) 192 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 192) = x 2 - 416 - 1536 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds st_ejb := by
  obtain ⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc1, hsrc2⟩ := hE
  have h1 := stW_ge n tb
  have h3 := ppW_ge n
  iintro #HC #HΦ Hlo HW HV Hfs HE K
  ihave ⟨Hlo, Hs⟩ := (st_carve (x := x) (n := n) (tb := tb) 194 (by omega) hsl).1 $$ Hlo
  iapply emit_jump_back_spec (x := y) (f := g) hy0 hy3 (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega)
    (by rw [hy10]; exact hal) hals h11 ht $$ HC HΦ HV [Hs] HW [Hfs] HE [K Hlo]
  · rw [hy2, show x 2 - 416 - BitVec.ofNat 64 (8 * 194) = x 2 - 416 - 1552 by rfl]; iexact Hs
  · rw [hy10]; iexact Hfs
  iintro %w %hc %hsp Hs HW HV Hfs HE
  iapply K $$ %w %⟨hc, hsp⟩ [Hlo Hs] HW HV [Hfs] HE
  · iapply (st_carve (x := x) (n := n) (tb := tb) 194 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 416 - BitVec.ofNat 64 (8 * 194) = x 2 - 416 - 1552 by rfl, ← hy2]; iexact Hs
  · rw [← hy10]; iexact Hfs

end calls

end st

end SafeJIT.Sep
