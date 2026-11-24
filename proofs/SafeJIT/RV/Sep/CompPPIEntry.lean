/-
`parse_prec_inner` (`40002114`): the prologue and the unary-operator dispatch, and its
specification `PPI` by Löb induction.
-/
import SafeJIT.RV.Sep.Intf.CompPPIEntry
import SafeJIT.RV.Sep.Intf.CompPPIAsg

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

open Em

theorem keepS_cl {x v w : Nat → BitVec 64} (h : KeepS x v) (hc : Clobbers v w callerSaved) :
    KeepS x w := by
  obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := h
  exact ⟨(hc 18 (by decide)).trans k18, (hc 19 (by decide)).trans k19, (hc 20 (by decide)).trans k20,
    (hc 23 (by decide)).trans k23, (hc 24 (by decide)).trans k24, (hc 25 (by decide)).trans k25,
    (hc 26 (by decide)).trans k26, (hc 27 (by decide)).trans k27⟩

variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Sep.accept_spec.Stmt]
variable [Holds SafeJIT.Sep.pi_2184'.Stmt]
variable [Holds SafeJIT.Sep.pi_bang.Stmt]
variable [Holds SafeJIT.Sep.pi_minus.Stmt]
variable [Holds SafeJIT.Sep.pi_plus.Stmt]
variable [Holds SafeJIT.Sep.pi_tilde.Stmt]
section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
/-- `accept(c, s)` with `s` in the read-only image, from `parse_prec_inner`'s body. -/
theorem pi_acc {v g : Nat → BitVec 64} (j : Nat) (str : List Byte)
    (himg : (postText.drop j).take (str.length + 1) = str ++ [0]) (hj : j ≤ postTextLen) (h0 : 0 ∉ str)
    (R : PIR x v) (h10 : v 10 = x 10) (h11 : v 11 = &_etext#64 + BitVec.ofNat 64 j) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ piLo x n -∗ rtWorld -∗ cpVarsF fa -∗
      cTk (x 10) src bs -∗
      (∀ w g', ⌜Clobbers v w callerSaved ∧ FKeep g g'⌝ -∗ piLo x n -∗ rtWorld -∗ cpVarsF fa -∗
        cTk (x 10) src bs -∗ WP (AExpr.run ⟨v 1 &&& 18446744073709551614#64, w, g'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&accept#64, v, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb Hlo HW HV HT K
  ihave #HR := cCtx_rt $$ HC
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  ihave #HM := roImg_str (pm := pm) j _ himg hj $$ HI
  ihave #HQ : cstrQ (v 11) .discard pm str $$ []
  · rw [h11]; unfold cstrQ; isplitl; · ipureintro; exact h0
    iexact HM
  ihave ⟨Hlo, Hs⟩ := (pi_carve 202 (by omega) hsl).1 $$ Hlo
  iapply accept_spec (x := v) (f := g) (p := pm) (s := str) hv0 hv3 (by rw [R.2.1]; bv_omega)
    (by rw [R.2.1]; bv_omega) (by rw [h10]; exact hal) hbs hpm $$ HC HΦ Hb HQ [K Hlo] [Hs] HW HV [HT]
  · iintro %w %g' %hc Hs HW HV HT
    iapply K $$ %w %g' %hc [Hlo Hs] HW HV [HT]
    · iapply (pi_carve 202 (by omega) hsl).2; iframe Hlo
      rw [show x 2 - 192 - BitVec.ofNat 64 (8 * 202) = x 2 - 192 - 1616 by rfl, ← R.2.1]; iexact Hs
    · rw [← h10]; iexact HT
  · rw [R.2.1, show x 2 - 192 - BitVec.ofNat 64 (8 * 202) = x 2 - 192 - 1616 by rfl]; iexact Hs
  · rw [h10]; iexact HT

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `parse_prec_inner(c, prec)` (`40002114`), given the specification for its recursive calls
one step later. -/
theorem ppi_body (hI : e.Inv opn) :
    ⊢ ▷ PPI -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      WP (AExpr.run ⟨&parse_prec_inner#64, x, f⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  have h2 := ppW_le n
  iintro #IH #HC #HΦ #Hb HS HW HG HV HP HN K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨Hlo, HF⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * ppW n)) (b := x 2 - 192)
    (k := ppW n) 24 (by omega) (by bv_omega)).1 $$ HS
  ihave ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25, S24, S23, ⟨%b22, S22⟩, ⟨%b21, S21⟩, S20, S19, S18,
    ⟨%b9, S9⟩, ⟨%b8, S8⟩, ⟨%b1, S1⟩⟩ := pi_unframe (x 2) $$ HF
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc with S22
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with S8
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc with S9
  all_goals try bv_omega
  sl_step Hc with S21
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have R : PIR x y := ⟨by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers x x piL),
    by rw [← hy]; sl_simp; bv_omega, by rw [← hy]; sl_simp⟩
  have hK : KeepS x y := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hy] <;> sl_simp
  iapply pi_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 696 _ bang_img (by unfold postTextLen; omega) (by decide) R
    (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp; try rfl) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w0 %g0 %⟨hw0, hg0⟩ Hlo HW HV HT
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x2c#64 by rw [← hy]; sl_simp]
  have R0 : PIR x w0 := pir_cl R hw0 (by decide)
  have hK0 := keepS_cl hK hw0
  have hF0 : FKeep f g0 := hg0
  sl_step Hc
  sl_cases e0
  · iapply pi_bang hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w0) (g := g0) R0 hF0 hK0 hI
      $$ HC HΦ Hb IH Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV HN K
      [HT HX]
    · simp only [piF0]; iframe
    · iapply pSt_eq.2; iframe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have R1' : PIR x y1 := ⟨by rw [← hy1]; eclobu R0.1, by rw [← hy1]; sl_simp; exact R0.2.1,
    by rw [← hy1]; sl_simp; exact R0.2.2⟩
  have hK1' : KeepS x y1 := by
    obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hy1] <;> sl_simp <;> assumption
  iapply pi_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 704 _ tilde_img (by unfold postTextLen; omega) (by decide) R1'
    (by rw [← hy1]; sl_simp; rw [R0.2.2]) (by rw [← hy1]; sl_simp; try rfl) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w1 %g1 %⟨hw1, hg1⟩ Hlo HW HV HT
  rw [show y1 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x40#64 by rw [← hy1]; sl_simp]
  have R1 : PIR x w1 := pir_cl R1' hw1 (by decide)
  have hK1 := keepS_cl hK1' hw1
  have hF1 : FKeep f g1 := hF0.trans hg1
  sl_step Hc
  sl_cases e1
  · iapply pi_tilde hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w1) (g := g1) R1 hF1 hK1 hI
      $$ HC HΦ Hb IH Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV HN K
      [HT HX]
    · simp only [piF0]; iframe
    · iapply pSt_eq.2; iframe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y2 hy2
  have R2' : PIR x y2 := ⟨by rw [← hy2]; eclobu R1.1, by rw [← hy2]; sl_simp; exact R1.2.1,
    by rw [← hy2]; sl_simp; exact R1.2.2⟩
  have hK2' : KeepS x y2 := by
    obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hy2] <;> sl_simp <;> assumption
  iapply pi_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 712 _ plus_img (by unfold postTextLen; omega) (by decide) R2'
    (by rw [← hy2]; sl_simp; rw [R1.2.2]) (by rw [← hy2]; sl_simp; try rfl) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w2 %g2 %⟨hw2, hg2⟩ Hlo HW HV HT
  rw [show y2 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x54#64 by rw [← hy2]; sl_simp]
  have R2 : PIR x w2 := pir_cl R2' hw2 (by decide)
  have hK2 := keepS_cl hK2' hw2
  have hF2 : FKeep f g2 := hF1.trans hg2
  sl_step Hc
  sl_cases e2
  · iapply pi_plus hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w2) (g := g2) R2 hF2 hK2 hI
      $$ HC HΦ Hb IH Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV HN K
      [HT HX]
    · simp only [piF0]; iframe
    · iapply pSt_eq.2; iframe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have R3' : PIR x y3 := ⟨by rw [← hy3]; eclobu R2.1, by rw [← hy3]; sl_simp; exact R2.2.1,
    by rw [← hy3]; sl_simp; exact R2.2.2⟩
  have hK3' : KeepS x y3 := by
    obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hy3] <;> sl_simp <;> assumption
  iapply pi_acc hx0 hgp hsp hsl hal hals hbs hsrc hn 720 _ minus_img (by unfold postTextLen; omega) (by decide) R3'
    (by rw [← hy3]; sl_simp; rw [R2.2.2]) (by rw [← hy3]; sl_simp; try rfl) $$ HC HΦ Hb Hlo HW HV HT
  iintro %w3 %g3 %⟨hw3, hg3⟩ Hlo HW HV HT
  rw [show y3 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x68#64 by rw [← hy3]; sl_simp]
  have R3 : PIR x w3 := pir_cl R3' hw3 (by decide)
  have hK3 := keepS_cl hK3' hw3
  have hF3 : FKeep f g3 := hF2.trans hg3
  sl_step Hc
  sl_step Hc
  sl_cases e3
  · iapply pi_minus hx0 hgp hsp hsl hal hals hbs hsrc hn (v := _) (g := g3) (pir_upd R3 (by decide) (by decide) (by decide)) hF3
      (by obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK3; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> sl_simp <;> assumption) hI
      $$ HC HΦ Hb IH Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV HN K
      [HT HX]
    · simp only [piF0]; iframe
    · iapply pSt_eq.2; iframe
  iapply pi_2184' hx0 hgp hsp hsl hal hals hbs hsrc hn (v := _) (g := g3) (pir_upd R3 (by decide) (by decide) (by decide))
    hF3 (by obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK3; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> sl_simp <;> assumption)
    (by sl_simp; rw [← R3.r0 hx0]; exact Classical.not_not.mp e3) hI
    $$ HC HΦ Hb IH Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV HN K
    [HT HX]
  · simp only [piF0]; iframe
  · iapply pSt_eq.2; iframe

end pi

theorem ppi_step : (▷ PPI : IP) ⊢ PPI := by
  conv => rhs; unfold PPI
  iintro #IH
  imodintro
  iintro %x %f %Φ %pm %fa %fn %src %bs %s %e %opn %ls %n %prec
    %⟨⟨hx0, hgp, hsp, hsl, hal, hals, hbs, hsrc⟩, -, -, hn, hI⟩ #HC #HΦ #Hb HS HW HG HV HP HN K
  iapply ppi_body hx0 hgp hsp hsl hal hals hbs hsrc hn hI $$ IH HC HΦ Hb HS HW HG HV HP HN K

spec_holds ppi_spec := by
  iloeb as IH
  iapply ppi_step
  iexact IH
