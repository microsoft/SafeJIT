import SafeJIT.RV.Sep.Intf.Runtime
import SafeJIT.RV.Sep.Intf.Perror

set_option linter.unusedSectionVars false

/-! # The engine runtime in separation logic

`xmalloc`, `xrealloc`, their out-of-memory exits, `js_error` and `mk_number`. -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [Holds SafeJIT.Sep.fflush_spec.Stmt]
variable [Holds SafeJIT.Sep.fputc_spec.Stmt]
variable [Holds SafeJIT.Sep.fwrite_spec.Stmt]
variable [Holds SafeJIT.Sep.libc_exit_spec.Stmt]
variable [Holds SafeJIT.Sep.malloc_spec.Stmt]
variable [Holds SafeJIT.Sep.realloc_spec.Stmt]
variable [Holds SafeJIT.Sep.vfprintf_spec.Stmt]
set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000 in

spec_holds oom_exit := by
  iintro #Hc #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  rcases hpc with rfl | rfl | rfl | rfl | rfl <;>
  ( sl_step Hc with Hpe
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    iapply fwrite_spec (bs := oomMsg) (fd := fe) (by sl_simp; try exact hx0) (by sl_simp; try exact hsp) hout.2.1 (by sl_simp; rfl) hpm $$ Hc [Hs] Hos [HFe] []
    · sl_simp; iexact Hs
    · sl_simp; iexact HFe
    · icases HR with ⟨#HR, -⟩; sl_simp; iexact HR
    iintro %os' %x' %pos' %⟨hc, hs⟩ Hs Hos HFe -
    sl_simp
    sl_step Hc
    sl_step Hc
    have h2 : x' 2 = x 2 := by rw [hc 2 (by decide)]; sl_simp
    ihave ⟨-, Hs⟩ := (slots_split (a := x 2 - 128) (b := x 2 - 80) 6 10 (by bv_omega)).1 $$ Hs
    iapply libc_exit_spec (by sl_simp; rw [hc 0 (by decide)]; sl_simp; try exact hx0)
      (by sl_simp; rw [h2]; exact hsp) (by sl_simp; rw [hc 3 (by decide)]; sl_simp; exact hgp) $$ Hc [Hs] Hos [Hpo Hpe HFo HFe] [HΦ]
    · sl_simp; rw [h2]; iexact Hs
    · iexists po, pe, fo, uo, ao, fe, ue, ae, qo, pos'
      iframe Hpo Hpe HFo HFe
      ipureintro; exact ⟨hout.1.of_same hs, hout.2.1.of_same hs, hout.2.2⟩
    · have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
      sl_simp; (try rw [h0]); iexact HΦ)

set_option maxHeartbeats 4000000 in
theorem xm_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {w : BitVec 64}
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = x 2 - 16)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → y j = x j) (hn : (y 10).toNat = xmSize (x 10)) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 144) 16 -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 w -∗
      ptsN (x 2 - 16 + 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      xmK x f os Φ -∗ WP (AExpr.run ⟨&xmalloc+0x10#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs H0 H1 Hos HS He HA K
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 144) (b := x 2 - 64) 10 6 (by bv_omega)).1 $$ Hs
  sl_step Hc
  iapply malloc_spec _ f os (by sl_simp; try exact hy0) (by sl_simp; try exact hy3)
    (by sl_simp; rw [hy2]; bv_omega) $$ Hc Hos He HA [H6]
  · sl_simp; rw [hy2, show x 2 - 16 - 48 = x 2 - 64 by bv_omega]; iexact H6
  iintro %x' %hc Hm HA H6 Hos He
  have h2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide)]; sl_simp; try exact hy2
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hy0
  have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; try exact hy3
  sl_simp
  sl_step Hc
  sl_cases hz
  · ihave Hs := (slots_split (a := x 2 - 144) (b := x 2 - 64) 10 6 (by bv_omega)).2 $$ [Hs H6]
    · iframe Hs; sl_simp; rw [hy2, show x 2 - 16 - 48 = x 2 - 64 by bv_omega]; iexact H6
    iapply oom_exit (Φ := Φ) _ h0 h3 (by rw [h2]; bv_omega) hpm (.inl rfl) $$ Hc HR [Hs] Hos HS HΦ
    rw [h2, show x 2 - 16 - 128 = x 2 - 144 by bv_omega]; iexact Hs
  icases Hm with (%hm | Hm)
  · exact absurd hm hz
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hcz : Clobbers x z callerSaved := by
    intro j hj
    rw [← hz]
    by_cases a1 : j = 1
    · subst a1; sl_simp
    by_cases a2 : j = 2
    · subst a2; sl_simp; rw [h2]; bv_omega
    simp only [updX, a1, a2, _root_.false_and, if_false]
    rw [hc j hj]
    simp only [updX, a1, _root_.false_and, if_false]
    exact hy j hj a1 a2
  have hz10 : z 10 = x' 10 := by rw [← hz]; sl_simp
  iapply K $$ %z %hcz [Hm] HA [Hs H6 H0 H1] Hos HS He
  · rw [hz10, ← hn]; iexact Hm
  · iapply (slots_split (a := x 2 - 144) (b := x 2 - 16) 16 2 (by bv_omega)).2
    isplitl [Hs H6]
    · iapply (slots_split (a := x 2 - 144) (b := x 2 - 64) 10 6 (by bv_omega)).2
      iframe Hs; rw [hy2, show x 2 - 16 - 48 = x 2 - 64 by bv_omega]; iexact H6
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
    iempintro

set_option maxHeartbeats 4000000 in

spec_holds xmalloc_spec := by
  iintro #Hc #HR #HΦ Hs Hos HS He HA K
  ihave ⟨Hs, H2⟩ := (slots_split (a := x 2 - 144) (b := x 2 - 16) 16 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, H2⟩ := slots_succ.1 $$ H2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h10
  · sl_regs y hy
    iapply xm_tail (y := y) (w := w0) hsp hpm (by rw [← hy]; sl_simp; try exact hx0)
      (by rw [← hy]; sl_simp; try exact hgp) (by rw [← hy]; sl_simp; bv_omega)
      (fun j hj a1 a2 => by rw [← hy]; simp [updX, a2]) (by rw [← hy]; simp [updX, xmSize]; intro h; exact absurd h h10)
      $$ Hc HR HΦ Hs [H0] [H1] Hos HS He HA K
    · sl_simp; iexact H0
    · sl_simp; iexact H1
  · sl_step Hc
    sl_regs y hy
    iapply xm_tail (y := y) (w := w0) hsp hpm (by rw [← hy]; sl_simp; try exact hx0)
      (by rw [← hy]; sl_simp; try exact hgp) (by rw [← hy]; sl_simp; bv_omega)
      (fun j hj a1 a2 => by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        rw [← hy]; simp [updX, a2, hj])
      (by rw [← hy]; simp [updX, xmSize]; intro h; exact absurd h h10)
      $$ Hc HR HΦ Hs [H0] [H1] Hos HS He HA K
    · sl_simp; iexact H0
    · sl_simp; iexact H1

set_option maxHeartbeats 4000000 in

spec_holds oom_part := by
  iintro #Hc #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  ihave ⟨Hs, H2⟩ := (slots_split (a := x 2 - 144) (b := x 2 - 16) 16 2 (by bv_omega)).1 $$ Hs
  ihave ⟨-, H2⟩ := slots_succ.1 $$ H2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H2
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply fwrite_spec (bs := oomMsg) (fd := fe) (by sl_simp; try exact hx0) (by sl_simp; bv_omega)
    hout.2.1 (by sl_simp; rfl) hpm $$ Hc [Hs] Hos [HFe] []
  · sl_simp; rw [show x 2 + 18446744073709551600#64 - 128 = x 2 - 144 by bv_omega]; iexact Hs
  · sl_simp; iexact HFe
  · icases HR with ⟨#HR, -⟩; sl_simp; iexact HR
  iintro %os' %x' %pos' %⟨hc, hs⟩ Hs Hos HFe -
  sl_simp
  sl_step Hc
  sl_step Hc
  have h2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
  ihave ⟨-, Hs⟩ := (slots_split (a := x' 2 - 128) (b := x' 2 - 80) 6 10 (by bv_omega)).1 $$ [Hs]
  · rw [h2, show x 2 - 16 - 128 = x 2 + 18446744073709551600#64 - 128 by bv_omega]; iexact Hs
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
  iapply libc_exit_spec (by sl_simp; try exact h0)
    (by sl_simp; rw [h2]; bv_omega) (by sl_simp; rw [hc 3 (by decide)]; sl_simp; exact hgp)
    $$ Hc [Hs] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; iexact Hs
  · iexists po, pe, fo, uo, ao, fe, ue, ae, qo, pos'
    iframe Hpo Hpe HFo HFe
    ipureintro; exact ⟨hout.1.of_same hs, hout.2.1.of_same hs, hout.2.2⟩
  · sl_simp; (try rw [h0]); iexact HΦ

set_option maxHeartbeats 4000000 in
theorem xr_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {w : BitVec 64}
    {bs : List Byte} (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = x 2 - 16)
    (hy : ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 11 → y j = x j) (hn : (y 11).toNat = xmSize (x 11)) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 160) 18 -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 w -∗
      ptsN (x 2 - 16 + 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      oldBlk (x 10) bs -∗ xrK x f os bs Φ -∗ WP (AExpr.run ⟨&xrealloc+0x10#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs H0 H1 Hos HS He HA Hold K
  have hy10 : y 10 = x 10 := hy 10 (by decide) (by decide) (by decide)
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 160) (b := x 2 - 96) 8 10 (by bv_omega)).1 $$ Hs
  sl_step Hc
  iapply realloc_spec _ f os (by sl_simp; try exact hy0) (by sl_simp; try exact hy3)
    (by sl_simp; rw [hy2]; bv_omega) bs $$ Hc Hos He HA [H6] [Hold]
  · sl_simp; rw [hy2, show x 2 - 16 - 80 = x 2 - 96 by bv_omega]; iexact H6
  · sl_simp; rw [hy10]; iexact Hold
  iintro %x' %hc Hm HA H6 Hos He
  have h2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide)]; sl_simp; try exact hy2
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hy0
  have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; try exact hy3
  sl_simp
  sl_step Hc
  sl_cases hz
  · sl_step Hc
    ihave Hs := (slots_split (a := x 2 - 160) (b := x 2 - 96) 8 10 (by bv_omega)).2 $$ [Hs H6]
    · iframe Hs; rw [hy2, show x 2 - 16 - 80 = x 2 - 96 by bv_omega]; iexact H6
    iapply oom_part (Φ := Φ) (by sl_simp; try exact h0) (by sl_simp; exact h3)
      (by sl_simp; rw [h2]; bv_omega) hpm $$ Hc HR [Hs] Hos HS HΦ
    sl_simp; rw [h2, show x 2 - 16 - 144 = x 2 - 160 by bv_omega]; iexact Hs
  ihave Hm : iprop(⌜x' 10 = y 10 ∧ (y 11).toNat ≤ bs.length⌝ ∗ oldBlk (y 10) bs ∨
      mblock (x' 10) (y 11).toNat (bs ++ List.replicate ((y 11).toNat - bs.length) 0)) $$ [Hm]
  · icases Hm with (⟨(%hm | %hm), Hold⟩ | Hm)
    · exact absurd hm hz
    · ileft; iframe Hold; ipureintro; exact hm
    · iright; iexact Hm
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz'
  have hcz : Clobbers x z callerSaved := by
    intro j hj
    rw [← hz']
    by_cases a1 : j = 1
    · subst a1; sl_simp
    by_cases a2 : j = 2
    · subst a2; sl_simp; rw [h2]; bv_omega
    simp only [updX, a1, a2, _root_.false_and, if_false]
    rw [hc j hj]
    simp only [updX, a1, _root_.false_and, if_false]
    exact hy j a1 a2 (by rintro rfl; exact hj (by decide))
  have hz10 : z 10 = x' 10 := by rw [← hz']; sl_simp
  iapply K $$ %z %hcz [Hm] HA [Hs H6 H0 H1] Hos HS He
  · rw [hz10, ← hn, ← hy10]; iexact Hm
  · iapply (slots_split (a := x 2 - 160) (b := x 2 - 16) 18 2 (by bv_omega)).2
    isplitl [Hs H6]
    · iapply (slots_split (a := x 2 - 160) (b := x 2 - 96) 8 10 (by bv_omega)).2
      iframe Hs; rw [hy2, show x 2 - 16 - 80 = x 2 - 96 by bv_omega]; iexact H6
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
    iempintro

set_option maxHeartbeats 4000000 in

spec_holds xrealloc_spec := by
  iintro #Hc #HR #HΦ Hs Hos HS He HA Hold K
  ihave ⟨Hs, H2⟩ := (slots_split (a := x 2 - 160) (b := x 2 - 16) 18 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, H2⟩ := slots_succ.1 $$ H2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases h11
  · sl_regs y hy
    iapply xr_tail (y := y) (w := w0) hsp hpm (by rw [← hy]; sl_simp; try exact hx0)
      (by rw [← hy]; sl_simp; try exact hgp) (by rw [← hy]; sl_simp; bv_omega)
      (fun j a1 a2 a3 => by rw [← hy]; simp [updX, a2])
      (by rw [← hy]; simp [updX, xmSize]; intro h; exact absurd h h11)
      $$ Hc HR HΦ Hs [H0] [H1] Hos HS He HA Hold K
    · sl_simp; iexact H0
    · sl_simp; iexact H1
  · sl_step Hc
    sl_regs y hy
    iapply xr_tail (y := y) (w := w0) hsp hpm (by rw [← hy]; sl_simp; try exact hx0)
      (by rw [← hy]; sl_simp; try exact hgp) (by rw [← hy]; sl_simp; bv_omega)
      (fun j a1 a2 a3 => by rw [← hy]; simp [updX, a2, a3])
      (by rw [← hy]; simp [updX, xmSize]; intro h; exact absurd h h11)
      $$ Hc HR HΦ Hs [H0] [H1] Hos HS He HA Hold K
    · sl_simp; iexact H0
    · sl_simp; iexact H1

omit G in
theorem FKeep.upd {f g : Nat → BitVec 64} (h : FKeep f g) (v : BitVec 64) : FKeep f (updF g 15 v) := by
  intro r hr; simp only [updF]; rw [if_neg (by omega)]; exact h r hr

/-- Tail of `mk_number` at `40008394`: return `a5` unless it collides with the tag space. -/
theorem mkn_394 {x y f g : Nat → BitVec 64} {Φ : Byte → IP} (hy0 : y 0 = 0) (hy1 : y 1 = x 1)
    (hc : Clobbers x y callerSaved) (hg : FKeep f g) (h15 : y 15 = f 10)
    (hE : Bc.FpExact → ∀ v, Bc.Exact53 v → f 10 = Bc.dblOfInt v → ¬ Bc.IsI32 v) :
    ⊢ textCode -∗ mkK x f Φ -∗ WP (AExpr.run ⟨&mk_number+0x40#64, y, g⟩) {{ Φ }} := by
  iintro #Hc K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hy1]
    iapply K $$ %_ %g
    ipureintro
    refine ⟨Clobbers.trans hc (by unfold callerSaved; clobbers), hg, .inl ?_,
      fun hF v hv hd => ?_⟩
    · sl_simp; decide
    · have := Bc.lt_canon v hv
      sl_simp at hb; rw [h15, hd] at hb; exfalso; bv_decide
  · sl_step Hc
    rw [hy1]
    iapply K $$ %_ %g
    ipureintro
    refine ⟨Clobbers.trans hc (by unfold callerSaved; clobbers), hg, .inl ?_,
      fun hF v hv hd => ⟨.inr ?_, fun hi => (hE hF v hv hd hi).elim⟩⟩
    · sl_simp
      simpa [updX] using hb
    · sl_simp; rw [h15, hd]

/-- Tail of `mk_number` at `400083c8`: box the int32 in `a0`. -/
theorem mkn_3c8 {x y f g : Nat → BitVec 64} {Φ : Byte → IP} (hy0 : y 0 = 0) (hy1 : y 1 = x 1)
    (hc : Clobbers x y callerSaved) (hg : FKeep f g)
    (hE : Bc.FpExact → ∀ v, Bc.Exact53 v → f 10 = Bc.dblOfInt v →
      Bc.IsI32 v ∧ (y 10).setWidth 32 = BitVec.ofInt 32 v) :
    ⊢ textCode -∗ mkK x f Φ -∗ WP (AExpr.run ⟨&mk_number+0x74#64, y, g⟩) {{ Φ }} := by
  iintro #Hc K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [hy1]
  iapply K $$ %_ %g
  ipureintro
  refine ⟨Clobbers.trans hc (by unfold callerSaved; clobbers), hg, .inr ?_, fun hF v hv hd => ?_⟩
  · sl_simp
    bv_decide
  · refine ⟨.inl ⟨(hE hF v hv hd).1, ?g⟩, fun _ => ?g⟩
    rw [← (hE hF v hv hd).2]; sl_simp; unfold Bc.mkInt; bv_decide

set_option hygiene false in
/-- A `mk_number` path that the double of an int32 does not take. -/
local macro "mk_no" : tactic => `(tactic| (
  intro hF v _ hd hv
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hF.mk_facts hv
  simp only [hd, e1, e2, e3, e4, e5, Bc.extract_sext] at *
  simp at *
  try exact absurd (e6 b5) (by simpa using b6)))
set_option hygiene false in
/-- The `NaN` path, which the double of an integer does not take. -/
local macro "mk_nan" : tactic => `(tactic| (
  intro hF v hv hd
  have e5 := hF.feq_self hv
  simp only [hd, e5] at *
  simp at *))
set_option hygiene false in
/-- The `mk_number` path that the double of an int32 takes. -/
local macro "mk_yes" : tactic => `(tactic| (
  intro hF v hv hd
  have hi := hF.i32_of_le hv (by simpa [hd] using b1) (by simpa [hd] using b3)
  obtain ⟨-, -, e3, -⟩ := hF.mk_facts hi
  refine ⟨hi, ?_⟩
  simp only [hd, e3, updX]
  simp
  try (generalize BitVec.ofInt 32 v = w; bv_decide)))

spec_holds mk_number_spec := by
  iintro #Hc #⟨#H1, #H2⟩ K
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases b1
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases b2
    · iapply mkn_394 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
        (by unfold callerSaved; clobbers) ((FKeep.rfl').upd _) (by sl_simp) (by mk_no) $$ Hc K
    · sl_step Hc
      iapply K $$ %_ %_
      ipureintro
      refine ⟨by unfold callerSaved; clobbers, (FKeep.rfl').upd _, .inl ?_, by mk_nan⟩
      sl_simp; decide
  sl_step Hc
  sl_step Hc with H2
  sl_step Hc
  sl_step Hc
  sl_cases b3
  · iapply mkn_394 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
      (by unfold callerSaved; clobbers) (((FKeep.rfl').upd _).upd _) (by sl_simp) (by mk_no) $$ Hc K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases b4
  · iapply mkn_394 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
      (by unfold callerSaved; clobbers) ((((FKeep.rfl').upd _).upd _).upd _) (by sl_simp) (by mk_no) $$ Hc K
  sl_step Hc
  sl_cases b5
  · iapply mkn_3c8 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
      (by unfold callerSaved; clobbers) ((((FKeep.rfl').upd _).upd _).upd _) (by mk_yes) $$ Hc K
  sl_step Hc
  sl_cases b6
  · iapply mkn_3c8 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
      (by unfold callerSaved; clobbers) ((((FKeep.rfl').upd _).upd _).upd _) (by mk_yes) $$ Hc K
  iapply mkn_394 (x := x) (f := f) (by sl_simp; try exact hx0) (by sl_simp)
    (by unfold callerSaved; clobbers) ((((FKeep.rfl').upd _).upd _).upd _) (by sl_simp) (by mk_no) $$ Hc K

set_option maxHeartbeats 8000000 in

spec_holds js_error_spec := by
  iintro #Hc #HF #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩
    HB HSs Hbn Hd HΦ
  obtain ⟨ho, he, hpo, hpe⟩ := hout
  ihave ⟨HL, Hs⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 112) 156 14 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs'⟩ := (slots_split (a := x 2 - 112) (b := x 2 - 56) 7 7 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w6, H6⟩, -⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w7, H7⟩, Hs⟩ := slots_succ.1 $$ Hs'
  ihave ⟨⟨%w8, H8⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w9, H9⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w10, H10⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w11, H11⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w12, H12⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w13, H13⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpo
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have hy2 : y 2 = x 2 - 112 := by rw [← hy]; sl_simp; bv_omega
  ihave ⟨HL, HT⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 176) 148 8 (by bv_omega)).1 $$ HL
  iapply fflush_spec (x := y) (by rw [← hy]; sl_simp; try exact hx0) (by rw [hy2]; bv_omega)
    (by rw [← hy]; sl_simp; exact hpo) (fun _ => ho) $$ Hc [HT] Hos [HFo]
  · rw [hy2, show x 2 - 112 - 64 = x 2 - 176 by bv_omega]; iexact HT
  · rw [← hy]; sl_simp; iexact HFo
  iintro %os1 %x1 %⟨hc1, hs1⟩ HT Hos HFo
  have hy1 : y 1 = &js_error+0x40#64 := by rw [← hy]; sl_simp
  have hy10 : y 10 = po := by rw [← hy]; sl_simp
  have h12 : x1 2 = x 2 - 112 := by rw [hc1 2 (by decide), hy2]
  have h10 : x1 0 = 0 := by rw [hc1 0 (by decide), ← hy]; sl_simp; try exact hx0
  have h13 : x1 3 = gpAddr := by rw [hc1 3 (by decide), ← hy]; sl_simp; try exact hgp
  have h19 : x1 9 = x 10 := by rw [hc1 9 (by decide), ← hy]; sl_simp
  rw [hy1, hy10]; sl_simp
  ihave HL := (slots_split (a := x 2 - 1360) (b := x 2 - 176) 148 8 (by bv_omega)).2 $$ [HL HT]
  · iframe HL; rw [hy2, show x 2 - 112 - 64 = x 2 - 176 by bv_omega]; iexact HT
  ihave ⟨HL, HT⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 240) 140 16 (by bv_omega)).1 $$ HL
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  icases HR with ⟨-, #HU⟩
  iapply fwrite_spec (bs := uncMsg) (fd := fe) (by sl_simp; try exact h10) (by sl_simp; rw [h12]; bv_omega)
    (he.of_same hs1) (by sl_simp; rfl) hpm $$ Hc [HT] Hos [HFe] []
  · sl_simp; rw [h12, show x 2 - 112 - 128 = x 2 - 240 by bv_omega]; iexact HT
  · sl_simp; iexact HFe
  · sl_simp; iexact HU
  iintro %os2 %x2 %pos2 %⟨hc2, hs2⟩ HT Hos HFe -
  sl_simp
  have h22 : x2 2 = x 2 - 112 := by rw [hc2 2 (by decide)]; sl_simp; exact h12
  have h20 : x2 0 = 0 := by rw [hc2 0 (by decide)]; sl_simp; try exact h10
  have h23 : x2 3 = gpAddr := by rw [hc2 3 (by decide)]; sl_simp; exact h13
  have h29 : x2 9 = x 10 := by rw [hc2 9 (by decide)]; sl_simp; exact h19
  have h28 : x2 8 = x 8 := by rw [hc2 8 (by decide)]; sl_simp; rw [hc1 8 (by decide), ← hy]; sl_simp
  ihave HL := (slots_split (a := x 2 - 1360) (b := x 2 - 240) 140 16 (by bv_omega)).2 $$ [HL HT]
  · iframe HL; rw [h12, show x 2 - 112 - 128 = x 2 - 240 by bv_omega]; iexact HT
  sl_step Hc
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  obtain ⟨mr, hV, hmr⟩ := hV
  iapply vfprintf_spec (fs := fs) (ss := ss) (m := mr) (args := [x 11, x 12, x 13, x 14, x 15, x 16, x 17])
    (dqa := .own 1) (pa := rwPerm) (by sl_simp; try exact h20) (by sl_simp; rw [h22]; bv_omega)
    (by sl_simp; bv_omega) hpf rfl h0 hmr hfs pm hpm ⟨mr, hV, le_refl _⟩ (by sl_simp; exact hpe)
    (he.of_same (hs1.trans hs2)) (by sl_simp; rw [h22]; bv_omega)
    $$ Hc HF [HL] Hos [HFe] [HB] [H7 H8 H9 H10 H11 H12 H13] HSs Hbn Hd
  · sl_simp; rw [h22, show x 2 - 112 - 1248 = x 2 - 1360 by bv_omega]; iexact HL
  · sl_simp; iexact HFe
  · sl_simp; rw [h29]; iexact HB
  · sl_simp
    rw [show x 2 + 18446744073709551504#64 + 56#64 = x 2 - 56 by bv_omega]
    simp only [argsAt]
    iframe H7 H8 H9 H10 H11 H12 H13
  iintro %os3 %x3 %f3 %⟨hc3, -, hs3⟩ HL Hos ⟨%fd, %u, %af, %pos, %hfd, HFe⟩ HB HA HSs Hbn Hd
  sl_simp
  have h32 : x3 2 = x 2 - 112 := by rw [hc3 2 (by decide)]; sl_simp; exact h22
  have h30 : x3 0 = 0 := by rw [hc3 0 (by decide)]; sl_simp; try exact h20
  have h33 : x3 3 = gpAddr := by rw [hc3 3 (by decide)]; sl_simp; exact h23
  ihave ⟨HL, HT⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 256) 138 18 (by bv_omega)).1 $$ [HL]
  · rw [h22, show x 2 - 112 - 1248 = x 2 - 1360 by bv_omega]; iexact HL
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  iapply fputc_spec (fd := fd) (by sl_simp; try exact h30) (by sl_simp; rw [h32]; bv_omega)
    (hfd.of_same hs3) $$ Hc [HT] Hos [HFe]
  · sl_simp; rw [h32, show x 2 - 112 - 144 = x 2 - 256 by bv_omega]; iexact HT
  · sl_simp; iexact HFe
  iintro %os4 %x4 %pos4 %⟨hc4, hs4⟩ HT Hos HFe
  sl_simp
  have h42 : x4 2 = x 2 - 112 := by rw [hc4 2 (by decide)]; sl_simp; exact h32
  have h40 : x4 0 = 0 := by rw [hc4 0 (by decide)]; sl_simp; try exact h30
  have h43 : x4 3 = gpAddr := by rw [hc4 3 (by decide)]; sl_simp; exact h33
  sl_step Hc
  sl_step Hc
  ihave HL := (slots_split (a := x 2 - 1360) (b := x 2 - 256) 138 18 (by bv_omega)).2 $$ [HL HT]
  · iframe HL; iapply slots_mv (by bv_omega) $$ HT
  ihave ⟨-, HL⟩ := (slots_split (a := x 2 - 1360) (b := x 2 - 192) 146 10 (by bv_omega)).1 $$ HL
  have hs := hs1.trans (hs2.trans (hs3.trans hs4))
  iapply libc_exit_spec (by sl_simp; try exact h40) (by sl_simp; rw [h42]; bv_omega)
    (by sl_simp; exact h43) $$ Hc [HL] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; rw [h42, show x 2 - 112 - 80 = x 2 - 192 by bv_omega]; iexact HL
  · iexists po, pe, fo, uo, ao, fd, u, af, 0, pos4
    iframe Hpo Hpe HFo HFe
    ipureintro; exact ⟨ho.of_same hs, (hfd.of_same (hs3.trans hs4)), hpo, hpe⟩
  · sl_simp; (try rw [h40]); iexact HΦ

spec_holds js_error_lit := by
  iintro #Hc #HF #HR Hs Hos HS HB Hbn Hd HΦ
  iapply js_error_spec (ss := []) hx0 hgp hsp hsl hpm hpf h0 hfs ⟨_, by simpa using FmtS.lits (t := []) (ss := []) fs hp (.nil _), hfs⟩
    $$ Hc HF HR Hs Hos HS HB [] Hbn Hd HΦ
  simp only [strsAt]; iempintro

end SafeJIT.Sep
