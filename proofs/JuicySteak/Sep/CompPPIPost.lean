/-
`parse_prec_inner`: prefix and postfix `++`/`--`.
-/
import JuicySteak.Sep.CompPPIUn
import JuicySteak.Sep.CompIncOk

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-- `parse_prec_inner`'s frame at `400021a8`: `s2`-`s4`, `s7`, `s8` saved, `s9`-`s11` not yet. -/
abbrev piF1 (x : Nat → BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ (∃ a, sv (x 2 - 144) a) ∗ (∃ a, sv (x 2 - 136) a) ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ (∃ a, sv (x 2 - 104) a) ∗
    (∃ a, sv (x 2 - 96) a) ∗ (∃ a, sv (x 2 - 88) a) ∗ sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗
    sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

/-- The callee-saved registers not yet saved at `400021a8`. -/
def KeepS1 (x v : Nat → BitVec 64) : Prop := v 25 = x 25 ∧ v 26 = x 26 ∧ v 27 = x 27

section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length < 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `4000287c`: prefix `++`/`--` (`s1 = b`): consume it, parse the operand with `primary_postfix`
and emit the increment. -/
theorem pi_287c {v g : Nat → BitVec 64} {b : Nat} (R : PIR x v) (hF : FKeep f g) (hb : b ≤ 1)
    (h9 : v 9 = BitVec.ofNat 64 b) (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      piBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨0x4000287c#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, ⟨H6, A0, ⟨%a1, A1⟩, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20,
    S19, S18, S9, S8, S1⟩, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨-, K0, K1, K2, K3, K4, K5, -⟩ := tokAt_eq.1 $$ H1
  iapply pi_adv287c hx0 hgp hsp hsl hal hbs (o := o) (ln := ln) (t2 := t2) R
    $$ HC HΦ Hb Hlo H6 HW HV HL [K0 K1 K2 K3 K4 K5] H2
  · iexists _, _, _, _, _, _; iframe
  iintro %w %g1 %⟨hw, hg1, w10⟩ Hlo H6 HW HV HT
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by rw [← hy]; eclobu hw
  iapply pi_pp hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (g := g1) (e1 := e) (opn1 := opn)
    (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact w10) hn hI
    $$ HC HΦ Hb HPI Hlo HW HG HV [HT HX] HN [-]
  · iapply pSt_eq.2; iframe
  rw [show y 1 &&& 18446744073709551614#64 = 0x400028f8#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e2 %kd %i %⟨hy', hg', ok2, hlv⟩ Hlo HW HG HV HP HN
  have xA : Clobbers v y' (1 :: callerSaved) := cl_ext yA hy' (by decide)
  have x8 : y' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have x2 : y' 2 = x 2 - 192 := by rw [xA 2 (by decide)]; exact R.2.1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with A1
  all_goals try (rw [x2]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: 21 :: callerSaved) := by rw [← hz]; eclobu (xA.mono (by decide))
  obtain ⟨lk, li, li16, lk4, ll, lg⟩ := hlv
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  iapply pi_inc hx0 hgp hsp hsl hal hals hbs hsrc (y := z) (g := g') (e1 := e2) (opn1 := opn) (kd := kd)
    (i := i) (b := b) (pre := true) (by rw [zA 2 (by decide)]; exact R.2.1)
    (by rw [zA 0 (by decide)]; exact hv0) (by rw [zA 3 (by decide)]; exact hv3)
    (by rw [← hz]; sl_simp; exact x8) (by rw [← hz]; sl_simp; exact lk) (by rw [← hz]; sl_simp; exact li)
    li16 lk4 hb (by rw [← hz]; sl_simp; rw [xA 9 (by decide)]; exact h9)
    (by rw [← hz]; sl_simp; rw [xA 0 (by decide), hv0]; rfl)
    ok2.2.1 ll lg (fun h => by have := ok2.2.2.1; rw [h] at this; simp [lvW] at this; omega)
    $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show z 1 &&& 18446744073709551614#64 = 0x40002914#64 by rw [← hz]; sl_simp]
  iintro %z' %⟨hz', hk0, hB⟩ Hlo HW HV Hfs HE
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have okF := incr_ok ok2 ⟨li16, lk4, ll, lg⟩ hk0 hb hB hbd.2 hbd.1
  have uA : Clobbers v z' (1 :: 21 :: callerSaved) := cl_ext zA hz' (by decide)
  have u8 : z' 8 = x 10 := by rw [uA 8 (by decide)]; exact R.2.2
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [u8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uB : Clobbers v u (1 :: 21 :: callerSaved) := by rw [← hu]; eclobu uA
  iapply pi_229c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u) (g := g') (pir_cl R uB (by decide))
    (hF.trans (hg1.trans hg')) (by rw [← hu]; sl_simp; rw [hz' 21 (by decide), ← hz]; sl_simp) okF
    $$ HC HΦ Hb HPI [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1 HW HG HV HN K]
    [HL K0 K1 K2 K3 K4 K5 KD H2 Hfs HE Hcs Hlc]
  · simp only [piBd, piFr]; iframe
  iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
  · iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · iexists cs; iframe Hcs; ipureintro; rw [incr_nc]; exact hcs
  rw [okF.2.2.2, ← ok2.2.2.2]; iexact Hlc

set_option hygiene false in
/-- Fall through to `400021a8` after clobbering only `a3`-`a5`. -/
local macro "go21a8" : tactic => `(tactic| (
  sl_regs w hw
  have wA : Clobbers v w [13, 14, 15] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [13, 14, 15])
  iapply H21 w g (pir_cl R wA (by decide)) hF
    ⟨by rw [wA 25 (by decide)]; exact hK.1, by rw [wA 26 (by decide)]; exact hK.2.1,
     by rw [wA 27 (by decide)]; exact hK.2.2⟩ (by rw [wA 9 (by decide)]; exact h9)
    $$ HC HΦ Hb HPI Hlo HF1 HW HG HV HN K [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1))

set_option hygiene false in
/-- Save `s9`-`s11` and continue at `4000287c` (`s1 = b`). -/
local macro "go287c" b:term : tactic => `(tactic| (
  icases HF1 with ⟨H6, A0, A1, A2, A3, A4, ⟨%b27, S27⟩, ⟨%b26, S26⟩, ⟨%b25, S25⟩, S24, S23, S22, S21,
    S20, S19, S18, S9, S8, S1⟩
  sl_step Hc with S25
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S26
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S27
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [9, 13, 14, 15] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 13, 14, 15])
  iapply pi_287c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (b := $b) (pir_cl R wA (by decide)) hF
    (by omega) (by rw [← hw]; sl_simp; first | exact h9 | simp [R.r0 hx0]) hI
    $$ HC HΦ Hb HPI [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1 HW HG HV HN K]
      [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  · simp only [piBd, piFr]
    rw [← hK.1, ← hK.2.1, ← hK.2.2]
    iframe
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002844`: a punctuator: prefix `++` / `--`, or fall through to `primary_postfix`. -/
theorem pi_2844 {v g : Nat → BitVec 64}
    (H21 : ∀ v g, PIR x v → FKeep f g → KeepS1 x v → v 9 = 0 →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF1 x -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
        pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨0x400021a8#64, v, g⟩) {{ Φ }})
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (h9 : v 9 = 0) (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF1 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨0x40002844#64, v, g⟩) {{ Φ }} := by
  have h8 := R.2.2
  iintro #HC #HΦ #Hb #HPI Hlo HF1 HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K2a
  all_goals try (rw [h8]; try bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_cases hl
  · go21a8
  have hl2 : t1.len = 2 := by
    rw [R.r0 hx0] at hl
    have h2 : BitVec.ofNat 32 t1.len = 2#32 := by
      generalize BitVec.ofNat 32 t1.len = a at hl; generalize t1.line = c at hl; bv_decide
    have := congrArg BitVec.toNat h2
    simp at this; omega
  ihave ⟨%h0, #HS⟩ := (show cstrQ src .discard rwPerm bs ⊢
    iprop(⌜0 ∉ bs⌝ ∗ bytesQ src .discard rwPerm (bs ++ [0])) from .rfl) $$ Hb
  ihave ⟨#Hj0, -⟩ := bytesQ_read (bs ++ [0]) t1.off src (by simp; omega) $$ HS
  ihave ⟨#Hj1, -⟩ := bytesQ_read (bs ++ [0]) (t1.off + 1) src (by simp; omega) $$ HS
  sl_step Hc with K1
  all_goals try (rw [h8]; try bv_omega)
  sl_step Hc with Hj0
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hp0
  · sl_step Hc
    sl_step Hc
    sl_cases hm0
    · go21a8
    sl_step Hc with Hj1
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_cases hm1
    · go21a8
    go287c 0
  sl_step Hc with Hj1
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hp1
  · sl_step Hc
    sl_step Hc
    sl_cases hm0
    · go21a8
    exfalso; apply hm0; rw [R.r0 hx0] at hp0 ⊢
    generalize (bs ++ [0]).getD t1.off 0 = c at hp0 ⊢; bv_decide
  go287c 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002184`: save `s2`-`s4`, `s7`, `s8`; a punctuator may be a prefix `++` / `--`. -/
theorem pi_2184 {v g : Nat → BitVec 64}
    (H21 : ∀ v g, PIR x v → FKeep f g → KeepS1 x v → v 9 = 0 →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF1 x -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
        pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨0x400021a8#64, v, g⟩) {{ Φ }})
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v) (h9 : v 9 = 0) (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨0x40002184#64, v, g⟩) {{ Φ }} := by
  have h8 := R.2.2
  obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK
  iintro #HC #HΦ #Hb #HPI Hlo ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25,
    ⟨%b24, S24⟩, ⟨%b23, S23⟩, S22, S21, ⟨%b20, S20⟩, ⟨%b19, S19⟩, ⟨%b18, S18⟩, S9, S8, S1⟩
    HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [h8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc with S18
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S19
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S20
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S23
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S24
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [14, 15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [14, 15])
  have hK1 : KeepS1 x w := ⟨by rw [wA 25 (by decide)]; exact k25, by rw [wA 26 (by decide)]; exact k26,
    by rw [wA 27 (by decide)]; exact k27⟩
  have w9 : w 9 = 0 := by rw [wA 9 (by decide)]; exact h9
  ihave HF1 : piF1 x $$ [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1]
  · simp only [piF1]; rw [← k18, ← k19, ← k20, ← k23, ← k24]; iframe
  ihave HP : pSt (x 10) src bs s e ls $$ [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  · iapply pSt_eq.2; iframe HX
    iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  rw [← hw]
  sl_cases hp
  · rw [hw]
    iapply pi_2844 hx0 hgp hsp hsl hal hals hbs hsrc hn H21 (pir_cl R wA (by decide)) hF hK1 w9 hI
      $$ HC HΦ Hb HPI Hlo HF1 HW HG HV HN K HP
  rw [hw]
  iapply H21 w g (pir_cl R wA (by decide)) hF hK1 w9 $$ HC HΦ Hb HPI Hlo HF1 HW HG HV HN K HP

end pi

end JuicySteak.Sep
