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

end pi

end JuicySteak.Sep
