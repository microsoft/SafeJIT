/-
`parse_prec_inner`: prefix and postfix `++`/`--`.
-/
import JuicySteak.Sep.CompPPIUn
import JuicySteak.Sep.CompIncOk

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

open Em

theorem LvOk.nl {r : BitVec 64} {e e' : Em} {kd : BitVec 32} {i : Nat} (h : LvOk r e kd i)
    (hn : e'.nlocals = e.nlocals) : LvOk r e' kd i := by
  obtain ⟨a, b, c, d, l, g⟩ := h
  exact ⟨a, b, c, d, fun k => hn ▸ l k, g⟩

/-- `load_lv` on top of `k` further slots. -/
theorem lvLoad_okK {e0 e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i k : Nat}
    (h : ExprOk e0 e opn (k + lvW kd)) (hlv : LvC e kd i)
    (hm : (lvLoad e kd i).maxSp ≤ 30000) (hL : (lvLoad e kd i).len ≤ 65535) :
    ExprOk e0 (lvLoad e kd i) opn (k + 1) := by
  obtain ⟨hi, hk, hl, hg⟩ := hlv
  obtain ⟨u1, u2, -, -⟩ := eff_u16 i
  have hu := u16l_u16b i (by omega)
  rcases hk with q | q | q | q | q <;> subst q
  · simpa [lvLoad, lvW] using h
  · simp only [lvLoad, if_true] at hm hL ⊢
    have := ins_ok h (by decide) (by decide) rfl u1 (Nat.zero_le _) hm hL (by nop)
      (fun _ => by rw [hu]; exact hl rfl) (by nop)
    simpa [lvW] using this
  · simp only [lvLoad, show ((2#32 : BitVec 32) = 1#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := ins_ok h (by decide) (by decide) rfl u2 (Nat.zero_le _) hm hL (by nop) (by nop)
      (fun _ => by rw [hu]; exact hg rfl)
    simpa [lvW] using this
  · simp only [lvLoad, show ((3#32 : BitVec 32) = 1#32) = False by decide,
      show ((3#32 : BitVec 32) = 2#32) = False by decide, if_false, if_true] at hm hL ⊢
    have := ins_ok h (by decide) (by decide) rfl (by decide) (by simp [lvW]) hm hL (by nop) (by nop)
      (by nop)
    simpa [lvW] using this
  · have h' : ExprOk e0 e opn (k + 1) := by simpa [lvW] using h
    exact lvLoad4_ok h' (by omega) hm hL

/-- `DUP2` (`emit_op_effect(c, 3, 2, 4)`). -/
theorem dup2_ok {e0 e : Em} {opn : List (Nat × Nat)} {k : Nat} (h : ExprOk e0 e opn k) (hk : 2 ≤ k)
    (hm : (e.emitOpEffect 3 2 4).maxSp ≤ 30000) (hL : (e.emitOpEffect 3 2 4).len ≤ 65535) :
    ExprOk e0 (e.emitOpEffect 3 2 4) opn (k + 2) := by
  have := ins_ok (args := []) h (op := 3) (by decide) (by decide) (by decide) (by decide) hk hm hL
    (by nop) (by nop) (by nop)
  rw [show k - 2 + 4 = k + 2 by omega] at this; exact this

/-- A binary operator on top of `k ≥ 2` slots. -/
theorem binK_ok {e0 e : Em} {opn : List (Nat × Nat)} {k op : Nat} (h : ExprOk e0 e opn k) (hk : 2 ≤ k)
    (ho : 8 ≤ op) (ho' : op ≤ 26)
    (hm : (e.emitOpEffect op 2 1).maxSp ≤ 30000) (hL : (e.emitOpEffect op 2 1).len ≤ 65535) :
    ExprOk e0 (e.emitOpEffect op 2 1) opn (k - 1) := by
  obtain ⟨f1, f2, f3, f4, -, -, f7, f8, f9, f10, f11⟩ := bin_eff ⟨op, by omega⟩ ho
  have := ins_ok (args := []) h f2 f3 f4.symm f1 hk hm hL
    (fun h => absurd h f7) (fun h => h.elim (absurd · f8) (absurd · f9))
    (fun h => h.elim (absurd · f10) (absurd · f11))
  rw [show k - 2 + 1 = k - 1 by omega] at this; exact this

variable [G : JuicyGS] [HG : HeapGS]

/-- `parse_prec_inner`'s frame at `400021a8`: `s2`-`s4`, `s7`, `s8` saved, `s9`-`s11` not yet. -/
abbrev piF1 (x : Nat → BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ (∃ a, sv (x 2 - 144) a) ∗ (∃ a, sv (x 2 - 136) a) ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ (∃ a, sv (x 2 - 104) a) ∗
    (∃ a, sv (x 2 - 96) a) ∗ (∃ a, sv (x 2 - 88) a) ∗ sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗
    sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

/-- The callee-saved registers not yet saved at `400021a8`. -/
def KeepS1 (x v : Nat → BitVec 64) : Prop := v 25 = x 25 ∧ v 26 = x 26 ∧ v 27 = x 27

/-- `piFr` with the lvalue `r` spilled at `56(sp)`. -/
abbrev piFrL (x : Nat → BitVec 64) (r : BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ (∃ a, sv (x 2 - 144) a) ∗ sv (x 2 - 136) r ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ sv (x 2 - 104) (x 27) ∗ sv (x 2 - 96) (x 26) ∗
    sv (x 2 - 88) (x 25) ∗ sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗
    sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗
    sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

/-- `piF1` with the lvalue `r` spilled at `56(sp)`. -/
abbrev piF2 (x : Nat → BitVec 64) (r : BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ (∃ a, sv (x 2 - 144) a) ∗ sv (x 2 - 136) r ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ (∃ a, sv (x 2 - 104) a) ∗
    (∃ a, sv (x 2 - 96) a) ∗ (∃ a, sv (x 2 - 88) a) ∗ sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗
    sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

/-- `piF1` with the lvalue `r` spilled at `48(sp)`. -/
abbrev piF3 (x : Nat → BitVec 64) (r : BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ sv (x 2 - 144) r ∗ (∃ a, sv (x 2 - 136) a) ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ (∃ a, sv (x 2 - 104) a) ∗
    (∃ a, sv (x 2 - 96) a) ∗ (∃ a, sv (x 2 - 88) a) ∗ sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗
    sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗
    sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `4000287c`: prefix `++`/`--` (`s1 = b`): consume it, parse the operand with `primary_postfix`
and emit the increment. -/
theorem pi_287c {v g : Nat → BitVec 64} {b : Nat} (R : PIR x v) (hF : FKeep f g) (hb : b ≤ 1)
    (h9 : v 9 = BitVec.ofNat 64 b) (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      piBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e ls -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x770#64, v, g⟩) {{ Φ }} := by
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
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x7ec#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e2 %kd %i %⟨hy', hg', ok2, hlv⟩ #HPN Hlo HW HG HV HP HN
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
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  iapply pi_inc hx0 hgp hsp hsl hal hals hbs hsrc (y := z) (g := g') (e1 := e2) (opn1 := opn) (kd := kd)
    (i := i) (b := b) (pre := true) (by rw [zA 2 (by decide)]; exact R.2.1)
    (by rw [zA 0 (by decide)]; exact hv0) (by rw [zA 3 (by decide)]; exact hv3)
    (by rw [← hz]; sl_simp; exact x8) (by rw [← hz]; sl_simp; exact lk) (by rw [← hz]; sl_simp; exact li)
    li16 lk4 hb (by rw [← hz]; sl_simp; rw [xA 9 (by decide)]; exact h9)
    (by rw [← hz]; sl_simp; rw [xA 0 (by decide), hv0]; rfl)
    ok2.2.1 ll lg (fun h => by have := ok2.2.2.1; rw [h] at this; simp [lvW] at this; omega)
    (fun h => by have := ok2.2.2.1; rw [h] at this; simp [lvW] at this; omega)
    $$ HC HΦ HPN HV Hlo HW Hfs HE [Hcs] [-]
  · unfold lvCs; iexact Hcs
  rw [show z 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x808#64 by rw [← hz]; sl_simp]
  iintro %z' %⟨hz', hk0, hB⟩ Hlo HW HV Hfs HE Hcs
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
  · unfold lvCs; iexact Hcs
  rw [okF.2.2.2.1, ← ok2.2.2.2.1]; iexact Hlc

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
        pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x94#64, v, g⟩) {{ Φ }})
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (h9 : v 9 = 0) (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF1 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x738#64, v, g⟩) {{ Φ }} := by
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
        pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x94#64, v, g⟩) {{ Φ }})
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v) (h9 : v 9 = 0) (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x70#64, v, g⟩) {{ Φ }} := by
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
  sl_step Hc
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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002988`: postfix `++`/`--` (`s1 = b`) on the lvalue `r` spilled at `56(sp)`: consume it and
emit the increment. -/
theorem pi_2988 {v g : Nat → BitVec 64} {b : Nat} {e2 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64}
    (R : PIR x v) (hF : FKeep f g) (hb : b ≤ 1) (h9 : v 9 = BitVec.ofNat 64 b)
    (ok2 : ExprOk e e2 opn (lvW kd)) (hlv : LvOk r e2 kd i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗
      piFrL x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e2 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x940#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  have h1 := ppW_ge n
  iintro #HC #HΦ #Hb #HPI Hlo #HPN ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20,
    S19, S18, S9, S8, S1⟩ HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨-, K0, K1, K2, K3, K4, K5, -⟩ := tokAt_eq.1 $$ H1
  iapply pi_adv2988 hx0 hgp hsp hsl hal hbs (o := o) (ln := ln) (t2 := t2) R
    $$ HC HΦ Hb Hlo H6 A1 HW HV HL [K0 K1 K2 K3 K4 K5] H2
  · iexists _, _, _, _, _, _; iframe
  iintro %w %g1 %⟨hw, hg1, w10, w11, w12, w13, w21⟩ Hlo H6 A1 HW HV HT
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: 21 :: callerSaved) := by rw [← hz]; eclobu hw
  obtain ⟨lk, li, li16, lk4, ll, lg⟩ := hlv
  ihave ⟨Hfs, HE, Hcs, Hlc⟩ := HX
  iapply pi_inc hx0 hgp hsp hsl hal hals hbs hsrc (y := z) (g := g1) (e1 := e2) (opn1 := opn) (kd := kd)
    (i := i) (b := b) (pre := false) (by rw [zA 2 (by decide)]; exact R.2.1)
    (by rw [zA 0 (by decide)]; exact hv0) (by rw [zA 3 (by decide)]; exact hv3)
    (by rw [← hz]; sl_simp; exact w10) (by rw [← hz]; sl_simp; rw [w11]; exact lk)
    (by rw [← hz]; sl_simp; rw [w11]; exact li)
    li16 lk4 hb (by rw [← hz]; sl_simp; rw [w12]; exact h9) (by rw [← hz]; sl_simp; exact w13)
    ok2.2.1 ll lg (fun h => by have := ok2.2.2.1; rw [h] at this; simp [lvW] at this; omega)
    (fun h => by have := ok2.2.2.1; rw [h] at this; simp [lvW] at this; omega)
    $$ HC HΦ HPN HV Hlo HW Hfs HE [Hcs] [-]
  · unfold lvCs; iexact Hcs
  rw [show z 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x9cc#64 by rw [← hz]; sl_simp]
  iintro %z' %⟨hz', hk0, hB⟩ Hlo HW HV Hfs HE Hcs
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
  iapply pi_229c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u) (g := g1) (pir_cl R uB (by decide))
    (hF.trans hg1) (by rw [← hu]; sl_simp; rw [hz' 21 (by decide), ← hz]; sl_simp; rw [w21]; rfl) okF
    $$ HC HΦ Hb HPI [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1 HW HG HV HN K]
    [HL K0 K1 K2 K3 K4 K5 KD H2 Hfs HE Hcs Hlc]
  · simp only [piBd, piFr]; iframe
  iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
  · iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · unfold lvCs; iexact Hcs
  rw [okF.2.2.2.1, ← ok2.2.2.2.1]; iexact Hlc

set_option hygiene false in
/-- Fall through to `400021c4` after clobbering only `a2`-`a4`. -/
local macro "go21c4" : tactic => `(tactic| (
  sl_regs w hw
  have wA : Clobbers v w [12, 13, 14] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [12, 13, 14])
  iapply H21 w g e2 kd i r (pir_cl R wA (by decide)) hF
    ⟨by rw [wA 25 (by decide)]; exact hK.1, by rw [wA 26 (by decide)]; exact hK.2.1,
     by rw [wA 27 (by decide)]; exact hK.2.2⟩ ok2 hlv
    $$ HC HΦ Hb HPI Hlo HPN HF2 HW HG HV HN K [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1))

set_option hygiene false in
/-- Save `s9`-`s11` and continue at `40002988` (`s1 = b`). -/
local macro "go2988" b:term : tactic => `(tactic| (
  icases HF2 with ⟨H6, A0, A1, A2, A3, A4, ⟨%b27, S27⟩, ⟨%b26, S26⟩, ⟨%b25, S25⟩, S24, S23, S22, S21,
    S20, S19, S18, S9, S8, S1⟩
  sl_step Hc with S25
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S26
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S27
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [9, 12, 13, 14] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 12, 13, 14])
  iapply pi_2988 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (b := $b) (pir_cl R wA (by decide)) hF
    (by omega) (by rw [← hw]; sl_simp; first | exact h9 | simp [R.r0 hx0]) ok2 hlv
    $$ HC HΦ Hb HPI Hlo HPN [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV HN K
      [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  · simp only [piFrL]
    rw [← hK.1, ← hK.2.1, ← hK.2.2]
    iframe
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002950`: after an lvalue, a punctuator: postfix `++` / `--`, or continue at `400021c4`. -/
theorem pi_2950 {v g : Nat → BitVec 64} {e2 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64}
    (H21 : ∀ v g e2 kd i r, PIR x v → FKeep f g → KeepS1 x v → ExprOk e e2 opn (lvW kd) →
      LvOk r e2 kd i →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗ piF2 x r -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
        pSt (x 10) src bs s e2 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0xb0#64, v, g⟩) {{ Φ }})
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (h9 : v 9 = 0)
    (ok2 : ExprOk e e2 opn (lvW kd)) (hlv : LvOk r e2 kd i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗ piF2 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e2 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x908#64, v, g⟩) {{ Φ }} := by
  have h8 := R.2.2
  iintro #HC #HΦ #Hb #HPI Hlo #HPN HF2 HW HG HV HN K HP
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
  · go21c4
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
    · go21c4
    sl_step Hc with Hj1
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_cases hm1
    · go21c4
    go2988 0
  sl_step Hc with Hj1
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hp1
  · sl_step Hc
    sl_step Hc
    sl_cases hm0
    · go21c4
    exfalso; apply hm0; rw [R.r0 hx0] at hp0 ⊢
    generalize (bs ++ [0]).getD t1.off 0 = c at hp0 ⊢; bv_decide
  go2988 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `400021a8`: parse a primary with `primary_postfix`, spill the lvalue; a postfix `++` / `--` may
follow. -/
theorem pi_21a8 {v g : Nat → BitVec 64}
    (H21 : ∀ v g e2 kd i r, PIR x v → FKeep f g → KeepS1 x v → ExprOk e e2 opn (lvW kd) →
      LvOk r e2 kd i →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗ piF2 x r -∗
        rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
        pSt (x 10) src bs s e2 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0xb0#64, v, g⟩) {{ Φ }})
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (h9 : v 9 = 0) (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF1 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x94#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI Hlo ⟨H6, A0, ⟨%a1, A1⟩, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20,
    S19, S18, S9, S8, S1⟩ HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10] := by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10])
  iapply pi_pp hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (g := g) (e1 := e) (opn1 := opn)
    (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact R.2.2) hn hI
    $$ HC HΦ Hb HPI Hlo HW HG HV HP HN [-]
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x9c#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e2 %kd %i %⟨hy', hg', ok2, hlv⟩ #HPN Hlo HW HG HV HP HN
  have xA : Clobbers v y' (1 :: callerSaved) := cl_ext (yA.mono (by decide)) hy' (by decide)
  have x8 : y' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have x2 : y' 2 = x 2 - 192 := by rw [xA 2 (by decide)]; exact R.2.1
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc
  all_goals try (rw [x8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc with A1
  all_goals try (rw [x2]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w (1 :: 20 :: callerSaved) := by rw [← hw]; eclobu (xA.mono (by decide))
  have hK1 : KeepS1 x w := ⟨by rw [wA 25 (by decide)]; exact hK.1, by rw [wA 26 (by decide)]; exact hK.2.1,
    by rw [wA 27 (by decide)]; exact hK.2.2⟩
  have w9 : w 9 = 0 := by rw [wA 9 (by decide)]; exact h9
  have hlv' : LvOk (w 10) e2 kd i := by rw [← hw]; sl_simp; exact hlv
  ihave HF2 : piF2 x (w 10) $$ [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1]
  · rw [← hw]; sl_simp; simp only [piF2, sv]; iframe
  ihave HP : pSt (x 10) src bs s e2 ls $$ [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  · iapply pSt_eq.2; iframe HX
    iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  rw [← hw]
  sl_cases hp
  · rw [hw]
    iapply pi_2950 hx0 hgp hsp hsl hal hals hbs hsrc hn H21 (pir_cl R wA (by decide)) (hF.trans hg') hK1 w9 ok2 hlv'
      $$ HC HΦ Hb HPI Hlo HPN HF2 HW HG HV HN K HP
  rw [hw]
  iapply H21 w g' e2 kd i (w 10) (pir_cl R wA (by decide)) (hF.trans hg') hK1 ok2 hlv'
    $$ HC HΦ Hb HPI Hlo HPN HF2 HW HG HV HN K HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `4000280c`: restore the registers and tail-call `store_lv` on the lvalue spilled at `48(sp)`. -/
theorem pi_280c {v g : Nat → BitVec 64} {e3 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW kd + 1))
    (hlv : LvOk r e3 kd i) (k0 : kd ≠ 0#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ piLo x n -∗ □ lvPN kd i -∗ piF3 x r -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e3 ls -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x700#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hR, h2, h8⟩ := R
  have hv0 : v 0 = 0 := (hR 0 (by decide)).trans hx0
  have hv3 : v 3 = gpAddr := (hR 3 (by decide)).trans hgp
  have h1 := ppW_ge n
  have h1' := ppW_le n
  iintro #HC #HΦ Hlo #HPN ⟨H6, A0, A1, A2, A3, A4, ⟨%a27, S27⟩, ⟨%a26, S26⟩, ⟨%a25, S25⟩, S24, S23, S22, S21,
    S20, S19, S18, S9, S8, S1⟩ HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with A0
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
  sl_step Hc with S1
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
    · rw [h2]; bv_omega
    · exact hK.1
    · exact hK.2.1
    · exact hK.2.2
  have w2 : w 2 = x 2 := hC 2 (by decide)
  have w10 : w 10 = x 10 := by rw [← hw]; sl_simp; exact h8
  have w11 : w 11 = r := by rw [← hw]; sl_simp
  have w1 : w 1 = x 1 := hC 1 (by decide)
  obtain ⟨lk, li, li16, lk4, ll, lg⟩ := hlv
  have hs1 := hok.2.2.1
  ihave HS := pi_lo_frame hsl $$ Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1]
  · iapply pi_frame; iframe
  ihave ⟨HS, HT⟩ := (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * ppW n)) (b := w 2 - 1584) 198
    (by omega) (by rw [w2]; bv_omega)).1 $$ HS
  ihave ⟨HT', Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  iapply store_lv_spec (x := w) (f := g) (e := e3) (kd := kd) (i := i) (by rw [hC 0 (by decide)]; exact hx0)
    (by rw [hC 3 (by decide)]; exact hgp) (by rw [w2]; exact hsp) (by rw [w2]; omega)
    (by rw [w10]; exact hal) hals (by rw [w11]; exact lk) (by rw [w11]; exact li) li16
    (by omega) (fun h => by subst h; simp [lvW] at hs1; omega)
    (fun h => by subst h; simp [lvW] at hs1; omega)
    $$ HC HΦ HPN HV HT HW [Hfs] [HE] [Hcs] [HS HG HN K HT' Hlc]
  · rw [w10]; iexact Hfs
  · iexact HE
  · unfold lvCs; iexact Hcs
  iintro %x' %hx' HT HW HV Hfs HE Hcs
  rw [w10] at *
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have okF := lvStore_ok hok ⟨li16, lk4, ll, lg⟩ k0 (by omega)
    (fun h => by subst h; simp [lvW]) (fun h => by subst h; simp [lvW]) hbd.2 hbd.1
  rw [show lvW kd + 1 - lvW kd = 1 by omega] at okF
  rw [w1]
  iapply K $$ %x' %g %(lvStore e3 kd i) %⟨hC.trans hx', hF, okF⟩ [HS HT] HW HG HV
    [HT' Hfs HE Hcs Hlc] HN
  · iapply (slots_split_top (a := x 2 - BitVec.ofNat 64 (8 * ppW n)) (b := w 2 - 1584) 198
      (by omega) (by rw [w2]; bv_omega)).2; iframe
  iapply pSt_eq.2; iframe HT'
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · unfold lvCs; iexact Hcs
  rw [okF.2.2.2.1, ← hok.2.2.2.1]; iexact Hlc

end pi

end JuicySteak.Sep
