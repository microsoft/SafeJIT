/-
`parse_prec_inner`: the binary operator scan and the operator loop head.
-/
import SafeJIT.RV.Sep.Intf.CompPPIScan
import SafeJIT.RV.Sep.Intf.CompPPIOp

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [Holds SafeJIT.Sep.pi_2344.Stmt]
variable [Holds SafeJIT.Sep.pi_ret.Stmt]
variable [Holds SafeJIT.Sep.strlen_spec.Stmt]
variable [Holds SafeJIT.Sep.strncmp_spec.Stmt]
open Em

/-- The registers of the binary operator scan at `400022c0`, at operator `i`. -/
def SCI (x f v g : Nat → BitVec 64) (e e' : Em) (opn : List (Nat × Nat)) (i : Nat) : Prop :=
  PIL x f v g e e' opn ∧ i < 22 ∧ v 9 = &binops+0x10#64 + BitVec.ofNat 64 (16 * i) ∧
    v 19 = BitVec.ofNat 64 i ∧ v 18 = binP i

omit G HG in
theorem sci_cl {x f v w g : Nat → BitVec 64} {e e' : Em} {opn : List (Nat × Nat)} {i : Nat}
    (h : SCI x f v g e e' opn i) (hc : Clobbers v w (1 :: callerSaved)) : SCI x f w g e e' opn i :=
  ⟨pil_cl h.1 hc (by decide), h.2.1, by rw [hc 9 (by decide)]; exact h.2.2.1,
    by rw [hc 19 (by decide)]; exact h.2.2.2.1, by rw [hc 18 (by decide)]; exact h.2.2.2.2⟩

section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400022c4`: advance to the next binary operator; at the null sentinel, return. -/
theorem pi_c4 {v g : Nat → BitVec 64} {e' : Em} {i : Nat} (hc : SCI x f v g e e' opn i)
    (IH : i + 1 < 22 → ∀ v', SCI x f v' g e e' opn (i + 1) →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
        □ piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
        pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x1ac#64, v', g⟩) {{ Φ }}) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      □ piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x1b0#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hL, hi, h9, h19, h18⟩ := hc
  obtain ⟨R, hF, h21, h23, h20, h25, h24, hok⟩ := id hL
  have hv0 := R.r0 hx0
  iintro #HC #HΦ #Hb #HPI #IH HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  have ha : &binops#64 + BitVec.ofNat 64 (16 * (i + 1)) = v 9 := by
    rw [h9]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  ihave #HE := (show roImg pm ⊢ ptsN (v 9) .discard pm 8 (binP (i + 1)) from
    ha ▸ bin_tbl (i + 1) (by omega)) $$ HI
  sl_step Hc with HE
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases e0
  all_goals try rw [hv0] at e0
  · have hi1 : i + 1 < 22 := by
      rcases Nat.lt_or_ge (i + 1) 22 with h | h
      · exact h
      · exact absurd (by rw [show i + 1 = 22 by omega]; rfl) e0
    sl_regs w hw
    have wA : Clobbers v w [9, 18, 19] := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 18, 19])
    iapply IH hi1 w ⟨pil_cl hL wA (by decide), hi1,
      by rw [← hw]; sl_simp; rw [h9]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega,
      by rw [← hw]; sl_simp; rw [h19]; exact add1 (by omega),
      by rw [← hw]; sl_simp⟩ $$ HC HΦ Hb HPI IH HB HP
  have hi1 : i + 1 = 22 := by
    rcases Nat.lt_or_ge (i + 1) 22 with h | h
    · exact absurd (Classical.not_not.1 e0) (bin_facts (i + 1) h).2.2.2.2.1
    · omega
  sl_regs w hw
  have wA : Clobbers v w [9, 18, 19] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 18, 19])
  iapply pi_ret hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (pir_cl R wA (by decide)) hF hok
    $$ Hc HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400022c0`: if the token is a punctuator, compare it with binary operator `i`. -/
theorem pi_c0 {v g : Nat → BitVec 64} {e' : Em} {i : Nat} (hc : SCI x f v g e e' opn i)
    (H4 : ∀ v', SCI x f v' g e e' opn i →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
        □ piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
        pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x1b0#64, v', g⟩) {{ Φ }}) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      □ piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x1ac#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hL, hi, h9, h19, h18⟩ := id hc
  obtain ⟨R, hF, h21, h23, h20, h25, h24, hok⟩ := id hL
  obtain ⟨-, -, -, -, -, hp2, hp12, -⟩ := bin_facts i hi
  have hv0 := R.r0 hx0
  have h8 := R.2.2
  iintro #HC #HΦ #Hb #HPI #IH HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  sl_step Hc
  sl_cases e0
  rotate_left
  · sl_regs w hw
    have wA : Clobbers v w (1 :: callerSaved) := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
    iapply H4 w (sci_cl hc wA) $$ HC HΦ Hb HPI IH HB HP
  ihave #HS := bin_str (pm := pm) i hi $$ HI
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u [1, 10] := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10])
  iapply strlen_spec u g .discard pm hpm (bin i) (by rw [uA 0 (by decide)]; exact hv0) Φ $$ Hc [] [-]
  · rw [show u 10 = binP i by rw [← hu]; sl_simp; exact h18]; iexact HS
  iintro - %x3 %⟨hc3, -⟩
  rw [show u 1 &&& ~~~1#64 = &parse_prec_inner+0x204#64 by rw [← hu]; sl_simp; try rfl]
  have xA : Clobbers v x3 (1 :: callerSaved) := (uA.mono (by decide)).trans (hc3.mono (by decide))
  have x8 : x3 8 = x 10 := by rw [xA 8 (by decide)]; exact h8
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc
  all_goals try (rw [x8]; try bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_cases e1
  · sl_regs w hw
    have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu xA
    iapply H4 w (sci_cl hc wA) $$ HC HΦ Hb HPI IH HB [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
    iapply pSt_eq.2; iframe HX
    iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  sl_step Hc
  all_goals try (rw [x8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply strncmp_spec z g .discard .discard rwPerm pm rfl hpm (bs.drop t1.off) (bin i)
    (by rw [zA 0 (by decide)]; exact hv0) Φ $$ Hc [] [] [-]
  · rw [show z 10 = src + BitVec.ofNat 64 t1.off by rw [← hz]; sl_simp]
    iapply cstr_dropQ t1.off (by omega); iexact Hb
  · rw [show z 11 = binP i by rw [← hz]; sl_simp; rw [xA 18 (by decide)]; exact h18]; iexact HS
  iintro - - %x4 %⟨hc4, -⟩
  rw [show z 1 &&& ~~~1#64 = &parse_prec_inner+0x21c#64 by rw [← hz]; sl_simp; try rfl]
  have yA : Clobbers v x4 (1 :: callerSaved) := zA.trans (hc4.mono (by decide))
  sl_step Hc
  sl_cases e2
  · sl_regs w hw
    have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu yA
    iapply H4 w (sci_cl hc wA) $$ HC HΦ Hb HPI IH HB [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
    iapply pSt_eq.2; iframe HX
    iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have y19 : y 19 = &puncts#64 + BitVec.ofNat 64 (16 * i) := by
    rw [← hy]; sl_simp; rw [yA 19 (by decide), yA 21 (by decide), h19, h21]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have yB : Clobbers v y (1 :: 19 :: callerSaved) := by rw [← hy]; eclobu (yA.mono (by decide))
  ihave #HQ := bin_pr (pm := pm) i hi $$ HI
  sl_step Hc with HQ
  all_goals try (rw [y19]; bv_omega)
  sl_step Hc
  sl_cases e3
  · sl_regs w hw
    have wA : Clobbers v w (1 :: 9 :: 19 :: callerSaved) := by rw [← hw]; eclobu (yB.mono (by decide))
    iapply pi_ret hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (pir_cl R wA (by decide)) hF hok
      $$ Hc HB [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
    iapply pSt_eq.2; iframe HX
    iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  sl_regs w hw
  have wA : Clobbers v w (1 :: 9 :: 19 :: callerSaved) := by rw [← hw]; eclobu (yB.mono (by decide))
  iapply pi_2344 hx0 hgp hsp hsl hal hals hbs hsrc hn hi (pil_cl hL wA (by decide))
    (by rw [← hw]; sl_simp; exact ei_sx (by omega)) (by rw [← hw]; sl_simp; exact y19)
    $$ HC HΦ Hb HPI IH HB [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1

/-- The binary operator scan, from operator `i`. -/
theorem pi_scan {g : Nat → BitVec 64} {e' : Em} :
    ∀ k i v, i + k = 21 → SCI x f v g e e' opn i →
      ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
        □ piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
        pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x1ac#64, v, g⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i v hk hc
    exact pi_c0 hx0 hgp hsp hsl hal hals hbs hsrc hn hc fun v' hc' =>
      pi_c4 hx0 hgp hsp hsl hal hals hbs hsrc hn hc' fun h => absurd h (by omega)
  | succ k ih =>
    intro i v hk hc
    exact pi_c0 hx0 hgp hsp hsl hal hals hbs hsrc hn hc fun v' hc' =>
      pi_c4 hx0 hgp hsp hsl hal hals hbs hsrc hn hc' fun _ v2 => ih (i + 1) v2 (by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds pi_lh := by
  iintro #HC #HΦ #Hb #HPI
  iloeb as IH
  iintro %v %g %e' %hL HB HP
  have h21 := hL.2.2.1
  have h23 := hL.2.2.2.1
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [9, 18, 19, 27] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 18, 19, 27])
  iapply pi_scan hx0 hgp hsp hsl hal hals hbs hsrc hn 21 0 w rfl
    ⟨pil_cl hL wA (by decide), by decide, by rw [← hw]; sl_simp; rw [h21]; rfl,
      by rw [← hw]; sl_simp; exact hL.1.r0 hx0, by rw [← hw]; sl_simp; rw [h23]; rfl⟩
    $$ HC HΦ Hb HPI IH HB HP

end pi
