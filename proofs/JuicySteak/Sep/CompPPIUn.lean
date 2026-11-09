/-
`parse_prec_inner`: the join into the operator loop and the unary operators.
-/
import JuicySteak.Sep.CompPPIScan

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-- The facts about the unary opcodes `27`-`30`. -/
theorem un_eff : ∀ m : Fin 31, 27 ≤ m.val → effOf m.val [] = (1, 1) ∧ m.val < Op.COUNT ∧
    ¬ IsJmp m.val ∧ opArgBytes m.val = 0 ∧ m.val ≠ Op.CONST ∧
    m.val ≠ Op.GET_LOCAL ∧ m.val ≠ Op.SET_LOCAL ∧ m.val ≠ Op.GET_GLOBAL ∧ m.val ≠ Op.SET_GLOBAL := by
  decide +kernel

/-- A unary operator: the operand, then the operator. -/
theorem un_ok {e e1 : Em} {opn : List (Nat × Nat)} {op : Nat} (h1 : ExprOk e e1 opn 1)
    (ho : 27 ≤ op) (ho' : op ≤ 30)
    (hm : (e1.emitOpEffect op 1 1).maxSp ≤ 30000) (hL : (e1.emitOpEffect op 1 1).len ≤ 65535) :
    ExprOk e (e1.emitOpEffect op 1 1) opn 1 := by
  obtain ⟨f1, f2, f3, f4, f7, f8, f9, f10, f11⟩ := un_eff ⟨op, by omega⟩ ho
  exact ins_ok (args := []) h1 f2 f3 f4.symm f1 (Nat.le_refl _) hm hL
    (fun h => absurd h f7) (fun h => h.elim (absurd · f8) (absurd · f9))
    (fun h => h.elim (absurd · f10) (absurd · f11))

/-- `parse_prec_inner`'s frame after the prologue: `s2`-`s4`, `s7`-`s11` not yet saved. -/
abbrev piF0 (x : Nat → BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ (∃ a, sv (x 2 - 144) a) ∗ (∃ a, sv (x 2 - 136) a) ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ (∃ a, sv (x 2 - 104) a) ∗
    (∃ a, sv (x 2 - 96) a) ∗ (∃ a, sv (x 2 - 88) a) ∗ (∃ a, sv (x 2 - 80) a) ∗ (∃ a, sv (x 2 - 72) a) ∗
    sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗ (∃ a, sv (x 2 - 48) a) ∗ (∃ a, sv (x 2 - 40) a) ∗
    (∃ a, sv (x 2 - 32) a) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))

/-- The callee-saved registers the prologue does not save are unchanged. -/
def KeepS (x v : Nat → BitVec 64) : Prop :=
  v 18 = x 18 ∧ v 19 = x 19 ∧ v 20 = x 20 ∧ v 23 = x 23 ∧ v 24 = x 24 ∧ v 25 = x 25 ∧ v 26 = x 26 ∧
    v 27 = x 27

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
/-- `4000229c`: set up the operator loop's registers and enter it. -/
theorem pi_229c {v g : Nat → BitVec 64} {e' : Em} (R : PIR x v) (hF : FKeep f g)
    (h21 : v 21 = &puncts#64) (hok : ExprOk e e' opn 1) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      piBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x188#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI HB HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave IH := pi_lh (x := x) (f := f) (e := e) (opn := opn) (ls := ls) (s := s) hx0 hgp hsp hsl hal hals hbs hsrc hn $$ HC HΦ Hb HPI
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [20, 23, 24, 25] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [20, 23, 24, 25])
  iapply IH $$ %w %g %e' %⟨pir_cl R wA (by decide), hF, by rw [← hw]; sl_simp; exact h21,
    by rw [← hw]; sl_simp; try rfl, by rw [← hw]; sl_simp; (try rw [R.r0 hx0]); try rfl,
    by rw [← hw]; sl_simp; (try rw [R.r0 hx0]); try rfl, by rw [← hw]; sl_simp; (try rw [R.r0 hx0]); try rfl,
    hok⟩ HB HP

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40002288`: emit the unary operator `op`, then enter the operator loop. -/
theorem pi_2288 {v g : Nat → BitVec 64} {e2 : Em} {op : Nat} (ho : 27 ≤ op) (ho' : op ≤ 30)
    (R : PIR x v) (hF : FKeep f g) (hok : ExprOk e e2 opn 1) (h11 : v 11 = BitVec.ofNat 64 op)
    (h12 : v 12 = 1#64) (h13 : v 13 = 1#64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      piBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e2 ls -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x174#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10] := by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10])
  iapply pi_eoe hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (g := g) (e1 := e2) (op := op) (pops := 1)
    (pushes := 1) (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact R.2.2)
    (by rw [yA 11 (by decide)]; exact h11) (by rw [yA 12 (by decide)]; exact h12)
    (by rw [yA 13 (by decide)]; exact h13) (by omega) (by rw [hok.2.2.1]; omega) (by omega)
    $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x17c#64 by rw [← hy]; sl_simp]
  iintro %z %⟨hz, -⟩ Hlo HW HV Hfs HE
  ihave ⟨%hb, HE⟩ := emAt_ok $$ HE
  have zA : Clobbers v z (1 :: callerSaved) := cl_ext (yA.mono (by decide)) hz (by decide)
  have z8 : z 8 = x 10 := by rw [zA 8 (by decide)]; exact R.2.2
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [z8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w (1 :: 21 :: callerSaved) := by rw [← hw]; eclobu (zA.mono (by decide))
  iapply pi_229c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (g := g) (pir_cl R wA (by decide)) hF
    (by rw [← hw]; sl_simp) (un_ok hok ho ho' hb.2 hb.1) $$ HC HΦ Hb HPI
    [Hlo HFr HW HG HV HN K] [HL K0 K1 K2 K3 K4 K5 KD H2 Hfs HE Hcs Hlc]
  · simp only [piBd]; iframe
  iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
  · iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  · simp only [psRest, eoe_nc, eoe_nl]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002230`: `~`: the operand at precedence `13`, then the operator. -/
theorem pi_tilde {v g : Nat → BitVec 64} (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x11c#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK
  iintro #HC #HΦ #Hb #HPI Hlo ⟨H6, A0, A1, A2, A3, A4, ⟨%b27, S27⟩, ⟨%b26, S26⟩, ⟨%b25, S25⟩,
    ⟨%b24, S24⟩, ⟨%b23, S23⟩, S22, S21, ⟨%b20, S20⟩, ⟨%b19, S19⟩, ⟨%b18, S18⟩, S9, S8, S1⟩
    HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_step Hc with S18
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S19
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S20
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S23
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S24
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S25
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S26
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S27
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_regs w2 hw2
    iapply pi_err64 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; try exact R.2.1) (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) $$ HC HΦ HV Hlo HW A3
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; apply hlt
    decide
  sl_step Hc
  sl_step Hc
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
  sl_step Hc with S25
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S26
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S27
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11, 13, 14, 15] := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 13, 14, 15])
  have yA' : Clobbers v y (1 :: callerSaved) := yA.mono (by decide)
  have y2 : y 2 = x 2 - 192 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact R.2.2
  iapply pi_call hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (prec := 13) (opn1 := opn) y2
    (by rw [yA 0 (by decide)]; exact hv0) (by rw [yA 3 (by decide)]; exact hv3) y10
    (by rw [← hy]; sl_simp) (by omega) hn1 hI $$ HC HΦ Hb HPI Hlo HW HG HV HP [HN] [-]
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x15c#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e2 %⟨hy', hg', ok2⟩ Hlo HW HG HV HP HN
  have xA : Clobbers v y' (1 :: callerSaved) := cl_ext yA' hy' (by decide)
  have x8' : y' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have z0 : y' 0 = 0 := by rw [xA 0 (by decide)]; exact hv0
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply pi_2288 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g') (op := 29) (by omega) (by omega)
    (pir_cl R zA (by decide)) (hF.trans hg') ok2 (by rw [← hz]; sl_simp; try simp [z0])
    (by rw [← hz]; sl_simp; try simp [z0]) (by rw [← hz]; sl_simp; try simp [z0]) $$ HC HΦ Hb HPI [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18
      S9 S8 S1 HW HG HV HN K] HP
  simp only [piBd, piFr]
  rw [← k18, ← k19, ← k20, ← k23, ← k24, ← k25, ← k26, ← k27]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `400026e8`: unary `+`: the operand at precedence `13`, then the operator. -/
theorem pi_plus {v g : Nat → BitVec 64} (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x5d4#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK
  iintro #HC #HΦ #Hb #HPI Hlo ⟨H6, A0, A1, A2, A3, A4, ⟨%b27, S27⟩, ⟨%b26, S26⟩, ⟨%b25, S25⟩,
    ⟨%b24, S24⟩, ⟨%b23, S23⟩, S22, S21, ⟨%b20, S20⟩, ⟨%b19, S19⟩, ⟨%b18, S18⟩, S9, S8, S1⟩
    HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_step Hc with S18
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S19
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S20
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S23
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S24
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S25
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S26
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S27
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_regs w2 hw2
    iapply pi_err64 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; try exact R.2.1) (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) $$ HC HΦ HV Hlo HW A3
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; apply hlt
    decide
  sl_step Hc
  sl_step Hc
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
  sl_step Hc with S25
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S26
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S27
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11, 13, 14, 15] := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 13, 14, 15])
  have yA' : Clobbers v y (1 :: callerSaved) := yA.mono (by decide)
  have y2 : y 2 = x 2 - 192 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact R.2.2
  iapply pi_call hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (prec := 13) (opn1 := opn) y2
    (by rw [yA 0 (by decide)]; exact hv0) (by rw [yA 3 (by decide)]; exact hv3) y10
    (by rw [← hy]; sl_simp) (by omega) hn1 hI $$ HC HΦ Hb HPI Hlo HW HG HV HP [HN] [-]
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x614#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e2 %⟨hy', hg', ok2⟩ Hlo HW HG HV HP HN
  have xA : Clobbers v y' (1 :: callerSaved) := cl_ext yA' hy' (by decide)
  have x8' : y' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have z0 : y' 0 = 0 := by rw [xA 0 (by decide)]; exact hv0
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply pi_2288 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g') (op := 30) (by omega) (by omega)
    (pir_cl R zA (by decide)) (hF.trans hg') ok2 (by rw [← hz]; sl_simp; try simp [z0])
    (by rw [← hz]; sl_simp; try simp [z0]) (by rw [← hz]; sl_simp; try simp [z0]) $$ HC HΦ Hb HPI [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18
      S9 S8 S1 HW HG HV HN K] HP
  simp only [piBd, piFr]
  rw [← k18, ← k19, ← k20, ← k23, ← k24, ← k25, ← k26, ← k27]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002660`: unary `-` of a non-constant: the operand at precedence `13`, then the operator. -/
theorem pi_negv {v g : Nat → BitVec 64} (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x54c#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK
  iintro #HC #HΦ #Hb #HPI Hlo ⟨H6, A0, A1, A2, A3, A4, ⟨%b27, S27⟩, ⟨%b26, S26⟩, ⟨%b25, S25⟩,
    ⟨%b24, S24⟩, ⟨%b23, S23⟩, S22, S21, ⟨%b20, S20⟩, ⟨%b19, S19⟩, ⟨%b18, S18⟩, S9, S8, S1⟩
    HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_step Hc with S18
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S19
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S20
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S23
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S24
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S25
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S26
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S27
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_regs w2 hw2
    iapply pi_err64 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; try exact R.2.1) (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) $$ HC HΦ HV Hlo HW A3
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; apply hlt
    decide
  sl_step Hc
  sl_step Hc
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
  sl_step Hc with S25
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S26
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S27
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11, 13, 14, 15] := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 13, 14, 15])
  have yA' : Clobbers v y (1 :: callerSaved) := yA.mono (by decide)
  have y2 : y 2 = x 2 - 192 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact R.2.2
  iapply pi_call hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (prec := 13) (opn1 := opn) y2
    (by rw [yA 0 (by decide)]; exact hv0) (by rw [yA 3 (by decide)]; exact hv3) y10
    (by rw [← hy]; sl_simp) (by omega) hn1 hI $$ HC HΦ Hb HPI Hlo HW HG HV HP [HN] [-]
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x58c#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e2 %⟨hy', hg', ok2⟩ Hlo HW HG HV HP HN
  have xA : Clobbers v y' (1 :: callerSaved) := cl_ext yA' hy' (by decide)
  have x8' : y' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have z0 : y' 0 = 0 := by rw [xA 0 (by decide)]; exact hv0
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply pi_2288 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g') (op := 27) (by omega) (by omega)
    (pir_cl R zA (by decide)) (hF.trans hg') ok2 (by rw [← hz]; sl_simp; try simp [z0])
    (by rw [← hz]; sl_simp; try simp [z0]) (by rw [← hz]; sl_simp; try simp [z0]) $$ HC HΦ Hb HPI [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18
      S9 S8 S1 HW HG HV HN K] HP
  simp only [piBd, piFr]
  rw [← k18, ← k19, ← k20, ← k23, ← k24, ← k25, ← k26, ← k27]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `400025f8`: `!`: the operand at precedence `13`, then the operator. -/
theorem pi_bang {v g : Nat → BitVec 64} (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x4e4#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK
  iintro #HC #HΦ #Hb #HPI Hlo ⟨H6, A0, A1, A2, A3, A4, ⟨%b27, S27⟩, ⟨%b26, S26⟩, ⟨%b25, S25⟩,
    ⟨%b24, S24⟩, ⟨%b23, S23⟩, S22, S21, ⟨%b20, S20⟩, ⟨%b19, S19⟩, ⟨%b18, S18⟩, S9, S8, S1⟩
    HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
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
  sl_step Hc with S25
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S26
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S27
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    iapply pi_err64 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; try exact R.2.1) (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) $$ HC HΦ HV Hlo HW A3
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; apply hlt
    decide
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11, 13, 14, 15] := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 13, 14, 15])
  have yA' : Clobbers v y (1 :: callerSaved) := yA.mono (by decide)
  have y2 : y 2 = x 2 - 192 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact R.2.2
  iapply pi_call hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (prec := 13) (opn1 := opn) y2
    (by rw [yA 0 (by decide)]; exact hv0) (by rw [yA 3 (by decide)]; exact hv3) y10
    (by rw [← hy]; sl_simp) (by omega) hn1 hI $$ HC HΦ Hb HPI Hlo HW HG HV HP [HN] [-]
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x524#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e2 %⟨hy', hg', ok2⟩ Hlo HW HG HV HP HN
  have xA : Clobbers v y' (1 :: callerSaved) := cl_ext yA' hy' (by decide)
  have x8' : y' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have z0 : y' 0 = 0 := by rw [xA 0 (by decide)]; exact hv0
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply pi_2288 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g') (op := 28) (by omega) (by omega)
    (pir_cl R zA (by decide)) (hF.trans hg') ok2 (by rw [← hz]; sl_simp; try simp [z0])
    (by rw [← hz]; sl_simp; try simp [z0]) (by rw [← hz]; sl_simp; try simp [z0]) $$ HC HΦ Hb HPI [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18
      S9 S8 S1 HW HG HV HN K] HP
  simp only [piBd, piFr]
  rw [← k18, ← k19, ← k20, ← k23, ← k24, ← k25, ← k26, ← k27]
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 128000000 in
/-- `40002654`: unary `-`: of a number literal, the negated constant (`40002a20`); otherwise
`40002660`. -/
theorem pi_minus {v g : Nat → BitVec 64} (R : PIR x v) (hF : FKeep f g) (hK : KeepS x v)
    (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF0 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x540#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  have h1 := ppW_ge n
  have h8 := R.2.2
  have h2 := R.2.1
  iintro #HC #HΦ #Hb #HPI Hlo HF0 HW HG HV HN K HP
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
  sl_step Hc
  sl_step Hc
  sl_cases hk
  rotate_left
  · sl_regs w hw
    have wA : Clobbers v w [14, 15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [14, 15])
    obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK
    iapply pi_negv hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w) (pir_cl R wA (by decide)) hF
      ⟨by rw [wA 18 (by decide)]; exact k18, by rw [wA 19 (by decide)]; exact k19,
       by rw [wA 20 (by decide)]; exact k20, by rw [wA 23 (by decide)]; exact k23,
       by rw [wA 24 (by decide)]; exact k24, by rw [wA 25 (by decide)]; exact k25,
       by rw [wA 26 (by decide)]; exact k26, by rw [wA 27 (by decide)]; exact k27⟩ hI
      $$ HC HΦ Hb HPI Hlo HF0 HW HG HV HN K [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
    iapply pSt_eq.2; iframe HX
    iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  obtain ⟨k18, k19, k20, k23, k24, k25, k26, k27⟩ := hK
  icases HF0 with ⟨H6, A0, A1, A2, ⟨%a3, A3⟩, A4, ⟨%b27, S27⟩, ⟨%b26, S26⟩, ⟨%b25, S25⟩,
    ⟨%b24, S24⟩, ⟨%b23, S23⟩, S22, S21, ⟨%b20, S20⟩, ⟨%b19, S19⟩, ⟨%b18, S18⟩, S9, S8, S1⟩
  ihave ⟨%ht2, N0, N1, N2, N3, N4, N5, ND⟩ := tokAt_eq.1 $$ H2
  sl_step Hc with N0
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N1
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N2
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N3
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N4
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with N5
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with A3
  all_goals try (rw [h2]; bv_omega)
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
  sl_step Hc with S25
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S26
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S27
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with K3
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with K0
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with K1
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with K2
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with K3
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with K4
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc with K5
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have u0 : u 0 = 0 := by rw [← hu]; sl_simp; try exact hv0
  have u3 : u 3 = gpAddr := by rw [← hu]; sl_simp; exact hv3
  have u2 : u 2 = x 2 - 192 := by rw [← hu]; sl_simp; exact h2
  have u10 : u 10 = x 2 - 192 := by rw [← hu]; sl_simp; exact h2
  have u11 : u 11 = x 10 := by rw [← hu]; sl_simp; exact h8
  have u8 : u 8 = x 10 := by rw [← hu]; sl_simp; exact h8
  have u1 : u 1 = &parse_prec_inner+0x970#64 := by rw [← hu]; sl_simp
  have uA : Clobbers v u (1 :: callerSaved) := by
    rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have uK : KeepS x u := ⟨by rw [uA 18 (by decide)]; exact k18, by rw [uA 19 (by decide)]; exact k19,
       by rw [uA 20 (by decide)]; exact k20, by rw [uA 23 (by decide)]; exact k23,
       by rw [uA 24 (by decide)]; exact k24, by rw [uA 25 (by decide)]; exact k25,
       by rw [uA 26 (by decide)]; exact k26, by rw [uA 27 (by decide)]; exact k27⟩
  have hB0 : FB f g := fun r hr => hF r (by omega)
  ihave ⟨Hlo, Hs⟩ := (pi_carve 192 (by omega) hsl).1 $$ Hlo
  iapply lex_spec (x := u) (f := updF g 8 t1.num) u0 u3 (by rw [u2]; bv_omega) (by rw [u2]; bv_omega)
    (by rw [u10]; bv_omega) (by rw [u11]; exact hal) hbs (o := o) (ln := ln) $$ HC HΦ Hb
    [K Hlo K0 K1 K2 K3 K4 K5 N0 N1 N2 N3 N4 N5 ND S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1
      A0 A1 A2 A3 A4 HG HX HN] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [u2, show x 2 - 192 - 1536 = x 2 - 192 - BitVec.ofNat 64 (8 * 192) by rfl]; iexact Hs
  · rw [u10]; iexact H6
  · rw [u11]; iexact HL
  simp only [lexK]
  rw [u1, u10, u11, u2]
  iintro %x' %f' %o' %ln' %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  have e2 : x' 2 = x 2 - 192 := by rw [hc' 2 (by decide), u2]
  have e8 : x' 8 = x 10 := by rw [hc' 8 (by decide), u8]
  have e3 : x' 3 = gpAddr := by rw [hc' 3 (by decide), u3]
  have e0 : x' 0 = 0 := by rw [hc' 0 (by decide), u0]
  have eA : Clobbers v x' (1 :: callerSaved) := uA.trans (hc'.mono (by decide))
  rw [show (&parse_prec_inner+0x970#64 &&& 18446744073709551614#64 : BitVec 64) = &parse_prec_inner+0x970#64 by decide]
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, TD⟩ := tokAt_eq.1 $$ HT
  ihave ⟨Hfa, %wl, Hl⟩ := (show cpVarsF fa ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 fa ∗
    ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) from .rfl) $$ HV
  sl_step Hc with T2
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T3
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T4
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T5
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T0
  all_goals try (rw [e2]; bv_omega)
  sl_step Hc with T1
  all_goals try (rw [e2]; bv_omega)
  ihave ⟨K2a, K2b⟩ := cs_split8 _ _ $$ K2
  sl_step Hc with K2b
  all_goals try (rw [e8]; bv_omega)
  ihave K2 := ptsN_join8 _ _ $$ [K2a K2b]
  · iframe
  sl_step Hc
  sl_step Hc with N0
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N2
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N3
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N4
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N5
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with N1
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with Hl
  all_goals try (rw [e3]; rfl)
  ihave HV : cpVarsF fa $$ [Hfa Hl]
  · unfold cpVarsF; iframe Hfa; iexists _; iexact Hl
  sl_step Hc
  ihave H6 : tokW (x 2 - 192) $$ [T0 T1 T2 T3 T4 T5]
  · iexists _, _, _, _, _, _; iframe
  sl_regs w hw
  have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu eA
  ihave #HM := rtCtx_mk $$ HR
  iapply mk_number_spec (x := w) (pm := rwPerm) (by rw [wA 0 (by decide)]; exact hv0) rfl $$ Hc HM
  iintro %y %g2 %⟨hy, hg2, hnum⟩
  ihave #Hv := num_valOk hnum
  rw [show w 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x9b0#64 by rw [← hw]; sl_simp]
  have yA : Clobbers v y (1 :: callerSaved) := wA.trans (hy.mono (by decide))
  have y8 : y 8 = x 10 := (yA 8 (by decide)).trans h8
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu yA
  have z2 : z 2 = x 2 - 192 := (zA 2 (by decide)).trans h2
  have z10 : z 10 = x 10 := by rw [← hz]; sl_simp; exact y8
  ihave HT : tokAt (x 10 + 32#64) src bs t2 $$ [K0 K1 K2 K3 K4 K5 ND]
  · iapply tokAt_eq.2; isplitr; · ipureintro; exact ht2
    iframe
  icases HX with ⟨Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩
  ihave ⟨%hcl, Hcs⟩ := csAt_len $$ Hcs
  ihave Hlo : piLo x n $$ [Hlo Hs]
  · iapply (pi_carve 192 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 192 - BitVec.ofNat 64 (8 * 192) = x 2 - 192 - 1536 by rfl]; iexact Hs
  ihave ⟨Hlo, Hs⟩ := (pi_carve 196 (by omega) hsl).1 $$ Hlo
  iapply emit_const_spec (x := z) (cs := cs) (val := y 10) (by rw [zA 0 (by decide)]; exact hv0)
    (by rw [zA 3 (by decide)]; exact hv3) (by rw [z2]; bv_omega) (by rw [z2]; bv_omega)
    (by rw [← hz]; sl_simp; rw [y8]; exact hal) hals (by rw [← hz]; sl_simp) $$ HC HΦ Hv HV [Hs] HW [Hfs] HE Hcs
  · rw [z2, show x 2 - 192 - BitVec.ofNat 64 (8 * 196) = x 2 - 192 - 1568 by rfl]; iexact Hs
  · rw [← hz]; sl_simp; rw [y8]; iexact Hfs
  iintro %z' %hz' %- Hs HW HV Hfs Hcs HE
  ihave ⟨%hb1, HE⟩ := emAt_ok $$ HE
  have ok1 := const_ok (val := y 10) (⟨Em.Ext.refl e, hI, rfl, rfl, Em.PS.refl _⟩ : ExprOk e e opn 0) hcs hcl hb1.2 hb1.1
  rw [show z 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x9bc#64 by rw [← hz]; sl_simp]
  ihave Hlo : piLo x n $$ [Hlo Hs]
  · iapply (pi_carve 196 (by omega) hsl).2; iframe Hlo
    rw [show x 2 - 192 - BitVec.ofNat 64 (8 * 196) = x 2 - 192 - 1568 by rfl, ← z2]; iexact Hs
  have z'A : Clobbers v z' (1 :: callerSaved) := cl_ext zA hz' (by decide)
  have z'8 : z' 8 = x 10 := (z'A 8 (by decide)).trans h8
  have z'2 : z' 2 = x 2 - 192 := (z'A 2 (by decide)).trans h2
  ihave ⟨K0, KR⟩ := (show tokAt (x 10 + 32#64) src bs t2 ⊢ iprop(ptsN (x 10 + 32#64) (.own 1) rwPerm 8
    (t2.kind.setWidth 64) ∗ (ptsN (x 10 + 32#64) (.own 1) rwPerm 8 (t2.kind.setWidth 64) -∗
      tokAt (x 10 + 32#64) src bs t2)) by
    iintro HT
    ihave ⟨%h, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ HT
    iframe K0; iintro K0; iapply tokAt_eq.2; iframe; ipureintro; exact h) $$ HT
  sl_step Hc
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc with K0a
  all_goals try (rw [z'8]; bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  ihave HT := KR $$ K0
  sl_step Hc with A3
  all_goals try (rw [z'2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs q hq
  have qA : Clobbers v q (1 :: 21 :: callerSaved) := by rw [← hq]; eclobu (z'A.mono (by decide))
  have hB : FB f g2 := FB.keep (FB.upd (FB.keep (FB.upd hB0 (Or.inl rfl) _) hf') (Or.inr rfl) _) hg2
  iapply pi_229c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := q) (pir_cl R qA (by decide))
    (g := updF g2 8 (g 8)) (by rw [hF 8 (Or.inl rfl)]; exact hB.fin) (by rw [← hq]; sl_simp) ok1 $$ HC HΦ Hb HPI
    [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1 HW HG HV HN K] [HL HT N0 N1 N2 N3 N4 N5 TD Hfs Hcs HE Hlc]
  · simp only [piBd, piFr]
    rw [← k18, ← k19, ← k20, ← k23, ← k24, ← k25, ← k26, ← k27]
    iframe
  iapply pSt_eq.2; isplitl [HL HT N0 N1 N2 N3 N4 N5 TD]
  · iapply cTk_eq.2; iexists o', ln', t2, tk; iframe HL HT
    iapply tokAt_eq.2; iframe; ipureintro; exact htk
  simp only [psRest]; rw [← z10]; iframe Hfs; iframe HE
  rw [emitIns_nc, emitIns_nl]; isplitr [Hlc]
  · iexists _; iframe Hcs; ipureintro; rfl
  · iexact Hlc

end pi

end JuicySteak.Sep
