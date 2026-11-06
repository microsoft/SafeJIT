/-
`parse_prec_inner`: assignments `lv = e` and `lv op= e`.
-/
import JuicySteak.Sep.CompPPIPost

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
set_option maxHeartbeats 16000000 in
/-- `40002b74`: nesting too deep: save `s9`-`s11` and fail. -/
theorem pi_2b74 {u g : Nat → BitVec 64} (h2 : u 2 = x 2 - 192) (hu0 : u 0 = 0) (hu3 : u 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ piLo x n -∗ rtWorld -∗ (∃ a, sv (x 2 - 120) a) -∗
      (∃ a, sv (x 2 - 104) a) -∗ (∃ a, sv (x 2 - 96) a) -∗ (∃ a, sv (x 2 - 88) a) -∗
      WP (AExpr.run ⟨0x40002b74#64, u, g⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hlo HW A3 ⟨%a27, S27⟩ ⟨%a26, S26⟩ ⟨%a25, S25⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with S25
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S26
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S27
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_regs w hw
  iapply pi_err64 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w)
    (by rw [← hw]; sl_simp; try exact h2) (by rw [← hw]; sl_simp; try exact hu0)
    (by rw [← hw]; sl_simp; try exact hu3) $$ HC HΦ HV Hlo HW A3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002920`: `lv = e`: the right-hand side at precedence `1`, then store. -/
theorem pi_2920 {v g : Nat → BitVec 64} {e3 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW kd))
    (hlv : LvOk r e3 kd i) (k0 : kd ≠ 0#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF3 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨0x40002920#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI Hlo ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20,
    S19, S18, S9, S8, S1⟩ HW HG HV HN K HP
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
  · sl_regs w2 hw2
    iapply pi_2b74 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; try exact R.2.1) (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) $$ HC HΦ HV Hlo HW A3 S27 S26 S25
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
  iapply pi_call hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (prec := 1) (opn1 := opn) y2
    (by rw [yA 0 (by decide)]; exact hv0) (by rw [yA 3 (by decide)]; exact hv3) y10
    (by rw [← hy]; sl_simp) (by omega) hn1 hok.2.1 $$ HC HΦ Hb HPI Hlo HW HG HV HP [HN] [-]
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y 1 &&& 18446744073709551614#64 = 0x40002940#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e4 %⟨hy', hg', ok2⟩ Hlo HW HG HV HP HN
  have xA : Clobbers v y' (1 :: callerSaved) := cl_ext yA' hy' (by decide)
  have x8' : y' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply pi_280c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g') (pir_cl R zA (by decide))
    (hF.trans hg') ⟨by rw [zA 25 (by decide)]; exact hK.1, by rw [zA 26 (by decide)]; exact hK.2.1,
     by rw [zA 27 (by decide)]; exact hK.2.2⟩ (hok.trans ok2) (hlv.nl ok2.2.2.2) k0
    $$ HC HΦ Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV HN K HP
  simp only [piF3]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `400027c8`: `lv op= e`: load the lvalue, the right-hand side at precedence `1`, the operator,
then store. -/
theorem pi_27c8 {v g : Nat → BitVec 64} {e3 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64} {op : Nat}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW kd + lvW kd))
    (hlv : LvOk r e3 kd i) (k0 : kd ≠ 0#32) (h24 : v 24 = BitVec.ofNat 64 op) (ho : 8 ≤ op)
    (ho' : op ≤ 26) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF3 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨0x400027c8#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  obtain ⟨-, -, -, -, -, -, -, -, -, hpu, -⟩ := bin_eff ⟨op, by omega⟩ ho
  obtain ⟨-, -, -, -, hpo, hpu, -⟩ := bin_eff ⟨op, by omega⟩ ho
  iintro #HC #HΦ #Hb #HPI Hlo ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20,
    S19, S18, S9, S8, S1⟩ HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with A0
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11] := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11])
  have yA' : Clobbers v y (1 :: callerSaved) := yA.mono (by decide)
  obtain ⟨lk, li, li16, lk4, ll, lg⟩ := hlv
  have hs := hok.2.2.1
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  iapply pi_lvl hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (g := g) (e1 := e3) (kd := kd) (i := i)
    (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact R.2.2)
    (by rw [← hy]; sl_simp; exact lk) (by rw [← hy]; sl_simp; exact li) li16
    (fun h => by subst h; simp [lvW] at hs; omega) $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show y 1 &&& 18446744073709551614#64 = 0x400027d4#64 by rw [← hy]; sl_simp]
  iintro %y1 %hy1 Hlo HW HV Hfs HE
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have okL := lvLoad_okK (k := lvW kd) hok ⟨li16, lk4, ll, lg⟩ hbd.2 hbd.1
  have xA : Clobbers v y1 (1 :: callerSaved) := cl_ext yA' hy1 (by decide)
  have x8 : y1 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have x0 : y1 0 = 0 := by rw [xA 0 (by decide)]; exact hv0
  sl_step Hc with HN
  all_goals try (rw [x8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [x8]; try bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    have wA : Clobbers v w2 (1 :: callerSaved) := by rw [← hw2]; eclobu xA
    iapply pi_2b74 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [wA 2 (by decide)]; exact R.2.1) (by rw [wA 0 (by decide)]; exact hv0)
      (by rw [wA 3 (by decide)]; exact hv3) $$ HC HΦ HV Hlo HW A3 S27 S26 S25
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; apply hlt
    first | decide | (rw [x0]; decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y2 hy2
  have yB : Clobbers v y2 (1 :: callerSaved) := by rw [← hy2]; eclobu xA
  iapply pi_call hx0 hgp hsp hsl hal hals hbs hsrc (y := y2) (prec := 1) (opn1 := opn)
    (e1 := lvLoad e3 kd i) (by rw [yB 2 (by decide)]; exact R.2.1)
    (by rw [yB 0 (by decide)]; exact hv0) (by rw [yB 3 (by decide)]; exact hv3)
    (by rw [← hy2]; sl_simp; exact x8)
    (by rw [← hy2]; sl_simp; try simp [x0]) (by omega) hn1 okL.2.1 $$ HC HΦ Hb HPI Hlo HW HG HV
    [HT Hfs HE Hcs Hlc] [HN] [-]
  · iapply pSt_eq.2; iframe HT
    simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
    · iexists cs; iframe Hcs; ipureintro; rw [lvLoad_nc]; exact hcs
    rw [okL.2.2.2, ← hok.2.2.2]; iexact Hlc
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y2 1 &&& 18446744073709551614#64 = 0x400027f4#64 by rw [← hy2]; sl_simp]
  iintro %y' %g' %e4 %⟨hy', hg', ok2⟩ Hlo HW HG HV HP HN
  have xB : Clobbers v y' (1 :: callerSaved) := cl_ext yB hy' (by decide)
  have x8' : y' 8 = x 10 := by rw [xB 8 (by decide)]; exact R.2.2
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
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xB
  have ok3 := okL.trans ok2
  have hs3 := ok3.2.2.1
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  have z11 : z 11 = BitVec.ofNat 64 op := by rw [← hz]; sl_simp; rw [xB 24 (by decide), h24]
  have hop : op < 256 := by omega
  have hpo' : cPops op ≤ e4.sp := by rw [hpo]; omega
  iapply pi_eop hx0 hgp hsp hsl hal hals hbs hsrc (y := z) (g := g') (e1 := e4) (op := op)
    (by rw [zA 2 (by decide)]; exact R.2.1) (by rw [zA 0 (by decide)]; exact hv0)
    (by rw [zA 3 (by decide)]; exact hv3) (by rw [← hz]; sl_simp; try exact x8')
    z11 hop hpo'
    $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show z 1 &&& 18446744073709551614#64 = 0x4000280c#64 by rw [← hz]; sl_simp]
  iintro %z' %⟨hz', -⟩ Hlo HW HV Hfs HE
  rw [hpo, hpu] at *
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have okB := binK_ok ok3 (by omega) ho ho' hbd.2 hbd.1
  rw [show lvW kd + 1 + 1 - 1 = lvW kd + 1 by omega] at okB
  have uA : Clobbers v z' (1 :: callerSaved) := cl_ext zA hz' (by decide)
  iapply pi_280c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z') (g := g') (pir_cl R uA (by decide))
    (hF.trans hg') ⟨by rw [uA 25 (by decide)]; exact hK.1, by rw [uA 26 (by decide)]; exact hK.2.1,
     by rw [uA 27 (by decide)]; exact hK.2.2⟩ okB
    (LvOk.nl ⟨lk, li, li16, lk4, ll, lg⟩ (okB.2.2.2.trans hok.2.2.2.symm)) k0
    $$ HC HΦ Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV HN K
    [HT Hfs HE Hcs Hlc]
  · simp only [piF3]; iframe
  iapply pSt_eq.2; iframe HT
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · iexists cs; iframe Hcs; ipureintro; rw [ee_ins, emitIns_nc]; exact hcs
  rw [okB.2.2.2, ← ok3.2.2.2]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002ae4`: `lv[k] op= e`: `DUP2` the object and the key, then as `400027c8`. -/
theorem pi_2ae4 {v g : Nat → BitVec 64} {e3 : Em} {i : Nat} {r : BitVec 64} {op : Nat}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW 3#32))
    (hlv : LvOk r e3 3#32 i) (h24 : v 24 = BitVec.ofNat 64 op) (ho : 8 ≤ op) (ho' : op ≤ 26) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF3 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨0x40002ae4#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  have hs := hok.2.2.1
  simp only [show lvW 3#32 = 2 by decide] at hok hs
  iintro #HC #HΦ #Hb #HPI Hlo HF3 HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11, 12, 13] := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 12, 13])
  have yA' : Clobbers v y (1 :: callerSaved) := yA.mono (by decide)
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  iapply pi_eoe hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (g := g) (e1 := e3) (op := 3) (pops := 2)
    (pushes := 4) (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; try exact R.2.2)
    (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by decide) (by omega)
    (by decide) $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show y 1 &&& 18446744073709551614#64 = 0x40002af8#64 by rw [← hy]; sl_simp]
  iintro %y1 %⟨hy1, -⟩ Hlo HW HV Hfs HE
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have okD := dup2_ok hok (by omega) hbd.2 hbd.1
  have xA : Clobbers v y1 (1 :: callerSaved) := cl_ext yA' hy1 (by decide)
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply pi_27c8 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g) (kd := 3#32) (op := op)
    (pir_cl R zA (by decide)) hF
    ⟨by rw [zA 25 (by decide)]; exact hK.1, by rw [zA 26 (by decide)]; exact hK.2.1,
     by rw [zA 27 (by decide)]; exact hK.2.2⟩ (by simpa [lvW] using okD)
    (hlv.nl (okD.2.2.2.trans hok.2.2.2.symm)) (by decide) (by rw [zA 24 (by decide)]; exact h24) ho ho'
    $$ HC HΦ Hb HPI Hlo HF3 HW HG HV HN K [HT Hfs HE Hcs Hlc]
  iapply pSt_eq.2; iframe HT
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · iexists cs; iframe Hcs; ipureintro; rw [ee_ins, emitIns_nc]; exact hcs
  rw [okD.2.2.2, ← hok.2.2.2]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002744`: an assignment operator (`s8` its opcode, or `-1` for `=`): consume it, then
dispatch. -/
theorem pi_2744 {v g : Nat → BitVec 64} {e3 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW kd))
    (hlv : LvOk r e3 kd i) (k0 : kd ≠ 0#32) (h23 : v 23 = BitVec.signExtend 64 kd)
    (h24 : v 24 = -1#64 ∨ ∃ op, v 24 = BitVec.ofNat 64 op ∧ 8 ≤ op ∧ op ≤ 26) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF3 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨0x40002744#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI Hlo ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20,
    S19, S18, S9, S8, S1⟩ HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨-, K0, K1, K2, K3, K4, K5, -⟩ := tokAt_eq.1 $$ H1
  iapply pi_adv2744 hx0 hgp hsp hsl hal hbs (o := o) (ln := ln) (t2 := t2) R
    $$ HC HΦ Hb Hlo H6 HW HV HL [K0 K1 K2 K3 K4 K5] H2
  · iexists _, _, _, _, _, _; iframe
  iintro %w %g1 %⟨hw, hg1, -⟩ Hlo H6 HW HV HT
  have R' : PIR x w := pir_cl R hw (by decide)
  have hK' : KeepS1 x w := ⟨by rw [hw 25 (by decide)]; exact hK.1,
    by rw [hw 26 (by decide)]; exact hK.2.1, by rw [hw 27 (by decide)]; exact hK.2.2⟩
  have w23 : w 23 = BitVec.signExtend 64 kd := by rw [hw 23 (by decide)]; exact h23
  have w24 : w 24 = v 24 := hw 24 (by decide)
  have w0 : w 0 = 0 := R'.r0 hx0
  sl_step Hc
  sl_step Hc
  sl_cases hm
  · sl_regs z hz
    have zA : Clobbers w z [15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w [15])
    iapply pi_2920 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g1) (pir_cl R' zA (by decide))
      (hF.trans hg1) ⟨by rw [zA 25 (by decide)]; exact hK'.1, by rw [zA 26 (by decide)]; exact hK'.2.1,
       by rw [zA 27 (by decide)]; exact hK'.2.2⟩ hok hlv k0
      $$ HC HΦ Hb HPI Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV
      HN K [HT HX]
    · simp only [piF3]; iframe
    iapply pSt_eq.2; iframe
  obtain ⟨op, h24, ho, ho'⟩ : ∃ op, v 24 = BitVec.ofNat 64 op ∧ 8 ≤ op ∧ op ≤ 26 := by
    rcases h24 with h | h
    · exfalso; apply hm; sl_simp; rw [w24, h]; bv_decide
    · exact h
  sl_step Hc
  sl_step Hc
  sl_cases h3
  · sl_regs z hz
    have zA : Clobbers w z [15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w [15])
    have k3 : kd = 3#32 := by
      sl_simp at h3; rw [w23] at h3; bv_decide
    subst k3
    iapply pi_2ae4 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g1) (op := op)
      (pir_cl R' zA (by decide))
      (hF.trans hg1) ⟨by rw [zA 25 (by decide)]; exact hK'.1, by rw [zA 26 (by decide)]; exact hK'.2.1,
       by rw [zA 27 (by decide)]; exact hK'.2.2⟩ hok hlv (by rw [zA 24 (by decide), w24]; exact h24) ho ho'
      $$ HC HΦ Hb HPI Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV
      HN K [HT HX]
    · simp only [piF3]; iframe
    iapply pSt_eq.2; iframe
  sl_regs z hz
  have zA : Clobbers w z [15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w [15])
  have k3 : kd ≠ 3#32 := by
    intro k3; apply h3; sl_simp; rw [w23, k3]; bv_decide
  have hlw : lvW kd = 0 := by
    obtain ⟨-, -, -, k4, -⟩ := hlv; simp [lvW, k0, k3]
  iapply pi_27c8 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g1) (op := op)
    (pir_cl R' zA (by decide))
    (hF.trans hg1) ⟨by rw [zA 25 (by decide)]; exact hK'.1, by rw [zA 26 (by decide)]; exact hK'.2.1,
     by rw [zA 27 (by decide)]; exact hK'.2.2⟩ (by rw [hlw]; rw [hlw] at hok; exact hok) hlv k0
    (by rw [zA 24 (by decide), w24]; exact h24) ho ho'
    $$ HC HΦ Hb HPI Hlo [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV
    HN K [HT HX]
  · simp only [piF3]; iframe
  iapply pSt_eq.2; iframe

end pi
