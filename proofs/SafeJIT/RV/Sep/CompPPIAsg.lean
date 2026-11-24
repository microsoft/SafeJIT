/-
`parse_prec_inner`: assignments `lv = e` and `lv op= e`.
-/
import SafeJIT.RV.Sep.Intf.CompPPIAsg
import SafeJIT.RV.Sep.Intf.CompPPIPost

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

open Em

/-- The values of `s8` after the assignment operator scan: `-2` (none), `-1` (`=`) or an opcode. -/
abbrev S8ok (w : BitVec 64) : Prop := w = -2#64 ∨ w = -1#64 ∨ (8#64 ≤ w ∧ w ≤ 26#64)

theorem s8_aop : ∀ i < 12, S8ok (BitVec.signExtend 64 (BitVec.ofInt 32 (aop i))) := by
  decide +kernel

theorem s8_op {w : BitVec 64} (h : S8ok w) (hn : ¬ w = -2#64) :
    w = -1#64 ∨ ∃ op, w = BitVec.ofNat 64 op ∧ 8 ≤ op ∧ op ≤ 26 := by
  rcases h with h | h | ⟨a, b⟩
  · exact absurd h hn
  · exact .inl h
  · exact .inr ⟨w.toNat, by simp, by bv_omega, by bv_omega⟩

/-- The registers the assignment operator scan may change. -/
abbrev asgL : List Nat := 1 :: 9 :: 18 :: 24 :: callerSaved

/-- The registers of the assignment operator scan at `400021f0`, at operator `i`. -/
def ASI (v0 v : Nat → BitVec 64) (i : Nat) : Prop :=
  Clobbers v0 v asgL ∧ i < 12 ∧ v 18 = asgP i ∧ v 9 = &assignops+0x8#64 + BitVec.ofNat 64 (16 * i) ∧
    S8ok (v 24)

variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Sep.pi_2184.Stmt]
variable [Holds SafeJIT.Sep.pi_21a8.Stmt]
variable [Holds SafeJIT.Sep.pi_229c.Stmt]
variable [Holds SafeJIT.Sep.pi_280c.Stmt]
variable [Holds SafeJIT.Sep.pi_adv2744.Stmt]
variable [Holds SafeJIT.Sep.pi_eoe.Stmt]
variable [Holds SafeJIT.Sep.pi_eop.Stmt]
variable [Holds SafeJIT.Sep.pi_err64.Stmt]
variable [Holds SafeJIT.Sep.pi_lvl.Stmt]
variable [Holds SafeJIT.Sep.strlen_spec.Stmt]
variable [Holds SafeJIT.Sep.strncmp_spec.Stmt]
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
/-- `40002b74`: nesting too deep: save `s9`-`s11` and fail. -/
theorem pi_2b74 {u g : Nat → BitVec 64} (h2 : u 2 = x 2 - 192) (hu0 : u 0 = 0) (hu3 : u 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ piLo x n -∗ rtWorld -∗ (∃ a, sv (x 2 - 120) a) -∗
      (∃ a, sv (x 2 - 104) a) -∗ (∃ a, sv (x 2 - 96) a) -∗ (∃ a, sv (x 2 - 88) a) -∗
      WP (AExpr.run ⟨&parse_prec_inner+0xa80#64, u, g⟩) {{ Φ }} := by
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
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗ piF3 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x814#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI Hlo #HPN ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20,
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
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x834#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e4 %⟨hy', hg', ok2⟩ Hlo HW HG HV HP HN
  have xA : Clobbers v y' (1 :: callerSaved) := pp_cl_ext yA' hy' (by decide)
  have x8' : y' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply pi_280c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g') (pir_cl R zA (by decide))
    (hF.trans hg') ⟨by rw [zA 25 (by decide)]; exact hK.1, by rw [zA 26 (by decide)]; exact hK.2.1,
     by rw [zA 27 (by decide)]; exact hK.2.2⟩ (hok.trans ok2) (hlv.nl ok2.2.2.2.1) k0
    $$ HC HΦ Hlo HPN [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV HN K HP
  simp only [piF3]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `400027c8`: `lv op= e`: load the lvalue, the right-hand side at precedence `1`, the operator,
then store. -/
theorem pi_27c8 {v g : Nat → BitVec 64} {e3 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64} {op : Nat}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW kd + lvW kd))
    (hlv : LvOk r e3 kd i) (k0 : kd ≠ 0#32) (h24 : v 24 = BitVec.ofNat 64 op) (ho : 8 ≤ op)
    (ho' : op ≤ 26) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗ piF3 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x6bc#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  obtain ⟨-, -, -, -, -, -, -, -, -, hpu, -⟩ := bin_eff ⟨op, by omega⟩ ho
  obtain ⟨-, -, -, -, hpo, hpu, -⟩ := bin_eff ⟨op, by omega⟩ ho
  iintro #HC #HΦ #Hb #HPI Hlo #HPN ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20,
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
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  iapply pi_lvl hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (g := g) (e1 := e3) (kd := kd) (i := i)
    (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact R.2.2)
    (by rw [← hy]; sl_simp; exact lk) (by rw [← hy]; sl_simp; exact li) li16
    (fun h => by subst h; simp [lvW] at hs; omega) (fun h => by subst h; simp [lvW] at hs; omega)
    $$ HC HΦ HPN HV Hlo HW Hfs HE [Hcs] [-]
  · unfold lvCs; iexact Hcs
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x6c8#64 by rw [← hy]; sl_simp]
  iintro %y1 %hy1 Hlo HW HV Hfs HE Hcs
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have okL := lvLoad_okK (k := lvW kd) hok ⟨li16, lk4, ll, lg⟩ hbd.2 hbd.1
  have xA : Clobbers v y1 (1 :: callerSaved) := pp_cl_ext yA' hy1 (by decide)
  have x8 : y1 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have x0 : y1 0 = 0 := by rw [xA 0 (by decide)]; exact hv0
  sl_step Hc with HN
  all_goals try (rw [x8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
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
    · unfold lvCs; iexact Hcs
    rw [okL.2.2.2.1, ← hok.2.2.2.1]; iexact Hlc
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y2 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x6e8#64 by rw [← hy2]; sl_simp]
  iintro %y' %g' %e4 %⟨hy', hg', ok2⟩ Hlo HW HG HV HP HN
  have xB : Clobbers v y' (1 :: callerSaved) := pp_cl_ext yB hy' (by decide)
  have x8' : y' 8 = x 10 := by rw [xB 8 (by decide)]; exact R.2.2
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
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
  rw [show z 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x700#64 by rw [← hz]; sl_simp]
  iintro %z' %⟨hz', -⟩ Hlo HW HV Hfs HE
  rw [hpo, hpu] at *
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have okB := binK_ok ok3 (by omega) ho ho' hbd.2 hbd.1
  rw [show lvW kd + 1 + 1 - 1 = lvW kd + 1 by omega] at okB
  have uA : Clobbers v z' (1 :: callerSaved) := pp_cl_ext zA hz' (by decide)
  iapply pi_280c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z') (g := g') (pir_cl R uA (by decide))
    (hF.trans hg') ⟨by rw [uA 25 (by decide)]; exact hK.1, by rw [uA 26 (by decide)]; exact hK.2.1,
     by rw [uA 27 (by decide)]; exact hK.2.2⟩ okB
    (LvOk.nl ⟨lk, li, li16, lk4, ll, lg⟩ (okB.2.2.2.1.trans hok.2.2.2.1.symm)) k0
    $$ HC HΦ Hlo HPN [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV HN K
    [HT Hfs HE Hcs Hlc]
  · simp only [piF3]; iframe
  iapply pSt_eq.2; iframe HT
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · rw [ee_ins, emitIns_ni]; iexists cs; iframe Hcs; ipureintro; rw [emitIns_nc]; exact hcs
  rw [okB.2.2.2.1, ← ok3.2.2.2.1]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002ae4`: `lv[k] op= e`: `DUP2` the object and the key, then as `400027c8`. -/
theorem pi_2ae4 {v g : Nat → BitVec 64} {e3 : Em} {i : Nat} {r : BitVec 64} {op : Nat}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW 3#32))
    (hlv : LvOk r e3 3#32 i) (h24 : v 24 = BitVec.ofNat 64 op) (ho : 8 ≤ op) (ho' : op ≤ 26) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN 3#32 i -∗ piF3 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x9f0#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  have hs := hok.2.2.1
  simp only [show lvW 3#32 = 2 by decide] at hok hs
  iintro #HC #HΦ #Hb #HPI Hlo #HPN HF3 HW HG HV HN K HP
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
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0xa04#64 by rw [← hy]; sl_simp]
  iintro %y1 %⟨hy1, -⟩ Hlo HW HV Hfs HE
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have okD := dup2_ok hok (by omega) hbd.2 hbd.1
  have xA : Clobbers v y1 (1 :: callerSaved) := pp_cl_ext yA' hy1 (by decide)
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply pi_27c8 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g) (kd := 3#32) (op := op)
    (pir_cl R zA (by decide)) hF
    ⟨by rw [zA 25 (by decide)]; exact hK.1, by rw [zA 26 (by decide)]; exact hK.2.1,
     by rw [zA 27 (by decide)]; exact hK.2.2⟩ (by simpa [lvW] using okD)
    (hlv.nl (okD.2.2.2.1.trans hok.2.2.2.1.symm)) (by decide) (by rw [zA 24 (by decide)]; exact h24) ho ho'
    $$ HC HΦ Hb HPI Hlo HPN HF3 HW HG HV HN K [HT Hfs HE Hcs Hlc]
  iapply pSt_eq.2; iframe HT
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · rw [ee_ins, emitIns_ni]; iexists cs; iframe Hcs; ipureintro; rw [emitIns_nc]; exact hcs
  rw [okD.2.2.2.1, ← hok.2.2.2.1]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002db4`: `lv.p op= e`: `DUP` the object, then as `400027c8`. -/
theorem pi_2db4 {v g : Nat → BitVec 64} {e3 : Em} {i : Nat} {r : BitVec 64} {op : Nat}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW 4#32))
    (hlv : LvOk r e3 4#32 i) (h24 : v 24 = BitVec.ofNat 64 op) (ho : 8 ≤ op) (ho' : op ≤ 26) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN 4#32 i -∗
      piF3 x r -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗
      ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x9d8#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  have hs := hok.2.2.1
  simp only [show lvW 4#32 = 1 by decide] at hok hs
  iintro #HC #HΦ #Hb #HPI Hlo #HPN HF3 HW HG HV HN K HP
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
  iapply pi_eoe hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (g := g) (e1 := e3) (op := 2) (pops := 1)
    (pushes := 2) (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; try exact R.2.2)
    (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by decide) (by omega)
    (by decide) $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x9ec#64 by rw [← hy]; sl_simp]
  iintro %y1 %⟨hy1, -⟩ Hlo HW HV Hfs HE
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have okD : ExprOk e (e3.emitOpEffect 2 1 2) opn 2 := by
    have := ins_ok (args := []) hok (op := 2) (by decide) (by decide) (by decide) (by decide) (by omega)
      hbd.2 hbd.1 (by nop) (by nop) (by nop)
    exact this
  have xA : Clobbers v y1 (1 :: callerSaved) := pp_cl_ext yA' hy1 (by decide)
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  iapply pi_27c8 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g) (kd := 4#32) (op := op)
    (pir_cl R zA (by decide)) hF
    ⟨by rw [zA 25 (by decide)]; exact hK.1, by rw [zA 26 (by decide)]; exact hK.2.1,
     by rw [zA 27 (by decide)]; exact hK.2.2⟩ (by simpa [lvW] using okD)
    (hlv.nl (okD.2.2.2.1.trans hok.2.2.2.1.symm)) (by decide) (by rw [zA 24 (by decide)]; exact h24) ho ho'
    $$ HC HΦ Hb HPI Hlo HPN HF3 HW HG HV HN K [HT Hfs HE Hcs Hlc]
  iapply pSt_eq.2; iframe HT
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · rw [ee_ins, emitIns_ni]; iexists cs; iframe Hcs; ipureintro; rw [emitIns_nc]; exact hcs
  rw [okD.2.2.2.1, ← hok.2.2.2.1]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002744`: an assignment operator (`s8` its opcode, or `-1` for `=`): consume it, then
dispatch. -/
theorem pi_2744 {v g : Nat → BitVec 64} {e3 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW kd))
    (hlv : LvOk r e3 kd i) (k0 : kd ≠ 0#32) (h23 : v 23 = BitVec.signExtend 64 kd)
    (h24 : v 24 = -1#64 ∨ ∃ op, v 24 = BitVec.ofNat 64 op ∧ 8 ≤ op ∧ op ≤ 26) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗ piF3 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x630#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI Hlo #HPN ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20,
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
      $$ HC HΦ Hb HPI Hlo HPN [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV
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
      $$ HC HΦ Hb HPI Hlo HPN [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV
      HN K [HT HX]
    · simp only [piF3]; iframe
    iapply pSt_eq.2; iframe
  sl_step Hc
  sl_step Hc
  sl_cases h4
  · sl_regs z hz
    have zA : Clobbers w z [15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w [15])
    have k4 : kd = 4#32 := by
      sl_simp at h4; rw [w23] at h4; bv_decide
    subst k4
    iapply pi_2db4 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g1) (op := op)
      (pir_cl R' zA (by decide))
      (hF.trans hg1) ⟨by rw [zA 25 (by decide)]; exact hK'.1, by rw [zA 26 (by decide)]; exact hK'.2.1,
       by rw [zA 27 (by decide)]; exact hK'.2.2⟩ hok hlv (by rw [zA 24 (by decide), w24]; exact h24) ho ho'
      $$ HC HΦ Hb HPI Hlo HPN [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV
      HN K [HT HX]
    · simp only [piF3]; iframe
    iapply pSt_eq.2; iframe
  sl_regs z hz
  have zA : Clobbers w z [15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w [15])
  have k3 : kd ≠ 3#32 := by
    intro k3; apply h3; sl_simp; rw [w23, k3]; bv_decide
  have k4 : kd ≠ 4#32 := by
    intro k4; apply h4; sl_simp; rw [w23, k4]; bv_decide
  have hlw : lvW kd = 0 := by simp [lvW, k0, k3, k4]
  iapply pi_27c8 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (g := g1) (op := op)
    (pir_cl R' zA (by decide))
    (hF.trans hg1) ⟨by rw [zA 25 (by decide)]; exact hK'.1, by rw [zA 26 (by decide)]; exact hK'.2.1,
     by rw [zA 27 (by decide)]; exact hK'.2.2⟩ (by rw [hlw]; rw [hlw] at hok; exact hok) hlv k0
    (by rw [zA 24 (by decide), w24]; exact h24) ho ho'
    $$ HC HΦ Hb HPI Hlo HPN [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1] HW HG HV
    HN K [HT HX]
  · simp only [piF3]; iframe
  iapply pSt_eq.2; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002210`: not an assignment: save `s9`-`s11`, load the lvalue and join the operator loop. -/
theorem pi_2210 {v g : Nat → BitVec 64} {e3 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW kd))
    (hlv : LvOk r e3 kd i) (h21 : v 21 = &puncts#64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗ piF3 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0xfc#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  obtain ⟨k25, k26, k27⟩ := hK
  iintro #HC #HΦ #Hb #HPI Hlo #HPN ⟨H6, A0, A1, A2, A3, A4, ⟨%a27, S27⟩, ⟨%a26, S26⟩, ⟨%a25, S25⟩, S24,
    S23, S22, S21, S20, S19, S18, S9, S8, S1⟩ HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with A0
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_step Hc with S25
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S26
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc with S27
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11] := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11])
  have yA' : Clobbers v y (1 :: callerSaved) := yA.mono (by decide)
  obtain ⟨lk, li, li16, lk4, ll, lg⟩ := hlv
  have hs := hok.2.2.1
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  iapply pi_lvl hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (g := g) (e1 := e3) (kd := kd) (i := i)
    (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact R.2.2)
    (by rw [← hy]; sl_simp; exact lk) (by rw [← hy]; sl_simp; exact li) li16
    (fun h => by subst h; simp [lvW] at hs; omega) (fun h => by subst h; simp [lvW] at hs; omega)
    $$ HC HΦ HPN HV Hlo HW Hfs HE [Hcs] [-]
  · unfold lvCs; iexact Hcs
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x114#64 by rw [← hy]; sl_simp]
  iintro %y1 %hy1 Hlo HW HV Hfs HE Hcs
  ihave ⟨%hbd, HE⟩ := emAt_ok $$ HE
  have okL := lvLoad_ok hok ⟨li16, lk4, ll, lg⟩ hbd.2 hbd.1
  have xA : Clobbers v y1 (1 :: callerSaved) := pp_cl_ext yA' hy1 (by decide)
  have x8 : y1 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc
  all_goals try (rw [x8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_regs u hu
  have uB : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu xA
  iapply pi_229c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u) (g := g) (pir_cl R uB (by decide))
    hF (by rw [uB 21 (by decide)]; exact h21) okL
    $$ HC HΦ Hb HPI [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1 HW HG HV HN K]
    [HL K0 K1 K2 K3 K4 K5 KD H2 Hfs HE Hcs Hlc]
  · simp only [piBd, piFr]; rw [← k25, ← k26, ← k27]; iframe
  iapply pSt_eq.2; isplitr [Hfs HE Hcs Hlc]
  · iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  simp only [psRest]; iframe Hfs HE; isplitr [Hlc]
  · unfold lvCs; iexact Hcs
  rw [okL.2.2.2.1, ← hok.2.2.2.1]; iexact Hlc

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40002200`: after the scan: an assignment if `s8 ≠ -2` and `prec ≤ 1`. -/
theorem pi_2200 {v g : Nat → BitVec 64} {e3 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e3 opn (lvW kd))
    (hlv : LvOk r e3 kd i) (k0 : kd ≠ 0#32) (h21 : v 21 = &puncts#64)
    (h23 : v 23 = BitVec.signExtend 64 kd) (h24 : S8ok (v 24)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗ piF3 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e3 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0xec#64, v, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hb #HPI Hlo #HPN HF3 HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_cases hm
  · sl_regs z hz
    have zA : Clobbers v z [15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v [15])
    iapply pi_2210 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (pir_cl R zA (by decide)) hF
      ⟨by rw [zA 25 (by decide)]; exact hK.1, by rw [zA 26 (by decide)]; exact hK.2.1,
       by rw [zA 27 (by decide)]; exact hK.2.2⟩ hok hlv (by rw [zA 21 (by decide)]; exact h21)
      $$ HC HΦ Hb HPI Hlo HPN HF3 HW HG HV HN K HP
  have h24' := s8_op h24 (by intro h; apply hm; sl_simp; rw [h, R.r0 hx0]; bv_decide)
  sl_step Hc
  sl_step Hc
  sl_cases hp
  · sl_regs z hz
    have zA : Clobbers v z [15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v [15])
    iapply pi_2744 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (pir_cl R zA (by decide)) hF
      ⟨by rw [zA 25 (by decide)]; exact hK.1, by rw [zA 26 (by decide)]; exact hK.2.1,
       by rw [zA 27 (by decide)]; exact hK.2.2⟩ hok hlv k0 (by rw [zA 23 (by decide)]; exact h23)
      (by rw [zA 24 (by decide)]; exact h24')
      $$ HC HΦ Hb HPI Hlo HPN HF3 HW HG HV HN K HP
  sl_regs z hz
  have zA : Clobbers v z [15] := by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers v v [15])
  iapply pi_2210 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z) (pir_cl R zA (by decide)) hF
    ⟨by rw [zA 25 (by decide)]; exact hK.1, by rw [zA 26 (by decide)]; exact hK.2.1,
     by rw [zA 27 (by decide)]; exact hK.2.2⟩ hok hlv (by rw [zA 21 (by decide)]; exact h21)
    $$ HC HΦ Hb HPI Hlo HPN HF3 HW HG HV HN K HP

section scan
variable {P : IP} {e3 : Em} {v0 g : Nat → BitVec 64} (h0 : v0 0 = 0) (h8 : v0 8 = x 10)
include h0 h8

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400021f4`: advance to the next assignment operator; at the null sentinel, leave. -/
theorem asg_f4 {v : Nat → BitVec 64} {i : Nat} (A : ASI v0 v i)
    (IH : i + 1 < 12 → ∀ v', ASI v0 v' (i + 1) →
      ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ P -∗ pSt (x 10) src bs s e3 ls -∗
        WP (AExpr.run ⟨&parse_prec_inner+0xdc#64, v', g⟩) {{ Φ }})
    (H : ∀ v', Clobbers v0 v' asgL → S8ok (v' 24) →
      ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ P -∗ pSt (x 10) src bs s e3 ls -∗
        WP (AExpr.run ⟨&parse_prec_inner+0xec#64, v', g⟩) {{ Φ }}) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ P -∗ pSt (x 10) src bs s e3 ls -∗
      WP (AExpr.run ⟨&parse_prec_inner+0xe0#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hA, hi, h18, h9, hs8⟩ := A
  have hv0 : v 0 = 0 := by rw [hA 0 (by decide)]; exact h0
  iintro #HC #Hb HP HS
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  have ha : &assignops#64 + BitVec.ofNat 64 (16 * (i + 1)) = v 9 + 8#64 := by
    rw [h9]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  ihave #HE := (show roImg pm ⊢ ptsN (v 9 + 8#64) .discard pm 8 (asgP (i + 1)) from
    ha ▸ asg_tbl (i + 1) (by omega)) $$ HI
  sl_step Hc with HE
  all_goals try exact hpm
  sl_step Hc
  sl_step Hc
  sl_cases e0
  all_goals try rw [hv0] at e0
  · have hi1 : i + 1 < 12 := by
      rcases Nat.lt_or_ge (i + 1) 12 with h | h
      · exact h
      · exact absurd (by rw [show i + 1 = 12 by omega]; rfl) e0
    sl_regs w hw
    have wA : Clobbers v w [9, 18] := by
      rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 18])
    iapply IH hi1 w ⟨pp_cl_ext hA wA (by decide), hi1, by rw [← hw]; sl_simp,
      by rw [← hw]; sl_simp; rw [h9]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega,
      by rw [wA 24 (by decide)]; exact hs8⟩ $$ HC Hb HP HS
  have hi1 : i + 1 = 12 := by
    rcases Nat.lt_or_ge (i + 1) 12 with h | h
    · exact absurd (Classical.not_not.1 e0) (asg_facts (i + 1) h).2.2.2.2.1
    · omega
  sl_regs w hw
  have wA : Clobbers v w [9, 18] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 18])
  iapply H w (pp_cl_ext hA wA (by decide)) (by rw [wA 24 (by decide)]; exact hs8) $$ HC Hb HP HS

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400021f0`: if the token is a punctuator, compare it with assignment operator `i`. -/
theorem asg_f0 {v : Nat → BitVec 64} {i : Nat} (A : ASI v0 v i)
    (H4 : ∀ v', ASI v0 v' i →
      ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ P -∗ pSt (x 10) src bs s e3 ls -∗
        WP (AExpr.run ⟨&parse_prec_inner+0xe0#64, v', g⟩) {{ Φ }}) :
    ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ P -∗ pSt (x 10) src bs s e3 ls -∗
      WP (AExpr.run ⟨&parse_prec_inner+0xdc#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hA, hi, h18, h9, hs8⟩ := A
  have hv0 : v 0 = 0 := by rw [hA 0 (by decide)]; exact h0
  have hv8 : v 8 = x 10 := by rw [hA 8 (by decide)]; exact h8
  have ac (w : Nat → BitVec 64) (hw : Clobbers v w (1 :: callerSaved)) : ASI v0 w i :=
    ⟨pp_cl_ext hA hw (by decide), hi, by rw [hw 18 (by decide)]; exact h18,
      by rw [hw 9 (by decide)]; exact h9, by rw [hw 24 (by decide)]; exact hs8⟩
  iintro #HC #Hb HQ HP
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
    iapply H4 w (ac w wA) $$ HC Hb HQ HP
  ihave #HS := asg_str (pm := pm) i hi $$ HI
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u [1, 10] := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10])
  iapply strlen_spec u g .discard pm hpm (asg i) (by rw [uA 0 (by decide)]; exact hv0) Φ $$ Hc [] [-]
  · rw [show u 10 = asgP i by rw [← hu]; sl_simp; exact h18]; iexact HS
  iintro - %x3 %⟨hc3, -⟩
  rw [show u 1 &&& ~~~1#64 = &parse_prec_inner+0x5b0#64 by rw [← hu]; sl_simp; try rfl]
  have xA : Clobbers v x3 (1 :: callerSaved) := (uA.mono (by decide)).trans (hc3.mono (by decide))
  have x8 : x3 8 = x 10 := by rw [xA 8 (by decide)]; exact hv8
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
    iapply H4 w (ac w wA) $$ HC Hb HQ [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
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
  iapply strncmp_spec z g .discard .discard rwPerm pm rfl hpm (bs.drop t1.off) (asg i)
    (by rw [zA 0 (by decide)]; exact hv0) Φ $$ Hc [] [] [-]
  · rw [show z 10 = src + BitVec.ofNat 64 t1.off by rw [← hz]; sl_simp]
    iapply cstr_dropQ t1.off (by omega); iexact Hb
  · rw [show z 11 = asgP i by rw [← hz]; sl_simp; rw [xA 18 (by decide)]; exact h18]; iexact HS
  iintro - - %x4 %⟨hc4, -⟩
  rw [show z 1 &&& ~~~1#64 = &parse_prec_inner+0x5c8#64 by rw [← hz]; sl_simp; try rfl]
  have yA : Clobbers v x4 (1 :: callerSaved) := zA.trans (hc4.mono (by decide))
  sl_step Hc
  sl_cases e2
  · sl_regs w hw
    have wA : Clobbers v w (1 :: callerSaved) := by rw [← hw]; eclobu yA
    iapply H4 w (ac w wA) $$ HC Hb HQ [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
    iapply pSt_eq.2; iframe HX
    iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
    iapply tokAt_eq.2; iframe
    ipureintro; exact ht1
  have y9 : x4 9 = &assignops+0x8#64 + BitVec.ofNat 64 (16 * i) := by rw [yA 9 (by decide)]; exact h9
  ihave #HQ' := asg_op (pm := pm) i hi $$ HI
  sl_step Hc with HQ'
  all_goals try (rw [y9]; try bv_omega)
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w (1 :: 24 :: callerSaved) := by rw [← hw]; eclobu (yA.mono (by decide))
  iapply H4 w ⟨pp_cl_ext hA wA (by decide), hi, by rw [wA 18 (by decide)]; exact h18,
      by rw [wA 9 (by decide)]; exact h9, by rw [← hw]; sl_simp; exact s8_aop i hi⟩
    $$ HC Hb HQ [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1

/-- The assignment operator scan, from operator `i`. -/
theorem asg_scan :
    ∀ k i v, i + k = 11 → ASI v0 v i →
      (∀ v', Clobbers v0 v' asgL → S8ok (v' 24) →
        ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ P -∗ pSt (x 10) src bs s e3 ls -∗
          WP (AExpr.run ⟨&parse_prec_inner+0xec#64, v', g⟩) {{ Φ }}) →
      ⊢ □ cCtx pm fa fn -∗ □ cstrQ src .discard rwPerm bs -∗ P -∗ pSt (x 10) src bs s e3 ls -∗
        WP (AExpr.run ⟨&parse_prec_inner+0xdc#64, v, g⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro i v hk hc H
    exact asg_f0 hx0 hgp hsp hsl hal hals hbs hsrc hn h0 h8 hc fun v' hc' =>
      asg_f4 hx0 hgp hsp hsl hal hals hbs hsrc hn h0 h8 hc' (fun h => absurd h (by omega)) H
  | succ k ih =>
    intro i v hk hc H
    exact asg_f0 hx0 hgp hsp hsl hal hals hbs hsrc hn h0 h8 hc fun v' hc' =>
      asg_f4 hx0 hgp hsp hsl hal hals hbs hsrc hn h0 h8 hc' (fun _ v2 hv2 => ih (i + 1) v2 (by omega) hv2 H) H

end scan

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `400021c4`: after the primary: spill the lvalue to `48(sp)`; an rvalue joins the operator loop,
an lvalue looks for an assignment operator. -/
theorem pi_21c4 {v g : Nat → BitVec 64} {e2 : Em} {kd : BitVec 32} {i : Nat} {r : BitVec 64}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (hok : ExprOk e e2 opn (lvW kd))
    (hlv : LvOk r e2 kd i) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ □ lvPN kd i -∗ piF2 x r -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e2 ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0xb0#64, v, g⟩) {{ Φ }} := by
  have hv0 := R.r0 hx0
  obtain ⟨k25, k26, k27⟩ := hK
  have lk := hlv.1
  iintro #HC #HΦ #Hb #HPI Hlo #HPN ⟨H6, ⟨%a0, A0⟩, A1, A2, A3, A4, S27, S26, S25, S24,
    S23, S22, S21, S20, S19, S18, S9, S8, S1⟩ HW HG HV HN K HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with A1
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_step Hc with A0
  all_goals try (rw [R.2.1]; try bv_omega)
  sl_step Hc
  sl_cases hz
  · have k0 : kd = 0#32 := by
      rw [lk] at hz; bv_decide
    subst k0
    icases S25 with ⟨%a25, S25⟩
    icases S26 with ⟨%a26, S26⟩
    icases S27 with ⟨%a27, S27⟩
    sl_step Hc
    sl_step Hc with S25
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S26
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc with S27
    all_goals try (rw [R.2.1]; try bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have uA : Clobbers v u [21, 23, 14] := by
      rw [← hu]; eclobu (fun _ _ => rfl : Clobbers v v [21, 23, 14])
    iapply pi_229c hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u) (g := g) (pir_cl R uA (by decide))
      hF (by rw [← hu]; sl_simp) (by simpa [lvW] using hok)
      $$ HC HΦ Hb HPI [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1 HW HG HV HN K]
      HP
    simp only [piBd, piFr]; rw [← k25, ← k26, ← k27]; iframe
  have k0 : kd ≠ 0#32 := by
    intro k0; apply hz; rw [lk, k0]; rfl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [9, 14, 18, 19, 21, 23, 24] := by
    rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [9, 14, 18, 19, 21, 23, 24])
  have R' : PIR x w := pir_cl R wA (by decide)
  have w21 : w 21 = &puncts#64 := by rw [← hw]; sl_simp
  have w23 : w 23 = BitVec.signExtend 64 kd := by rw [← hw]; sl_simp; rw [lk]
  iapply asg_scan hx0 hgp hsp hsl hal hals hbs hsrc hn (R'.r0 hx0) R'.2.2 (v0 := w)
    (P := iprop(□ Φ 1 ∗ □ PPI ∗ piLo x n ∗ □ lvPN kd i ∗ piF3 x r ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗
      nestAt (x 10) n ∗ ppiK x f Φ fa src bs s e opn ls n)) 11 0 w rfl
    ⟨fun _ _ => rfl, by decide, by rw [← hw]; sl_simp; rfl, by rw [← hw]; sl_simp; rfl,
      .inl (by rw [← hw]; sl_simp; bv_decide)⟩ ?_ $$ HC Hb [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20
      S19 S18 S9 S8 S1 HW HG HV HN K] HP
  · intro v' hc hs8
    iintro #HC #Hb ⟨#HΦ, #HPI, Hlo, #HPN, HF3, HW, HG, HV, HN, K⟩ HP
    iapply pi_2200 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := v') (pir_cl R' hc (by decide)) hF
      ⟨by rw [hc 25 (by decide), wA 25 (by decide)]; exact k25,
       by rw [hc 26 (by decide), wA 26 (by decide)]; exact k26,
       by rw [hc 27 (by decide), wA 27 (by decide)]; exact k27⟩ hok hlv k0
      (by rw [hc 21 (by decide)]; exact w21) (by rw [hc 23 (by decide)]; exact w23) hs8
      $$ HC HΦ Hb HPI Hlo HPN HF3 HW HG HV HN K HP
  simp only [piF3]; iframe
  isplitl; · iexact HΦ
  isplitl; · iexact HPI
  iexact HPN

theorem pi_21a8' {v g : Nat → BitVec 64}
    (R : PIR x v) (hF : FKeep f g) (hK : KeepS1 x v) (h9 : v 9 = 0) (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗ piLo x n -∗ piF1 x -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ nestAt (x 10) n -∗ ppiK x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x94#64, v, g⟩) {{ Φ }} :=
  pi_21a8 hx0 hgp hsp hsl hal hals hbs hsrc hn
    (fun _ _ _ _ _ _ R hF hK ok lv => pi_21c4 hx0 hgp hsp hsl hal hals hbs hsrc hn R hF hK ok lv)
    R hF hK h9 hI

spec_holds pi_2184' :=
  pi_2184 hx0 hgp hsp hsl hal hals hbs hsrc hn
    (fun _ _ R hF hK h9 => pi_21a8' hx0 hgp hsp hsl hal hals hbs hsrc hn R hF hK h9 hI)
    R hF hK h9 hI

end pi
