/-
`parse_prec_inner`: the binary operators.
-/
import JuicySteak.Sep.CompPPIW
import JuicySteak.Sep.CompPPIE
import JuicySteak.Sep.CompPPIAdv

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

omit G HG in
theorem pil_cl {x f v v' g : Nat → BitVec 64} {e e' : Em} {opn : List (Nat × Nat)} {L : List Nat}
    (h : PIL x f v g e e' opn) (hc : Clobbers v v' L)
    (hL : ∀ j ∈ L, j ∈ piL ∧ j ≠ 2 ∧ j ≠ 8 ∧ j ≠ 20 ∧ j ≠ 21 ∧ j ≠ 23 ∧ j ≠ 24 ∧ j ≠ 25) :
    PIL x f v' g e e' opn := by
  obtain ⟨R, hF, h21, h23, h20, h25, h24, hok⟩ := h
  refine ⟨pir_cl R hc fun j hj => ⟨(hL j hj).1, (hL j hj).2.1, (hL j hj).2.2.1⟩, hF, ?_, ?_, ?_, ?_, ?_, hok⟩
  · rw [hc 21 fun h' => (hL 21 h').2.2.2.2.1 rfl]; exact h21
  · rw [hc 23 fun h' => (hL 23 h').2.2.2.2.2.1 rfl]; exact h23
  · rw [hc 20 fun h' => (hL 20 h').2.2.2.1 rfl]; exact h20
  · rw [hc 25 fun h' => (hL 25 h').2.2.2.2.2.2.2 rfl]; exact h25
  · rw [hc 24 fun h' => (hL 24 h').2.2.2.2.2.2.1 rfl]; exact h24

omit G in
theorem pil_ok {x f v g g' : Nat → BitVec 64} {e e' e'' : Em} {opn : List (Nat × Nat)}
    (h : PIL x f v g e e' opn) (hg : FKeep g g') (hok : ExprOk e e'' opn 1) : PIL x f v g' e e'' opn :=
  ⟨h.1, h.2.1.trans hg, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, hok⟩

omit G HG in
theorem sx_ofInt {b : Int} (h0 : 0 ≤ b) (h1 : b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 b) = BitVec.ofNat 64 b.toNat := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [BitVec.ofInt_natCast, Int.toNat_natCast]
  exact ei_sx (by omega)

omit G HG in
@[simp] theorem eoe_nc (e : Em) (op a b : Nat) : (e.emitOpEffect op a b).nconsts = e.nconsts := rfl
omit G HG in
@[simp] theorem eoe_nl (e : Em) (op a b : Nat) : (e.emitOpEffect op a b).nlocals = e.nlocals := rfl
omit G HG in
@[simp] theorem eb_nc (e : Em) (b : BitVec 8) : (e.emitByte b).nconsts = e.nconsts := rfl
omit G HG in
@[simp] theorem eb_nl (e : Em) (b : BitVec 8) : (e.emitByte b).nlocals = e.nlocals := rfl
omit G HG in
@[simp] theorem setSp_nc (e : Em) (k : Nat) : (e.setSp k).nconsts = e.nconsts := rfl
omit G HG in
@[simp] theorem setSp_nl (e : Em) (k : Nat) : (e.setSp k).nlocals = e.nlocals := rfl
omit G HG in
@[simp] theorem patch_nc (e : Em) (a : Nat) : (e.patch a).nconsts = e.nconsts := rfl
omit G HG in
@[simp] theorem patch_nl (e : Em) (a : Nat) : (e.patch a).nlocals = e.nlocals := rfl
omit G HG in
@[simp] theorem eoe_ni (e : Em) (op a b : Nat) : (e.emitOpEffect op a b).nics = e.nics := rfl
omit G HG in
@[simp] theorem eb_ni (e : Em) (b : BitVec 8) : (e.emitByte b).nics = e.nics := rfl
omit G HG in
@[simp] theorem setSp_ni (e : Em) (k : Nat) : (e.setSp k).nics = e.nics := rfl
omit G HG in
@[simp] theorem patch_ni (e : Em) (a : Nat) : (e.patch a).nics = e.nics := rfl

@[simp] theorem eoe_sp (e : Em) (op a b : Nat) : (e.emitOpEffect op a b).sp = e.sp - a + b := rfl
@[simp] theorem eb_sp (e : Em) (b : BitVec 8) : (e.emitByte b).sp = e.sp := rfl

omit G HG in
/-- An open jump's operand lies inside the code. -/
theorem opn_len {e : Em} {opn : List (Nat × Nat)} {a d : Nat} (hI : e.Inv opn) (h : (a, d) ∈ opn) :
    a + 1 < e.len := by
  obtain ⟨pc, rfl, hpc, hd, hj⟩ := hI.2.2.2.2.2.2.2.2.2.2.2.2 a d h
  have hs := hI.size_le hpc hd
  have h3 : opSize (e.byte pc) = 3 := by
    rcases hj with h | h | h <;> rw [h] <;> decide
  omega

omit G HG in
theorem disp_ab {p : Nat} (h2 : 2 ≤ p) (h12 : p ≤ 12) (hne : p ≠ 2) :
    (¬ 1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p + 18446744073709551613#64)) →
      p = 3 ∨ p = 4) ∧
    (1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p + 18446744073709551613#64)) →
      5 ≤ p) := by
  have k : ∀ b : BitVec 64, 2#64 ≤ b → b ≤ 12#64 → b ≠ 2#64 →
      (¬ 1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 18446744073709551613#64)) →
        b = 3#64 ∨ b = 4#64) ∧
      (1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 18446744073709551613#64)) → 5#64 ≤ b) := by
    intro b; bv_decide
  have hp : (BitVec.ofNat 64 p).toNat = p := by simp; omega
  obtain ⟨k1, k2⟩ := k (BitVec.ofNat 64 p) (by rw [BitVec.le_def]; simp; omega)
    (by rw [BitVec.le_def]; simp; omega) (fun h => hne (by rw [← hp, h]; rfl))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases k1 h with h | h
    · left; rw [← hp, h]; rfl
    · right; rw [← hp, h]; rfl
  · have := k2 h; rw [BitVec.le_def] at this; simp at this; omega

omit G HG in
theorem add1 {p : Nat} (h : p < 2 ^ 16) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p + 1#64)) = BitVec.ofNat 64 (p + 1) := by
  have k : ∀ b : BitVec 64, b < 0x10000#64 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 1#64)) =
      b + 1#64 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp

omit G HG in
theorem sub2 {L : Nat} (h2 : 2 ≤ L) (h : L < 2 ^ 16) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 L) +
      18446744073709551614#64)) = BitVec.ofNat 64 (L - 2) := by
  have k : ∀ b : BitVec 32, 2#32 ≤ b → b < 0x10000#32 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 b + 18446744073709551614#64)) = (b - 2#32).setWidth 64 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.le_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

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
/-- `400023fc`: reload the token kind and go back to the operator loop head. -/
theorem pi_23fc {v g : Nat → BitVec 64} {e' : Em} (hL : PIL x f v g e e' opn) :
    ⊢ textCode -∗ piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x2e8#64, v, g⟩) {{ Φ }} := by
  have h8 := hL.1.2.2
  iintro #Hc IH HB HP
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc
  all_goals try (rw [h8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
  iapply IH $$ %w %g %e' %(pil_cl hL wA (by decide)) HB [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `400023c8`: an arithmetic or comparison operator: the right operand, then the operator. -/
theorem pi_gen {v g : Nat → BitVec 64} {e' : Em} {i : Nat} (hi : i < 22) (h5 : 5 ≤ bprec i)
    (hL : PIL x f v g e e' opn) (h18 : v 18 = BitVec.ofNat 64 (bprec i + 1))
    (h19 : v 19 = &puncts#64 + BitVec.ofNat 64 (16 * i)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x2b4#64, v, g⟩) {{ Φ }} := by
  obtain ⟨R, hF, h21, h23, h20, h25, h24, hok⟩ := id hL
  obtain ⟨-, -, -, -, -, -, hp12, -, -, -, hbo⟩ := bin_facts i hi
  obtain ⟨hb8, hb26⟩ := hbo h5
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  iintro #HC #HΦ #Hb #HPI IH ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HI := rtCtx_ro $$ HR
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [R.2.2]; try bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    icases HFr with ⟨-, -, -, -, A3, -⟩
    iapply pi_err64 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; try exact R.2.1) (by rw [← hw2]; sl_simp; try exact hv0)
      (by rw [← hw2]; sl_simp; try exact hv3) $$ HC HΦ HV Hlo HW A3
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; apply hlt; try rw [h24]
    decide
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y [1, 10, 11, 14, 15] := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v [1, 10, 11, 14, 15])
  have yA' : Clobbers v y (1 :: callerSaved) := yA.mono (by decide)
  have y2 : y 2 = x 2 - 192 := by rw [yA 2 (by decide)]; exact R.2.1
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact R.2.2
  iapply pi_call hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (prec := bprec i + 1) (opn1 := opn) y2
    (by rw [yA 0 (by decide)]; exact hv0) (by rw [yA 3 (by decide)]; exact hv3) y10
    (by rw [← hy]; sl_simp; exact h18) (by omega) hn1 hok.2.1 $$ HC HΦ Hb HPI Hlo HW HG HV HP [HN] [-]
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x2d0#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e2 %⟨hy', hg', ok2⟩ Hlo HW HG HV HP HN
  have xA : Clobbers v y' (1 :: callerSaved) := cl_ext yA' hy' (by decide)
  have x8' : y' 8 = x 10 := by rw [xA 8 (by decide)]; exact R.2.2
  have x19 : y' 19 = &puncts#64 + BitVec.ofNat 64 (16 * i) := by rw [xA 19 (by decide)]; exact h19
  ihave #HO := bin_op (pm := pm) i hi $$ HI
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc with HN
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc with HO
  all_goals try (rw [x19]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [x8']; try bv_omega)
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu xA
  obtain ⟨f1, -, -, -, f5, f6, -⟩ := bin_eff ⟨(bop i).toNat, by omega⟩ (by simp; omega)
  simp only at f5 f6
  have hs2 : e2.sp = e.sp + 2 := by rw [ok2.2.2.1, hok.2.2.1]
  iapply pi_eop hx0 hgp hsp hsl hal hals hbs hsrc (y := z) (g := g') (e1 := e2) (op := (bop i).toNat)
    (by rw [zA 2 (by decide)]; exact R.2.1) (by rw [zA 0 (by decide)]; exact hv0)
    (by rw [zA 3 (by decide)]; exact hv3) (by rw [← hz]; sl_simp; try exact x8')
    (by rw [← hz]; sl_simp; exact sx_ofInt (by omega) (by omega)) (by omega) (by rw [f5]; omega)
    $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show z 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x2e8#64 by rw [← hz]; sl_simp]
  iintro %z' %⟨hz', -⟩ Hlo HW HV Hfs HE
  ihave ⟨%hb, HE⟩ := emAt_ok $$ HE
  rw [f5, f6] at hb
  ihave HE : emAt s (e2.emitOpEffect (bop i).toNat 2 1) $$ [HE]
  · rw [← f5, ← f6]; iexact HE
  have wA : Clobbers v z' (1 :: callerSaved) := cl_ext zA hz' (by decide)
  iapply pi_23fc hx0 hgp hsp hsl hal hals hbs hsrc hn (v := z') (g := g')
    (pil_ok (pil_cl hL wA (by decide)) hg' (bin_ok hok ok2 (by omega) (by omega) hb.2 hb.1))
    $$ Hc IH [Hlo HFr HW HG HV HN K] [HT Hfs HE Hcs Hlc]
  · simp only [piBd]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest, eoe_nc, eoe_nl, eoe_ni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400024c8`: reload the token kind and go back to the operator loop head. -/
theorem pi_24c8 {v g : Nat → BitVec 64} {e' : Em} (hL : PIL x f v g e e' opn) :
    ⊢ textCode -∗ piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x3b4#64, v, g⟩) {{ Φ }} := by
  have h8 := hL.1.2.2
  iintro #Hc IH HB HP
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨%ht1, K0, K1, K2, K3, K4, K5, KD⟩ := tokAt_eq.1 $$ H1
  ihave ⟨K0a, K0b⟩ := cs_split8 _ _ $$ K0
  sl_step Hc
  all_goals try (rw [h8]; try bv_omega)
  ihave K0 := ptsN_join8 _ _ $$ [K0a K0b]
  · iframe
  sl_step Hc
  sl_regs w hw
  have wA : Clobbers v w [15] := by rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v [15])
  iapply IH $$ %w %g %e' %(pil_cl hL wA (by decide)) HB [HL K0 K1 K2 K3 K4 K5 KD H2 HX]
  iapply pSt_eq.2; iframe HX
  iapply cTk_eq.2; iexists o, ln, t1, t2; iframe HL H2
  iapply tokAt_eq.2; iframe
  ipureintro; exact ht1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `400024a0`: patch the open jump at `a` to the next instruction, mark it a jump target. -/
theorem pi_patch {w g : Nat → BitVec 64} {e5 : Em} {a : Nat} {pc pd pt : Addr} {cap : Nat}
    (hok : emOk e5 cap) (ha : a + 1 < e5.len) (h8 : w 8 = x 10) (h9 : w 9 = BitVec.ofNat 64 a)
    (h13 : w 13 = pc) (h14 : w 14 = s + 24576#64)
    (h15 : w 15 = BitVec.signExtend 64 (BitVec.ofNat 32 e5.code.length)) (h20 : w 20 = 1#64) :
    ⊢ textCode -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAtU s e5 pc pd pt cap -∗
      (∀ w', ⌜Clobbers w w' [14, 15]⌝ -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e5.patch a) -∗ WP (AExpr.run ⟨&parse_prec_inner+0x3b4#64, w', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x38c#64, w, g⟩) {{ Φ }} := by
  iintro #Hc Hfs HU K
  unfold emAtU
  icases HU with ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  unfold Em.len at ha
  ihave ⟨%w1, %hw1, Hb, KB⟩ := gbuf_setB a (by omega) hok.2.1 $$ Bc
  sl_step Hc
  all_goals try (rw [h14]; bv_omega)
  sl_step Hc
  sl_step Hc with Hb
  all_goals try (rw [h13, h9]; bv_omega)
  ihave Bc := KB $$ Hb
  ihave ⟨%w2, %hw2, Hb, KB⟩ := gbuf_setB (a + 1) (by simp; omega) (by simp; exact hok.2.1) $$ Bc
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with Hb
  all_goals try (rw [h9]; bv_omega)
  ihave Bc := KB $$ Hb
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try bv_omega
  sl_regs w' hw'
  have hl16 : e5.code.length < 2 ^ 16 := by have := hok.2.2.2.1; omega
  rw [h15, h20, cs_b0 hl16, cs_b1 hl16, cs_ext32] at *
  iapply K $$ %w' %(by rw [← hw']; eclobu (fun _ _ => rfl : Clobbers w w [14, 15])) Hfs
  unfold emAt bufAt
  dsimp only [Em.patch, Em.len]
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, -⟩, hinv⟩ := hok
  isplitr; · ipureintro; exact ⟨b1, b2, b3, b4, b5, b6, by omega⟩
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap
    isplitr; · ipureintro; simp only [List.length_set]; exact hinv
    simp only [List.length_set]
    iframe
  iframe
  iapply ptsN_cong rfl (by rfl) $$ H3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40002404`: `&&` / `||` (precedence `p` = 4 / 3). -/
theorem pi_andor {v g : Nat → BitVec 64} {e' : Em} {p : Nat} (hp : p = 3 ∨ p = 4)
    (hL : PIL x f v g e e' opn) (h9 : v 9 = BitVec.ofNat 64 p)
    (h18 : v 18 = BitVec.ofNat 64 (p + 1)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x2f0#64, v, g⟩) {{ Φ }} := by
  obtain ⟨R, hF, h21, h23, h20, h25, h24, hok⟩ := id hL
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  have hJ : (if p = 3 then 35 else 34) = 34 ∨ (if p = 3 then 35 else 34) = 35 := by
    split <;> simp
  generalize hJd : (if p = 3 then 35 else 34) = J at hJ
  iintro #HC #HΦ #Hb #HPI IH ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  have hs1 : e'.sp = e.sp + 1 := hok.2.2.1
  iapply pi_eoe hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (g := g) (e1 := e') (op := 2) (pops := 1)
    (pushes := 2) (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact R.2.2)
    (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by omega) (by omega)
    (by omega) $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x304#64 by rw [← hy]; sl_simp]
  iintro %y1 %⟨hy1, -⟩ Hlo HW HV Hfs HE
  have A1 : Clobbers v y1 (1 :: callerSaved) := cl_ext yA hy1 (by decide)
  have x9 : y1 9 = BitVec.ofNat 64 p := by rw [A1 9 (by decide)]; exact h9
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zA : Clobbers v z (1 :: callerSaved) := by rw [← hz]; eclobu A1
  have hcJ : cPops J = 1 ∧ cPushes J = 0 := by rcases hJ with rfl | rfl <;> decide
  iapply pi_eop hx0 hgp hsp hsl hal hals hbs hsrc (y := z) (g := g)
    (e1 := e'.emitOpEffect 2 1 2) (op := J)
    (by rw [zA 2 (by decide)]; exact R.2.1) (by rw [zA 0 (by decide)]; exact hv0)
    (by rw [zA 3 (by decide)]; exact hv3) (by rw [← hz]; sl_simp; rw [A1 8 (by decide)]; exact R.2.2)
    (by rw [← hz, ← hJd]; sl_simp; rw [x9]; rcases hp with rfl | rfl <;> decide)
    (by rcases hJ with rfl | rfl <;> decide) (by rw [hcJ.1]; simp only [eoe_sp]; omega)
    $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show z 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x318#64 by rw [← hz]; sl_simp]
  iintro %z1 %⟨hz1, -⟩ Hlo HW HV Hfs HE
  ihave HE : emAt s ((e'.emitOpEffect 2 1 2).emitOpEffect J 1 0) $$ [HE]
  · rw [← hcJ.1, ← hcJ.2]; iexact HE
  have A2 : Clobbers v z1 (1 :: callerSaved) := cl_ext zA hz1 (by decide)
  have z8 : z1 8 = x 10 := by rw [A2 8 (by decide)]; exact R.2.2
  sl_step Hc
  all_goals try (rw [z8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu A2
  iapply pi_eb hx0 hgp hsp hsl hal hals hbs hsrc (y := u) (g := g) (b := 255#8)
    (by rw [uA 2 (by decide)]; exact R.2.1) (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [← hu]; sl_simp)
    (by rw [← hu]; sl_simp; rw [A2 0 (by decide), hv0]; rfl)
    $$ HC HΦ HV Hlo HW HE [-]
  rw [show u 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x324#64 by rw [← hu]; sl_simp]
  iintro %u1 %hu1 Hlo HW HV HE
  have A3 : Clobbers v u1 (1 :: callerSaved) := cl_ext uA hu1 (by decide)
  have u8 : u1 8 = x 10 := by rw [A3 8 (by decide)]; exact R.2.2
  sl_step Hc
  all_goals try (rw [u8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs t ht
  have tA : Clobbers v t (1 :: callerSaved) := by rw [← ht]; eclobu A3
  iapply pi_eb hx0 hgp hsp hsl hal hals hbs hsrc (y := t) (g := g) (b := 255#8)
    (by rw [tA 2 (by decide)]; exact R.2.1) (by rw [tA 0 (by decide)]; exact hv0)
    (by rw [tA 3 (by decide)]; exact hv3) (by rw [← ht]; sl_simp)
    (by rw [← ht]; sl_simp; rw [A3 0 (by decide), hv0]; rfl)
    $$ HC HΦ HV Hlo HW HE [-]
  rw [show t 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x330#64 by rw [← ht]; sl_simp]
  iintro %t1 %ht1 Hlo HW HV HE
  have A4 : Clobbers v t1 (1 :: callerSaved) := cl_ext tA ht1 (by decide)
  have t8 : t1 8 = x 10 := by rw [A4 8 (by decide)]; exact R.2.2
  ihave ⟨%hl3, Hl, KL⟩ := emAt_len $$ HE
  generalize he3 : (((e'.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8 = e3
    at hl3 ⊢
  sl_step Hc
  all_goals try (rw [t8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  ihave HE := KL $$ Hl
  sl_regs q hq
  have qA : Clobbers v q (1 :: 9 :: callerSaved) := by
    rw [← hq]; eclobu (A4.mono (by decide) : Clobbers v t1 (1 :: 9 :: callerSaved))
  have q9 : q 9 = BitVec.signExtend 64 (BitVec.ofNat 32 e3.len) := by rw [← hq]; sl_simp
  have hl3' : e3.len = e'.len + 4 := by
    rw [← he3]; simp only [emitByte_len, emitOpEffect_len]
  have hs3 : e3.sp = e.sp + 1 := by rw [← he3]; simp only [eb_sp, eoe_sp]; omega
  iapply pi_eoe hx0 hgp hsp hsl hal hals hbs hsrc (y := q) (g := g) (e1 := e3) (op := 1) (pops := 1)
    (pushes := 0) (by rw [qA 2 (by decide)]; exact R.2.1) (by rw [qA 0 (by decide)]; exact hv0)
    (by rw [qA 3 (by decide)]; exact hv3) (by rw [← hq]; sl_simp; rw [A4 8 (by decide)]; exact R.2.2)
    (by rw [← hq]; sl_simp; try (rw [A4 0 (by decide), hv0]; rfl)) (by rw [← hq]; sl_simp; try (rw [A4 0 (by decide), hv0]; rfl))
    (by rw [← hq]; sl_simp; try (rw [A4 0 (by decide), hv0]; rfl)) (by omega) (by omega)
    (by omega) $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show q 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x34c#64 by rw [← hq]; sl_simp]
  iintro %q1 %⟨hq1, -⟩ Hlo HW HV Hfs HE
  have A5 : Clobbers v q1 (1 :: 9 :: callerSaved) := cl_ext qA hq1 (by decide)
  have r9 : q1 9 = BitVec.signExtend 64 (BitVec.ofNat 32 (e'.len + 4)) := by
    rw [← hl3', ← q9]; exact hq1 9 (by decide)
  ihave ⟨%hb4, HE⟩ := emAt_ok $$ HE
  subst he3
  have ok4 := andor_ok hJ hok hb4.2 hb4.1
  generalize he4 : ((((e'.emitOpEffect 2 1 2).emitOpEffect J 1 0).emitByte 255#8).emitByte 255#8).emitOpEffect
    1 1 0 = e4 at ok4 hb4 ⊢
  have r8 : q1 8 = x 10 := by rw [A5 8 (by decide)]; exact R.2.2
  sl_step Hc with HN
  all_goals try (rw [r8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [r8]; try bv_omega)
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    icases HFr with ⟨-, -, -, -, A3, -⟩
    iapply pi_err64 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; rw [A5 2 (by decide)]; exact R.2.1)
      (by rw [← hw2]; sl_simp; rw [A5 0 (by decide)]; exact hv0)
      (by rw [← hw2]; sl_simp; rw [A5 3 (by decide)]; exact hv3) $$ HC HΦ HV Hlo HW A3
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; apply hlt; try rw [A5 24 (by decide), h24]
    decide
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: 9 :: callerSaved) := by
    rw [← hy]; eclobu A5
  have hp13 : p + 1 ≤ 13 := by omega
  iapply pi_call hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (prec := p + 1) (e1 := e4)
    (opn1 := (e'.len + 2, e.sp + 1) :: opn) (ls := ls)
    (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact r8)
    (by rw [← hy]; sl_simp; rw [A5 18 (by decide)]; exact h18) hp13 hn1 ok4.2.1
    $$ HC HΦ Hb HPI Hlo HW HG HV [HT Hfs HE Hcs Hlc] [HN] [-]
  · iapply pSt_eq.2; iframe HT; rw [← he4]; simp only [psRest, eoe_nc, eoe_nl, eoe_ni, eb_nc, eb_nl, eb_ni]; iframe
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x368#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e5 %⟨hy', hg', ok5⟩ Hlo HW HG HV HP HN
  have B : Clobbers v y' (1 :: 9 :: callerSaved) := cl_ext yA hy' (by decide)
  have b8 : y' 8 = x 10 := by rw [B 8 (by decide)]; exact R.2.2
  have b9 : y' 9 = BitVec.signExtend 64 (BitVec.ofNat 32 (e'.len + 4)) := by
    rw [hy' 9 (by decide), ← hy]; sl_simp; exact r9
  have ok45 := ok4.trans ok5
  have ha := opn_len ok45.2.1 (List.mem_cons_self ..)
  have hs5 : e5.sp = e.sp + 1 := by rw [ok45.2.2.1]
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%pc, %pd, %pt, %cap, %hok5, HU⟩ := emAt_open $$ HE
  unfold emAtU
  icases HU with ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  sl_step Hc with HN
  all_goals try (rw [b8]; try bv_omega)
  sl_step Hc
  all_goals try (rw [b8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try (rw [b8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs w hw
  have wA : Clobbers v w (1 :: 9 :: callerSaved) := by rw [← hw]; eclobu B
  have hl4 : e'.len + 4 < 2 ^ 16 := by
    have := hb4.1; rw [← he4] at this; simp only [emitOpEffect_len, emitByte_len] at this; omega
  iapply pi_patch hx0 hgp hsp hsl hal hals hbs hsrc hn (w := w) (g := g') (e5 := e5) (a := e'.len + 2)
    (pc := pc) (pd := pd) (pt := pt) (cap := cap)
    hok5 ha (by rw [← hw]; sl_simp; exact b8) (by rw [← hw]; sl_simp; rw [b9]; exact sub2 (by omega) hl4)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp; rw [B 20 (by decide)]; exact h20) $$ Hc Hfs [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6] [-]
  · unfold emAtU; iframe
  iintro %w' %hw' Hfs HE
  have wA' : Clobbers v w' (1 :: 9 :: callerSaved) := cl_ext wA hw' (by decide)
  iapply pi_24c8 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w') (g := g')
    (pil_ok (pil_cl hL wA' (by decide)) hg' (patch_ok ok45 hs5)) $$ Hc IH [Hlo HFr HW HG HV HN K]
    [HT Hfs HE Hcs Hlc]
  · simp only [piBd]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest, patch_nc, patch_nl, patch_ni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 32000000 in
/-- `400024d0`: the conditional operator `c ? a : b`. -/
theorem pi_tern {v g : Nat → BitVec 64} {e' : Em} (hL : PIL x f v g e e' opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x3bc#64, v, g⟩) {{ Φ }} := by
  obtain ⟨R, hF, h21, h23, h20, h25, h24, hok⟩ := id hL
  have hv0 := R.r0 hx0
  have hv3 := R.r3 hgp
  have hs1 : e'.sp = e.sp + 1 := hok.2.2.1
  iintro #HC #HΦ #Hb #HPI IH ⟨Hlo, HFr, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  -- `emit_op_effect(c, JMP_IF_FALSE, 1, 0)` and two placeholder bytes
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: callerSaved) := by
    rw [← hy]; eclobu (fun _ _ => rfl : Clobbers v v (1 :: callerSaved))
  iapply pi_eoe hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (g := g) (e1 := e') (op := 34) (pops := 1)
    (pushes := 0) (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact R.2.2)
    (by rw [← hy]; sl_simp; try first | rfl | decide | (rw [hv0]; rfl))
    (by rw [← hy]; sl_simp; try first | rfl | decide | (rw [hv0]; rfl))
    (by rw [← hy]; sl_simp; try first | rfl | decide | (rw [hv0]; rfl)) (by omega) (by omega)
    (by omega) $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x3d0#64 by rw [← hy]; sl_simp]
  iintro %y1 %⟨hy1, -⟩ Hlo HW HV Hfs HE
  have A1 : Clobbers v y1 (1 :: callerSaved) := cl_ext yA hy1 (by decide)
  have a8 : y1 8 = x 10 := by rw [A1 8 (by decide)]; exact R.2.2
  sl_step Hc
  all_goals try (rw [a8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: callerSaved) := by rw [← hu]; eclobu A1
  iapply pi_eb hx0 hgp hsp hsl hal hals hbs hsrc (y := u) (g := g) (b := 255#8)
    (by rw [uA 2 (by decide)]; exact R.2.1) (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [← hu]; sl_simp)
    (by rw [← hu]; sl_simp; rw [A1 0 (by decide), hv0]; rfl)
    $$ HC HΦ HV Hlo HW HE [-]
  rw [show u 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x3dc#64 by rw [← hu]; sl_simp]
  iintro %u1 %hu1 Hlo HW HV HE
  have A2 : Clobbers v u1 (1 :: callerSaved) := cl_ext uA hu1 (by decide)
  have u8 : u1 8 = x 10 := by rw [A2 8 (by decide)]; exact R.2.2
  sl_step Hc
  all_goals try (rw [u8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs t ht
  have tA : Clobbers v t (1 :: callerSaved) := by rw [← ht]; eclobu A2
  iapply pi_eb hx0 hgp hsp hsl hal hals hbs hsrc (y := t) (g := g) (b := 255#8)
    (by rw [tA 2 (by decide)]; exact R.2.1) (by rw [tA 0 (by decide)]; exact hv0)
    (by rw [tA 3 (by decide)]; exact hv3) (by rw [← ht]; sl_simp)
    (by rw [← ht]; sl_simp; rw [A2 0 (by decide), hv0]; rfl)
    $$ HC HΦ HV Hlo HW HE [-]
  rw [show t 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x3e8#64 by rw [← ht]; sl_simp]
  iintro %t1 %ht1 Hlo HW HV HE
  have A3 : Clobbers v t1 (1 :: callerSaved) := cl_ext tA ht1 (by decide)
  have t8 : t1 8 = x 10 := by rw [A3 8 (by decide)]; exact R.2.2
  generalize he1 : ((e'.emitOpEffect 34 1 0).emitByte 255#8).emitByte 255#8 = e1
  have hl1 : e1.len = e'.len + 3 := by rw [← he1]; simp only [emitByte_len, emitOpEffect_len]
  have hsp1 : e1.sp = e.sp := by rw [← he1]; simp only [eb_sp, eoe_sp]; omega
  -- read the length and depth, enter the nesting level
  ihave ⟨%pc, %pd, %pt, %cap, %hok1, HU⟩ := emAt_open $$ HE
  unfold emAtU
  icases HU with ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  sl_step Hc with HN
  all_goals try (rw [t8]; try bv_omega)
  sl_step Hc
  all_goals try (rw [t8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  all_goals try (rw [t8]; try bv_omega)
  ihave HE : emAt s e1 $$ [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · iapply emAt_close hok1; unfold emAtU; iframe
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    icases HFr with ⟨-, -, -, -, A3, -⟩
    iapply pi_err64 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; rw [A3 2 (by decide)]; exact R.2.1)
      (by rw [← hw2]; sl_simp; rw [A3 0 (by decide)]; exact hv0)
      (by rw [← hw2]; sl_simp; rw [A3 3 (by decide)]; exact hv3) $$ HC HΦ HV Hlo HW A3
  have hn1 : n < 1000 := by
    apply Classical.byContradiction; intro hc
    have : n = 1000 := by omega
    subst this; apply hlt; try rw [A3 24 (by decide), h24]
    decide
  have hL1 : e1.len ≤ 65535 := by have := hok1.2.2.2.1; unfold Em.len; omega
  have ok1 := tern_ok1 hok (by rw [he1]; exact hL1)
  rw [he1] at ok1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: 9 :: 19 :: callerSaved) := by
    rw [← hy]; eclobu (A3.mono (by decide) : Clobbers v t1 (1 :: 9 :: 19 :: callerSaved))
  have y9 : y 9 = BitVec.signExtend 64 (BitVec.ofNat 32 (e'.len + 3)) := by
    rw [← hy]; sl_simp; rw [← hl1]; rfl
  have y19 : y 19 = BitVec.signExtend 64 (BitVec.ofNat 32 e.sp) := by
    rw [← hy]; sl_simp; rw [← hsp1]
  iapply pi_call hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (prec := 1) (e1 := e1)
    (opn1 := (e'.len + 1, e.sp) :: opn) (ls := ls)
    (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact t8)
    (by rw [← hy]; sl_simp; rw [A3 0 (by decide), hv0]; rfl) (by omega) hn1 ok1.2.1
    $$ HC HΦ Hb HPI Hlo HW HG HV [HT Hfs HE Hcs Hlc] [HN] [-]
  · iapply pSt_eq.2; iframe HT; rw [← he1]; simp only [psRest, eoe_nc, eoe_nl, eoe_ni, eb_nc, eb_nl, eb_ni]; iframe
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x414#64 by rw [← hy]; sl_simp]
  iintro %y' %g' %e3 %⟨hy', hg', ok3⟩ Hlo HW HG HV HP HN
  have B : Clobbers v y' (1 :: 9 :: 19 :: callerSaved) := cl_ext yA hy' (by decide)
  have b8 : y' 8 = x 10 := by rw [B 8 (by decide)]; exact R.2.2
  have b9 : y' 9 = BitVec.signExtend 64 (BitVec.ofNat 32 (e'.len + 3)) := by
    rw [hy' 9 (by decide)]; exact y9
  have b19 : y' 19 = BitVec.signExtend 64 (BitVec.ofNat 32 e.sp) := by
    rw [hy' 19 (by decide)]; exact y19
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  -- `expect(c, ":")`
  sl_step Hc with HN
  all_goals try (rw [b8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [b8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs z hz
  have zA : Clobbers v z (1 :: 9 :: 19 :: callerSaved) := by rw [← hz]; eclobu B
  iapply pi_exp hx0 hgp hsp hsl hal hals hbs hsrc (y := z) (g := g') 728 (cMsg ":") colon_img
    (by decide) (by decide) (by rw [zA 2 (by decide)]; exact R.2.1)
    (by rw [zA 0 (by decide)]; exact hv0) (by rw [zA 3 (by decide)]; exact hv3)
    (by rw [← hz]; sl_simp; exact b8) (by rw [← hz]; sl_simp) $$ HC HΦ Hb Hlo HW HV HT [-]
  rw [show z 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x430#64 by rw [← hz]; sl_simp]
  iintro %z1 %g2 %⟨hz1, hg2⟩ Hlo HW HV HT
  have C : Clobbers v z1 (1 :: 9 :: 19 :: callerSaved) := cl_ext zA hz1 (by decide)
  have c8 : z1 8 = x 10 := by rw [C 8 (by decide)]; exact R.2.2
  -- `emit_op_effect(c, JMP, 0, 0)` and two placeholder bytes
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs q hq
  have qA : Clobbers v q (1 :: 9 :: 19 :: callerSaved) := by rw [← hq]; eclobu C
  iapply pi_eoe hx0 hgp hsp hsl hal hals hbs hsrc (y := q) (g := g2) (e1 := e3) (op := 33) (pops := 0)
    (pushes := 0) (by rw [qA 2 (by decide)]; exact R.2.1) (by rw [qA 0 (by decide)]; exact hv0)
    (by rw [qA 3 (by decide)]; exact hv3) (by rw [← hq]; sl_simp; exact c8)
    (by rw [← hq]; sl_simp; try (rw [C 0 (by decide), hv0]; rfl))
    (by rw [← hq]; sl_simp; try (rw [C 0 (by decide), hv0]; rfl))
    (by rw [← hq]; sl_simp; try (rw [C 0 (by decide), hv0]; rfl)) (by omega) (by omega)
    (by omega) $$ HC HΦ HV Hlo HW Hfs HE [-]
  rw [show q 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x444#64 by rw [← hq]; sl_simp]
  iintro %q1 %⟨hq1, -⟩ Hlo HW HV Hfs HE
  have D : Clobbers v q1 (1 :: 9 :: 19 :: callerSaved) := cl_ext qA hq1 (by decide)
  have d8 : q1 8 = x 10 := by rw [D 8 (by decide)]; exact R.2.2
  sl_step Hc
  all_goals try (rw [d8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers v u (1 :: 9 :: 18 :: 19 :: callerSaved) := by
    rw [← hu]; eclobu (D.mono (by decide) : Clobbers v q1 (1 :: 9 :: 18 :: 19 :: callerSaved))
  have u18 : u 18 = 24576#64 := by rw [← hu]; sl_simp
  iapply pi_eb hx0 hgp hsp hsl hal hals hbs hsrc (y := u) (g := g2) (b := 255#8)
    (by rw [uA 2 (by decide)]; exact R.2.1) (by rw [uA 0 (by decide)]; exact hv0)
    (by rw [uA 3 (by decide)]; exact hv3) (by rw [← hu]; sl_simp)
    (by rw [← hu]; sl_simp; rw [D 0 (by decide), hv0]; rfl)
    $$ HC HΦ HV Hlo HW HE [-]
  rw [show u 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x454#64 by rw [← hu]; sl_simp]
  iintro %u1 %hu1 Hlo HW HV HE
  have E2 : Clobbers v u1 (1 :: 9 :: 18 :: 19 :: callerSaved) := cl_ext uA hu1 (by decide)
  have e8 : u1 8 = x 10 := by rw [E2 8 (by decide)]; exact R.2.2
  sl_step Hc
  all_goals try (rw [e8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs t ht
  have tA : Clobbers v t (1 :: 9 :: 18 :: 19 :: callerSaved) := by rw [← ht]; eclobu E2
  iapply pi_eb hx0 hgp hsp hsl hal hals hbs hsrc (y := t) (g := g2) (b := 255#8)
    (by rw [tA 2 (by decide)]; exact R.2.1) (by rw [tA 0 (by decide)]; exact hv0)
    (by rw [tA 3 (by decide)]; exact hv3) (by rw [← ht]; sl_simp)
    (by rw [← ht]; sl_simp; rw [E2 0 (by decide), hv0]; rfl)
    $$ HC HΦ HV Hlo HW HE [-]
  rw [show t 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x460#64 by rw [← ht]; sl_simp]
  iintro %t1 %ht1 Hlo HW HV HE
  have F : Clobbers v t1 (1 :: 9 :: 18 :: 19 :: callerSaved) := cl_ext tA ht1 (by decide)
  have f8 : t1 8 = x 10 := by rw [F 8 (by decide)]; exact R.2.2
  have f9 : t1 9 = BitVec.signExtend 64 (BitVec.ofNat 32 (e'.len + 3)) := by
    rw [ht1 9 (by decide), ← ht]; sl_simp; rw [hu1 9 (by decide), ← hu]; sl_simp
    rw [hq1 9 (by decide), ← hq]; sl_simp; rw [hz1 9 (by decide), ← hz]; sl_simp; exact b9
  have f18 : t1 18 = 24576#64 := by
    rw [ht1 18 (by decide), ← ht]; sl_simp; rw [hu1 18 (by decide)]; exact u18
  have f19 : t1 19 = BitVec.signExtend 64 (BitVec.ofNat 32 e.sp) := by
    rw [ht1 19 (by decide), ← ht]; sl_simp; rw [hu1 19 (by decide), ← hu]; sl_simp
    rw [hq1 19 (by decide), ← hq]; sl_simp; rw [hz1 19 (by decide), ← hz]; sl_simp; exact b19
  have f20 : t1 20 = 1#64 := by rw [F 20 (by decide)]; exact h20
  generalize he4 : ((e3.emitOpEffect 33 0 0).emitByte 255#8).emitByte 255#8 = e4
  have hl4 : e4.len = e3.len + 3 := by rw [← he4]; simp only [emitByte_len, emitOpEffect_len]
  have ha3 := opn_len ok3.2.1 (List.mem_cons_self ..)
  -- reset the depth, patch the conditional jump, open the else branch
  ihave ⟨%pc, %pd, %pt, %cap, %hok4, HU⟩ := emAt_open $$ HE
  unfold emAtU
  icases HU with ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  have hc4 : e4.code.length = e3.len + 3 := hl4
  have hl16 : e4.code.length < 2 ^ 16 := by have := hok4.2.2.2.1; omega
  ihave ⟨%w1, %hw1, Hb, KB⟩ := gbuf_setB (e'.len + 1) (by omega) hok4.2.1 $$ Bc
  sl_step Hc
  all_goals try (rw [f8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with H6
  all_goals try (rw [f18]; bv_omega)
  sl_step Hc
  sl_step Hc with Hb
  all_goals try (rw [f9, sub2 (by omega) (by omega)]; bv_omega)
  ihave Bc := KB $$ Hb
  ihave ⟨%w2, %hw2, Hb, KB⟩ := gbuf_setB (e'.len + 1 + 1) (by simp; omega) (by simp; exact hok4.2.1)
    $$ Bc
  sl_step Hc
  all_goals try (rw [f8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with Hb
  all_goals try (rw [f9, sub2 (by omega) (by omega)]; bv_omega)
  ihave Bc := KB $$ Hb
  sl_step Hc with HN
  all_goals try (rw [f8]; try bv_omega)
  sl_step Hc
  all_goals try (rw [f8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try (rw [f8]; try bv_omega)
  sl_step Hc
  sl_regs w hw
  rw [f19, f9, f20, sub2 (by omega) (by omega), cs_b0 hl16, cs_b1 hl16, cs_ext32] at *
  have hL4 : e4.len ≤ 65535 := by have := hok4.2.2.2.1; unfold Em.len; omega
  have ok5 := tern_ok2 (a := e'.len + 1) ok1 ok3 (by rw [he4]; exact hL4)
  rw [he4] at ok5
  ihave HE : emAt s ((e4.setSp e.sp).patch (e'.len + 1)) $$
    [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6]
  · unfold emAt bufAt
    dsimp only [Em.patch, Em.setSp, Em.len]
    obtain ⟨⟨b1, b2, b3, b4, b5, b6, -⟩, hinv⟩ := hok4
    have := ok1.2.1.2.2.2.1
    isplitr
    · ipureintro; refine ⟨?_, b2, b3, b4, b5, b6, by omega⟩
      have := ok1.2.1.2.2.2.2.1; rw [hsp1] at *; omega
    isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
    · iexists pc, pd, pt, cap
      isplitr; · ipureintro; simp only [List.length_set]; exact hinv
      simp only [List.length_set]
      iframe
    iframe
    isplitl [H3]
    · iapply ptsN_cong rfl (by rfl) $$ H3
    iapply ptsN_cong rfl (cs_ext32 _) $$ H6
  have W : Clobbers v w (1 :: 9 :: 18 :: 19 :: callerSaved) := by rw [← hw]; eclobu F
  have w8 : w 8 = x 10 := by rw [W 8 (by decide)]; exact R.2.2
  have w9 : w 9 = BitVec.ofNat 64 (e3.len + 1) := by
    rw [← hw]; sl_simp; rw [sub2 (L := e4.code.length) (by omega) (by omega)]; congr 1; omega
  have w18 : w 18 = 24576#64 := by rw [← hw]; sl_simp; exact f18
  sl_step Hc
  sl_cases hlt
  · sl_regs w2 hw2
    icases HFr with ⟨-, -, -, -, A3, -⟩
    iapply pi_err64 hx0 hgp hsp hsl hal hals hbs hsrc hn (u := w2)
      (by rw [← hw2]; sl_simp; rw [W 2 (by decide)]; exact R.2.1)
      (by rw [← hw2]; sl_simp; rw [W 0 (by decide)]; exact hv0)
      (by rw [← hw2]; sl_simp; rw [W 3 (by decide)]; exact hv3) $$ HC HΦ HV Hlo HW A3
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have yA : Clobbers v y (1 :: 9 :: 18 :: 19 :: callerSaved) := by rw [← hy]; eclobu W
  have y9 : y 9 = BitVec.ofNat 64 (e3.len + 1) := by rw [← hy]; sl_simp; exact w9
  have y18 : y 18 = 24576#64 := by rw [← hy]; sl_simp; exact w18
  iapply pi_call hx0 hgp hsp hsl hal hals hbs hsrc (y := y) (prec := 1)
    (e1 := (e4.setSp e.sp).patch (e'.len + 1)) (opn1 := (e3.len + 1, e.sp + 1) :: opn) (ls := ls)
    (by rw [yA 2 (by decide)]; exact R.2.1) (by rw [yA 0 (by decide)]; exact hv0)
    (by rw [yA 3 (by decide)]; exact hv3) (by rw [← hy]; sl_simp; exact w8)
    (by rw [← hy]; sl_simp; first | rfl | (rw [W 0 (by decide), hv0]; rfl)) (by omega) hn1 ok5.2.1
    $$ HC HΦ Hb HPI Hlo HW HG HV [HT Hfs HE Hcs Hlc] [HN] [-]
  · iapply pSt_eq.2; iframe HT; rw [← he4]
    simp only [psRest, eoe_nc, eoe_nl, eoe_ni, eb_nc, eb_nl, eb_ni, setSp_nc, setSp_nl, setSp_ni, patch_nc, patch_nl, patch_ni]; iframe
  · simp only [nestAt]; rw [← nest_inc hn1]; iexact HN
  rw [show y 1 &&& 18446744073709551614#64 = &parse_prec_inner+0x4c4#64 by rw [← hy]; sl_simp]
  iintro %y' %g3 %e6 %⟨hy', hg3, ok6⟩ Hlo HW HG HV HP HN
  have G' : Clobbers v y' (1 :: 9 :: 18 :: 19 :: callerSaved) := cl_ext yA hy' (by decide)
  have g8 : y' 8 = x 10 := by rw [G' 8 (by decide)]; exact R.2.2
  have g9 : y' 9 = BitVec.ofNat 64 (e3.len + 1) := by rw [hy' 9 (by decide)]; exact y9
  have g18 : y' 18 = 24576#64 := by rw [hy' 18 (by decide)]; exact y18
  have ok56 := ok5.trans ok6
  have ha := opn_len ok56.2.1 (List.mem_cons_self ..)
  have hs6 : e6.sp = e.sp + 1 := by rw [ok56.2.2.1]
  ihave ⟨HT, Hfs, HE, Hcs, Hlc⟩ := pSt_eq.1 $$ HP
  ihave ⟨%pc, %pd, %pt, %cap, %hok6, HU⟩ := emAt_open $$ HE
  unfold emAtU
  icases HU with ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  sl_step Hc with HN
  all_goals try (rw [g8]; try bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try (rw [g8]; try bv_omega)
  sl_step Hc
  sl_step Hc
  ihave HN : nestAt (x 10) n $$ [HN]
  · simp only [nestAt]; rw [← nest_dec hn1]; iexact HN
  sl_regs w hw
  have wA : Clobbers v w (1 :: 9 :: 18 :: 19 :: callerSaved) := by rw [← hw]; eclobu G'
  iapply pi_patch hx0 hgp hsp hsl hal hals hbs hsrc hn (w := w) (g := g3) (e5 := e6) (a := e3.len + 1)
    (pc := pc) (pd := pd) (pt := pt) (cap := cap)
    hok6 ha (by rw [← hw]; sl_simp; exact g8) (by rw [← hw]; sl_simp; exact g9)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; rw [g18]) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp; rw [G' 20 (by decide)]; exact h20) $$ Hc Hfs
    [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt H1 H2 H3 H4 H5 H6] [-]
  · unfold emAtU; iframe
  iintro %w' %hw' Hfs HE
  have wA' : Clobbers v w' (1 :: 9 :: 18 :: 19 :: callerSaved) := cl_ext wA hw' (by decide)
  iapply pi_24c8 hx0 hgp hsp hsl hal hals hbs hsrc hn (v := w') (g := g3)
    (pil_ok (pil_cl hL wA' (by decide)) (hg'.trans (hg2.trans hg3)) (patch_ok ok56 hs6))
    $$ Hc IH [Hlo HFr HW HG HV HN K] [HT Hfs HE Hcs Hlc]
  · simp only [piBd]; iframe
  · iapply pSt_eq.2; iframe HT; simp only [psRest, patch_nc, patch_nl, patch_ni]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `40002344`: binary operator `i` binds tightly enough: consume it and dispatch on its kind. -/
theorem pi_2344 {v g : Nat → BitVec 64} {e' : Em} {i : Nat} (hi : i < 22)
    (hL : PIL x f v g e e' opn) (h9 : v 9 = BitVec.ofNat 64 (bprec i))
    (h19 : v 19 = &puncts#64 + BitVec.ofNat 64 (16 * i)) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ □ PPI -∗
      piLH x f Φ fa src bs s e opn ls n -∗ piBd x f Φ fa src bs s e opn ls n -∗
      pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x230#64, v, g⟩) {{ Φ }} := by
  obtain ⟨R, hF, h21, h23, h20, h25, h24, hok⟩ := id hL
  obtain ⟨-, -, -, -, -, hp2, hp12, hb2, hb3, hb4, -⟩ := bin_facts i hi
  iintro #HC #HΦ #Hb #HPI IH ⟨Hlo, ⟨HTW, HFr⟩, HW, HG, HV, HN, K⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, HX⟩ := pSt_eq.1 $$ HP
  ihave ⟨%o, %ln, %t1, %t2, HL, H1, H2⟩ := cTk_eq.1 $$ HT
  ihave ⟨-, K0, K1, K2, K3, K4, K5, -⟩ := tokAt_eq.1 $$ H1
  iapply pi_adv2344 hx0 hgp hsp hsl hal hbs (o := o) (ln := ln) (t2 := t2) R
    $$ HC HΦ Hb Hlo HTW HW HV HL [K0 K1 K2 K3 K4 K5] H2
  · iexists _, _, _, _, _, _; iframe
  iintro %w %g1 %⟨hw, hg1, -⟩ Hlo HTW HW HV HT
  have wA : Clobbers v w (1 :: callerSaved) := hw
  have L1 : PIL x f w g1 e e' opn := pil_ok (pil_cl hL wA (by decide)) hg1 hok
  have w9 : w 9 = BitVec.ofNat 64 (bprec i) := by rw [wA 9 (by decide)]; exact h9
  have w19 : w 19 = &puncts#64 + BitVec.ofNat 64 (16 * i) := by rw [wA 19 (by decide)]; exact h19
  have w25 : w 25 = 2#64 := by rw [wA 25 (by decide)]; exact h25
  have w20 : w 20 = 1#64 := by rw [wA 20 (by decide)]; exact h20
  sl_step Hc
  sl_cases hq
  · sl_regs u hu
    have h2 : bprec i = 2 := by
      rw [w9, w25] at hq
      have := congrArg BitVec.toNat hq; simp at this; omega
    iapply pi_tern hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u) (g := g1) (e' := e')
      (pil_cl L1 (by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers w w [])) (by decide))
      $$ HC HΦ Hb HPI IH [Hlo HTW HFr HW HG HV HN K] [HT HX]
    · simp only [piBd]; iframe; isplitl [HTW]; · iexact HTW
      iexact HFr
    · iapply pSt_eq.2; iframe
  have h2 : bprec i ≠ 2 := by
    intro h; apply hq; rw [w9, w25, h]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_regs u hu
    have h34 : bprec i = 3 ∨ bprec i = 4 := by
      rw [w20, w9] at hb
      exact (disp_ab hp2 hp12 h2).1 hb
    have uA : Clobbers w u [15, 18] := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers w w [15, 18])
    iapply pi_andor hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u) (g := g1) (e' := e') (p := bprec i)
      h34 (pil_cl L1 uA (by decide)) (by rw [uA 9 (by decide)]; exact w9)
      (by rw [← hu]; sl_simp; rw [w9]; exact add1 (by omega))
      $$ HC HΦ Hb HPI IH [Hlo HTW HFr HW HG HV HN K] [HT HX]
    · simp only [piBd]; iframe; isplitl [HTW]; · iexact HTW
      iexact HFr
    · iapply pSt_eq.2; iframe
  sl_regs u hu
  have h5 : 5 ≤ bprec i := by rw [w20, w9] at hb; exact (disp_ab hp2 hp12 h2).2 (Classical.not_not.1 hb)
  have uA : Clobbers w u [15, 18] := by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers w w [15, 18])
  iapply pi_gen hx0 hgp hsp hsl hal hals hbs hsrc hn (v := u) (g := g1) (e' := e') hi h5
    (pil_cl L1 uA (by decide)) (by rw [← hu]; sl_simp; rw [w9]; exact add1 (by omega))
    (by rw [uA 19 (by decide)]; exact w19)
    $$ HC HΦ Hb HPI IH [Hlo HTW HFr HW HG HV HN K] [HT HX]
  · simp only [piBd]; iframe; isplitl [HTW]; · iexact HTW
    iexact HFr
  · iapply pSt_eq.2; iframe

end pi

end JuicySteak.Sep
