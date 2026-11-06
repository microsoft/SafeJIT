/-
The compiler's instruction emitters: `emit_op`, `emit_u16`, constants and jumps.
-/
import JuicySteak.Sep.CompState

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- `op_pops(op)` as compiled. -/
def cPops (op : Nat) : Nat :=
  if 40 < op then 1
  else if op = 0 ∨ op = 4 ∨ op = 6 ∨ op = 33 then 0
  else if op = 3 ∨ op = 39 then 2
  else if op = 40 then 3
  else if 8 ≤ op ∧ op ≤ 26 then 2 else 1

/-- `op_pushes(op)` as compiled. -/
def cPushes (op : Nat) : Nat :=
  if op = 1 ∨ op = 5 ∨ op = 7 ∨ op = 33 ∨ op = 34 ∨ op = 35 ∨ op = 37 then 0
  else if op = 2 then 2 else if op = 3 then 4 else 1

theorem cPushes_le (op : Nat) : cPushes op ≤ 4 := by unfold cPushes; split <;> (try split) <;> (try split) <;> omega

set_option maxHeartbeats 4000000 in
/-- A jump to `emit_op_effect` after setting up caller-saved argument registers. -/
theorem eo_jump {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op pops pushes : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (hcl : Clobbers x v callerSaved)
    (h10 : v 10 = x 10) (h11 : v 11 = BitVec.ofNat 64 op) (h12 : v 12 = BitVec.ofNat 64 pops)
    (h13 : v 13 = BitVec.ofNat 64 pushes) (hop : op < 256) (hpo : pops ≤ e.sp) (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (⌜e.sp - pops + pushes ≤ 30000⌝ -∗ eoK x f fa s (e.emitOpEffect op pops pushes) Φ) -∗
      WP (AExpr.run ⟨0x40000bec#64, v, f⟩) {{ Φ }} := by
  have e0 : v 0 = x 0 := hcl 0 (by decide)
  have e1 : v 1 = x 1 := hcl 1 (by decide)
  have e2 : v 2 = x 2 := hcl 2 (by decide)
  have e3 : v 3 = x 3 := hcl 3 (by decide)
  iintro #HC #HΦ HV Hs HW Hfs HE K
  iapply emit_op_effect_spec (x := v) (by rw [e0, hx0]) (by rw [e3, hgp]) (by rw [e2]; exact hsp)
    (by rw [e2]; exact hsl) (by rw [h10]; exact hc) hal h11 h12 h13 hop hpo hpu $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [e2]; iexact Hs
  · rw [h10]; iexact Hfs
  iintro %hp %x' %hc' Hs HW HV Hfs HE
  rw [e1]
  iapply K $$ %hp %x' %(hcl.trans hc') [Hs] HW HV [Hfs] HE
  · rw [← e2]; iexact Hs
  · rw [← h10]; iexact Hfs

omit G HG in
theorem cs_sh6 (op : Nat) :
    BitVec.extractLsb' 0 6 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op))) =
      BitVec.ofNat 6 op := by
  have : ∀ b : BitVec 64, BitVec.extractLsb' 0 6 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 b)) =
      BitVec.extractLsb' 0 6 b := by intro b; bv_decide
  rw [this]; apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]

omit G HG in
theorem cs_sx (op : Nat) (h : op < 256) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op)) = BitVec.ofNat 64 op := by
  have : ∀ b : BitVec 64, b < 256#64 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32 b) = b := by
    intro b; bv_decide
  exact this _ (by apply BitVec.lt_def.2; simp; omega)

omit G HG in
theorem cs_sh6' (op : Nat) : BitVec.extractLsb' 0 6 (BitVec.ofNat 64 op) = BitVec.ofNat 6 op := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]

omit G HG in
theorem cs_m1 (op : Nat) (h : op ≤ 40) : (1#64 <<< BitVec.ofNat 6 op &&& 1#64 <<< 33#6 + 81#64 = 0) ↔
    ¬(op = 0 ∨ op = 4 ∨ op = 6 ∨ op = 33) := by
  have : ∀ op, op < 41 → ((1#64 <<< BitVec.ofNat 6 op &&& 1#64 <<< 33#6 + 81#64 = 0) ↔
      ¬(op = 0 ∨ op = 4 ∨ op = 6 ∨ op = 33)) := by decide +kernel
  exact this op (by omega)

omit G HG in
theorem cs_m2 (op : Nat) (h : op ≤ 40) : (1#64 <<< BitVec.ofNat 6 op &&& 1#64 <<< 39#6 + 8#64 = 0) ↔
    ¬(op = 3 ∨ op = 39) := by
  have : ∀ op, op < 41 → ((1#64 <<< BitVec.ofNat 6 op &&& 1#64 <<< 39#6 + 8#64 = 0) ↔
      ¬(op = 3 ∨ op = 39)) := by decide +kernel
  exact this op (by omega)

omit G HG in
theorem cs_m3 (op : Nat) (h : op ≤ 40) : (1#64 <<< BitVec.ofNat 6 op &&& 23#64 <<< 33#6 + 162#64 = 0) ↔
    ¬(op = 1 ∨ op = 5 ∨ op = 7 ∨ op = 33 ∨ op = 34 ∨ op = 35 ∨ op = 37) := by
  have : ∀ op, op < 41 → ((1#64 <<< BitVec.ofNat 6 op &&& 23#64 <<< 33#6 + 162#64 = 0) ↔
      ¬(op = 1 ∨ op = 5 ∨ op = 7 ∨ op = 33 ∨ op = 34 ∨ op = 35 ∨ op = 37)) := by decide +kernel
  exact this op (by omega)

omit G HG in
theorem cs_upd {x y : Nat → BitVec 64} {j : Nat} {w : BitVec 64}
    (h : Clobbers x y callerSaved) (hj : j ∈ callerSaved) : Clobbers x (updX y j w) callerSaved := by
  intro i hi
  have : i ≠ j := fun e => hi (e ▸ hj)
  simp only [updX, this, _root_.false_and, if_false]; exact h i hi

omit G HG in
theorem cs_bin (op : Nat) (h : op ≤ 40) :
    (18#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op + 18446744073709551608#64))) =
      ¬(8 ≤ op ∧ op ≤ 26) := by
  have : ∀ op, op < 41 → ((18#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.ofNat 64 op + 18446744073709551608#64))) ↔ ¬(8 ≤ op ∧ op ≤ 26)) := by decide +kernel
  exact propext (this op (by omega))

macro "cs_clob" h:term : tactic =>
  `(tactic| repeat' (first | exact $h | refine cs_upd ?_ (by decide)))

macro "cp_tac" : tactic => `(tactic| ((simp only [cPops, cPushes]; repeat' split) <;> omega))

set_option hygiene false in
/-- Jump to `emit_op_effect` from the current register file `v`. -/
macro "eo_go" po:term:max pu:term:max : tactic => `(tactic| (
  iapply eo_jump (v := v) (op := op) (pops := cPops op) (pushes := cPushes op) hx0 hgp hsp hsl hc hal
    (by rw [← hv]; cs_clob hcl) (by rw [← hv]; sl_simp <;> first | exact h10 | rfl)
    (by rw [← hv]; sl_simp <;> first | exact h11 | rfl)
    (by rw [← hv]; sl_simp <;> first | exact h12 | (rw [show cPops op = $po by cp_tac]; try rfl))
    (by rw [← hv]; sl_simp <;> (rw [show cPushes op = $pu by cp_tac]; try rfl)) (by omega) hpo (cPushes_le op)
    $$ HC HΦ HV Hs HW Hfs HE K))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_op` from `40000d00`: compute `op_pushes(op)`, then jump to `emit_op_effect`. -/
theorem eo_d00 {x v0 f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (hcl : Clobbers x v0 callerSaved)
    (h10 : v0 10 = x 10) (h11 : v0 11 = BitVec.ofNat 64 op) (h12 : v0 12 = BitVec.ofNat 64 (cPops op))
    (h16 : v0 16 = BitVec.ofNat 64 op) (hop : op ≤ 40) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (⌜e.sp - cPops op + cPushes op ≤ 30000⌝ -∗ eoK x f fa s (e.emitOpEffect op (cPops op) (cPushes op)) Φ) -∗
      WP (AExpr.run ⟨0x40000d00#64, v0, f⟩) {{ Φ }} := by
  have hv0 : v0 0 = 0 := by rw [hcl 0 (by decide), hx0]
  iintro #HC #HΦ HV Hs HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  rw [h16]
  sl_cases hb1
  · have h37 : 37 < op := by bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    eo_go 0 1
  have h37 : op ≤ 37 := by bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [h16, cs_sh6']
  sl_cases hb2
  · have hm : op = 1 ∨ op = 5 ∨ op = 7 ∨ op = 33 ∨ op = 34 ∨ op = 35 ∨ op = 37 :=
      Classical.not_not.1 (by rwa [cs_m3 op hop] at hb2)
    sl_step Hc
    sl_regs v hv
    eo_go 0 0
  have hm : ¬(op = 1 ∨ op = 5 ∨ op = 7 ∨ op = 33 ∨ op = 34 ∨ op = 35 ∨ op = 37) :=
    (cs_m3 op hop).1 (Classical.not_not.1 hb2)
  sl_step Hc
  sl_step Hc
  rw [h16]
  sl_cases hb3
  · have h2 : op = 2 := by bv_omega
    sl_step Hc
    sl_regs v hv
    eo_go 0 2
  have h2 : op ≠ 2 := by bv_omega
  sl_step Hc
  sl_step Hc
  rw [h16]
  sl_cases hb4
  · have h3 : op ≠ 3 := by bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    eo_go 0 1
  have h3 : op = 3 := by bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  eo_go 0 4

set_option hygiene false in
/-- Continue at `40000d00` from the current register file `v`. -/
macro "eo_d" po:term : tactic => `(tactic| (
  iapply eo_d00 (v0 := v) (op := op) hx0 hgp hsp hsl hc hal
    (by rw [← hv]; cs_clob (fun _ _ => rfl)) (by rw [← hv]; try sl_simp)
    (by rw [← hv]; sl_simp <;> exact h11)
    (by rw [← hv]; sl_simp <;> (rw [show cPops op = $po by cp_tac]; try rfl))
    (by rw [← hv]; sl_simp <;> exact cs_sx op hop) h40 hpo
    $$ HC HΦ HV Hs HW Hfs HE K))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_op(c, op)` (`40000cb0`). -/
theorem emit_op_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 op) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (⌜e.sp - cPops op + cPushes op ≤ 30000⌝ -∗ eoK x f fa s (e.emitOpEffect op (cPops op) (cPushes op)) Φ) -∗
      WP (AExpr.run ⟨0x40000cb0#64, x, f⟩) {{ Φ }} := by
  have hcl : Clobbers x x callerSaved := fun _ _ => rfl
  have h10 : x 10 = x 10 := rfl
  iintro #HC #HΦ HV Hs HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [h11]
  sl_cases hb1
  · have h40 : 40 < op := by bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    eo_go 1 1
  have h40 : op ≤ 40 := by bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [cs_sh6]
  sl_cases hm1
  · have hm : op = 0 ∨ op = 4 ∨ op = 6 ∨ op = 33 := Classical.not_not.1 (by rwa [cs_m1 op h40] at hm1)
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    eo_d 0
  have hm : ¬(op = 0 ∨ op = 4 ∨ op = 6 ∨ op = 33) := (cs_m1 op h40).1 (Classical.not_not.1 hm1)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hm2
  · have hm2' : op = 3 ∨ op = 39 := Classical.not_not.1 (by rwa [cs_m2 op h40] at hm2)
    sl_step Hc
    sl_regs v hv
    eo_d 2
  have hm2' : ¬(op = 3 ∨ op = 39) := (cs_m2 op h40).1 (Classical.not_not.1 hm2)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [cs_sx op hop]
  sl_cases hb2
  · have h40' : op ≠ 40 := by bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hb3
    · have hb3' : 8 ≤ op ∧ op ≤ 26 := by rw [cs_bin op h40] at hb3; simpa using hb3
      sl_step Hc
      sl_regs v hv
      eo_go 2 1
    have hb3' : ¬(8 ≤ op ∧ op ≤ 26) := by rw [cs_bin op h40] at hb3; simpa using hb3
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    eo_d 1
  have h40' : op = 40 := by bv_omega
  sl_step Hc
  sl_regs v hv
  eo_go 3 1

/-! ## Bytes, jumps -/

theorem emAt_len {s : Addr} {e : Em} :
    emAt s e ⊢ ⌜e.len < 0x10000⌝ ∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) ∗
      (ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) -∗ emAt s e) := by
  unfold emAt bufAt Em.len
  iintro ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  isplitr
  · ipureintro; omega
  isplitl [Hlen]; · iexact Hlen
  iintro Hlen
  isplitr; · ipureintro; exact hb
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap; isplitr; · ipureintro; exact hinv
    iframe
  iframe

set_option maxHeartbeats 4000000 in
/-- `emit_byte(fs, b)` on the whole emitter state. -/
theorem emit_byte_em {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
    {e : Em} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1472 ≤ (x 2).toNat)
    (hal : (x 10).toNat % 8 = 0) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1472) 184 -∗ rtWorld -∗ emAt (x 10) e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1472) 184 -∗ rtWorld -∗ cpVarsF fa -∗
        emAt (x 10) (e.emitByte ((x 11).setWidth 8)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40000b08#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs HW HE K
  unfold emAt
  icases HE with ⟨%hb, HB, H1, H2, H3, H4, H5, H6⟩
  iapply emit_byte_spec hx0 hgp hsp hsl hal $$ HC HΦ HV Hs HW HB
  iintro %x' %hc Hs HW HV HB
  iapply K $$ %x' %hc Hs HW HV
  dsimp only [Em.emitByte]
  isplitr; · ipureintro; exact hb
  iframe
  iapply ptsN_cong rfl (by simp [Em.emitByte]) $$ H3

omit G HG in
theorem cs_addw2 {L : Nat} (h1 : 2 ≤ L) (h2 : L < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 L) + 18446744073709551614#64)) = BitVec.ofNat 64 (L - 2) := by
  have e1 : ∀ v : BitVec 32, 2#32 ≤ v → v < 0x80000000#32 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 v + 18446744073709551614#64)) = BitVec.setWidth 64 (v - 2#32) := by
    intro v; bv_decide
  rw [e1 _ (by apply BitVec.le_def.2; simp; omega) (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `emit_jump(c, op)` (`40000d74`): a jump with a placeholder operand; returns the operand's
position. -/
theorem emit_jump_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {op : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1536 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (h11 : x 11 = BitVec.ofNat 64 op) (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1536) 192 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜x' 10 = BitVec.ofNat 64 (e.len + 1)⌝ -∗
        ⌜e.sp - cPops op + cPushes op ≤ 30000⌝ -∗
        slots (x 2 - 1536) 192 -∗ rtWorld -∗ cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗
        emAt s (e.emitIns op (cPops op) (cPushes op) (Em.u16b 65535)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40000d74#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨Hs, H2⟩ := (slots_split (a := x 2 - 1536) (b := x 2 - 16) 190 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H2⟩ := slots_succ.1 $$ H2
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ H2
  sl_step Hc
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc with S0
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  iapply emit_op_spec (x := v) (op := op) (by subst hv; sl_simp; try exact hx0) (by subst hv; sl_simp; exact hgp)
    (by subst hv; sl_simp; bv_omega) (by subst hv; sl_simp; bv_omega) (by subst hv; sl_simp; exact hc) hal
    (by subst hv; sl_simp; exact h11) hop hpo $$ HC HΦ HV [Hs] HW [Hfs] HE
  · subst hv; sl_simp; rw [show x 2 + 18446744073709551600#64 - 1520 = x 2 - 1536 by bv_omega]; iexact Hs
  · subst hv; sl_simp; iexact Hfs
  iintro %hp %y %hcy Hs HW HV Hfs HE
  have hra : v 1 &&& 18446744073709551614#64 = 0x40000d88#64 := by subst hv; sl_simp
  rw [hra]
  have ey : ∀ k, k ∉ callerSaved → k ≠ 1 → y k = v k := fun k hk _ => hcy k hk
  have f8 : y 8 = x 10 := by rw [ey 8 (by decide) (by decide)]; subst hv; sl_simp
  have f2 : y 2 = x 2 - 16 := by rw [ey 2 (by decide) (by decide)]; subst hv; sl_simp; bv_omega
  rw [show v 2 - 1520 = x 2 - 1536 by subst hv; sl_simp; bv_omega, show v 10 = x 10 by subst hv; sl_simp]
  have hfa : (x 10 + 128#64) = y 8 + 128#64 := by rw [f8]
  have hy0 : y 0 = 0 := by rw [ey 0 (by decide) (by decide)]; subst hv; sl_simp; try exact hx0
  sl_step Hc with Hfs
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have hu10 : u 10 = s := by rw [← hu]; sl_simp
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1536) (b := x 2 - 1488) 6 184 (by bv_omega)).1 $$ Hs
  iapply emit_byte_em (x := u) (by rw [← hu]; sl_simp)
    (by rw [← hu]; sl_simp; rw [ey 3 (by decide) (by decide)]; subst hv; sl_simp; exact hgp)
    (by rw [← hu]; sl_simp; rw [f2]; bv_omega) (by rw [← hu]; sl_simp; rw [f2]; bv_omega)
    (by rw [hu10]; exact hal) $$ HC HΦ HV [Hs] HW [HE]
  · rw [← hu]; sl_simp; rw [f2, show x 2 - 16 - 1472 = x 2 - 1488 by bv_omega]; iexact Hs
  · rw [hu10]; iexact HE
  iintro %z %hcz Hs HW HV HE
  have hra2 : u 1 &&& 18446744073709551614#64 = 0x40000d94#64 := by rw [← hu]; sl_simp
  have hz8 : z 8 = x 10 := by rw [hcz 8 (by decide), ← hu]; sl_simp; exact f8
  have hz2 : z 2 = x 2 - 16 := by rw [hcz 2 (by decide), ← hu]; sl_simp; exact f2
  have hz0 : z 0 = 0 := by rw [hcz 0 (by decide), ← hu]; sl_simp; try exact hy0
  rw [hra2, show u 2 - 1472 = x 2 - 1488 by rw [← hu]; sl_simp; rw [f2]; bv_omega, hu10,
    show (u 11).setWidth 8 = 255#8 by rw [← hu]; sl_simp]
  sl_step Hc with Hfs
  all_goals try (rw [hz8])
  sl_step Hc
  sl_step Hc
  sl_regs u2 hu2
  have hu210 : u2 10 = s := by rw [← hu2]; sl_simp
  iapply emit_byte_em (x := u2) (by rw [← hu2]; sl_simp)
    (by rw [← hu2]; sl_simp; rw [hcz 3 (by decide), ← hu]; sl_simp; rw [ey 3 (by decide) (by decide)]; subst hv; sl_simp; exact hgp)
    (by rw [← hu2]; sl_simp; rw [hz2]; bv_omega) (by rw [← hu2]; sl_simp; rw [hz2]; bv_omega)
    (by rw [hu210]; exact hal) $$ HC HΦ HV [Hs] HW [HE]
  · rw [← hu2]; sl_simp; rw [hz2, show x 2 - 16 - 1472 = x 2 - 1488 by bv_omega]; iexact Hs
  · rw [hu210]; iexact HE
  iintro %z2 %hcz2 Hs HW HV HE
  have hra3 : u2 1 &&& 18446744073709551614#64 = 0x40000da0#64 := by rw [← hu2]; sl_simp
  have hz28 : z2 8 = x 10 := by rw [hcz2 8 (by decide), ← hu2]; sl_simp; exact hz8
  have hz22 : z2 2 = x 2 - 16 := by rw [hcz2 2 (by decide), ← hu2]; sl_simp; exact hz2
  rw [hra3, show u2 2 - 1472 = x 2 - 1488 by rw [← hu2]; sl_simp; rw [hz2]; bv_omega, hu210,
    show (u2 11).setWidth 8 = 255#8 by rw [← hu2]; sl_simp]
  ihave ⟨%hlen, Hlen, KE⟩ := emAt_len $$ HE
  sl_step Hc with Hfs
  all_goals try (rw [hz28])
  sl_step Hc with S1
  all_goals try (rw [hz22]; bv_omega)
  sl_step Hc with S0
  all_goals try (rw [hz22]; bv_omega)
  sl_step Hc with Hlen
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hL : (((e.emitOpEffect op (cPops op) (cPushes op)).emitByte 255#8).emitByte 255#8).len = e.len + 3 := by
    simp [Em.len, Em.emitByte, Em.emitOpEffect]
  have hcw : Clobbers x w callerSaved := by
    intro k hk
    rw [← hw]
    by_cases a1 : k = 1
    · subst a1; sl_simp
    by_cases a2 : k = 2
    · subst a2; sl_simp; rw [hz22]; bv_omega
    by_cases a8 : k = 8
    · subst a8; sl_simp
    have : k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 28 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    simp only [updX, a1, a2, a8, this, _root_.false_and, if_false]
    rw [hcz2 k hk, ← hu2]; simp only [updX, a1, a2, a8, this, _root_.false_and, if_false]
    rw [hcz k hk, ← hu]; simp only [updX, a1, a2, a8, this, _root_.false_and, if_false]
    rw [ey k hk a1]; subst hv; simp only [updX, a1, a2, a8, this, _root_.false_and, if_false]
  have hw10 : w 10 = BitVec.ofNat 64 (e.len + 1) := by
    rw [← hw]; sl_simp; rw [hL] at hlen; rw [cs_addw2 (by omega) (by omega)]; congr 1; rw [hL]; omega
  iapply K $$ %w %hcw %hw10 %hp [Hs H6 S0 S1] HW HV [Hfs] [Hlen KE]
  · iapply (slots_split (a := x 2 - 1536) (b := x 2 - 16) 190 2 (by bv_omega)).2
    isplitl [Hs H6]
    · iapply (slots_split (a := x 2 - 1536) (b := x 2 - 1488) 6 184 (by bv_omega)).2
      iframe
    iapply slots_succ.2; isplitl [S0]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S0
    iapply slots_succ.2; isplitl [S1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S1
    iempintro
  · iexact Hfs
  · rw [show e.emitIns op (cPops op) (cPushes op) (Em.u16b 65535) =
      ((e.emitOpEffect op (cPops op) (cPushes op)).emitByte 255#8).emitByte 255#8 by rfl]
    iapply KE $$ Hlen

end JuicySteak.Sep
