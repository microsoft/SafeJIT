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

end JuicySteak.Sep
