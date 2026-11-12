/-
`load_lv` (`40001650`) and `store_lv` (`40001470`): loads and stores of an lvalue.
-/
import JuicySteak.Sep.CompProp

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- The code `load_lv(c, lv)` emits for an lvalue of kind `kd` and index `i`. -/
def lvLoad (e : Em) (kd : BitVec 32) (i : Nat) : Em :=
  if kd = 1#32 then e.emitIns Op.GET_LOCAL 0 1 (Em.u16b i)
  else if kd = 2#32 then e.emitIns Op.GET_GLOBAL 0 1 (Em.u16b i)
  else if kd = 3#32 then e.emitIns Op.GET_ELEM 2 1 []
  else if kd = 4#32 then
    if i = 0 then e.emitOpEffect 41 1 1 else { e with nics := e.nics + 1 }.emitIns 43 1 1 (Em.u16b e.nics)
  else e

/-- The code `store_lv(c, lv)` emits for an lvalue of kind `kd` (`1` to `4`) and index `i`. -/
def lvStore (e : Em) (kd : BitVec 32) (i : Nat) : Em :=
  if kd = 1#32 then (e.emitIns Op.DUP 1 2 []).emitIns Op.SET_LOCAL 1 0 (Em.u16b i)
  else if kd = 2#32 then (e.emitIns Op.DUP 1 2 []).emitIns Op.SET_GLOBAL 1 0 (Em.u16b i)
  else if kd = 4#32 then { e with nics := e.nics + 1 }.emitIns 44 2 1 (Em.u16b e.nics)
  else e.emitIns Op.SET_ELEM 3 1 []

omit G HG in
theorem emitIns_nc (e : Em) (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).nconsts = e.nconsts := by
  simp [Em.emitIns_eq]

omit G HG in
theorem emitIns_ni (e : Em) (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).nics = e.nics := by
  simp [Em.emitIns_eq]

omit G HG in
theorem lvLoad_nl (e : Em) (kd : BitVec 32) (i : Nat) : (lvLoad e kd i).nlocals = e.nlocals := by
  unfold lvLoad; repeat' split
  all_goals simp [Em.emitIns_eq, Em.emitOpEffect]

omit G HG in
theorem lvLoad_nc (e : Em) (kd : BitVec 32) (i : Nat) : (lvLoad e kd i).nconsts = e.nconsts := by
  unfold lvLoad; repeat' split
  all_goals simp [emitIns_nc, Em.emitOpEffect]

omit G HG in
theorem lvLoad_ni {e : Em} {kd : BitVec 32} {i : Nat} (k4 : kd ≠ 4#32) : (lvLoad e kd i).nics = e.nics := by
  unfold lvLoad; repeat' split
  all_goals simp_all [emitIns_ni, Em.emitOpEffect]

omit G HG in
theorem lvStore_nc (e : Em) (kd : BitVec 32) (i : Nat) : (lvStore e kd i).nconsts = e.nconsts := by
  unfold lvStore; repeat' split
  all_goals simp [emitIns_nc]

omit G HG in
theorem lvStore_ni {e : Em} {kd : BitVec 32} {i : Nat} (k4 : kd ≠ 4#32) : (lvStore e kd i).nics = e.nics := by
  unfold lvStore; repeat' split
  all_goals simp_all [emitIns_ni]

/-- The constants and inline caches of the `FnState` at `s` for the emitter `e`. -/
def lvCs (s : Addr) (e : Em) : IP := iprop(∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt s cs e.nics)

theorem lvCs_mono {s : Addr} {e e' : Em} (h1 : e'.nconsts = e.nconsts) (h2 : e'.nics = e.nics) :
    lvCs s e ⊢ lvCs s e' := by
  unfold lvCs; rw [h1, h2]

/-- An lvalue of kind `4` (`LV_PROP`) names an interned property. -/
def lvPN (kd : BitVec 32) (i : Nat) : IP := iprop(⌜kd ≠ 4#32⌝ ∨ propName i)

instance (kd : BitVec 32) (i : Nat) : Persistent (lvPN kd i) := by unfold lvPN; infer_instance

/-- The registers `load_lv`/`store_lv` keep (all callee-saved ones but `ra`, `sp`, `s0`, `s1`). -/
def LvP (x v : Nat → BitVec 64) : Prop :=
  ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → v k = x k

omit G HG in
theorem lvP_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : LvP x v)
    (hj : j ∈ [1, 2, 8, 9] ∨ j ∈ callerSaved) : LvP x (updX v j w) := by
  intro k hk a1 a2 a8 a9
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · simp at hj; omega
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk a1 a2 a8 a9

omit G HG in
theorem lvP_clob {x v v' : Nat → BitVec 64} (h : LvP x v) (hc : Clobbers v v' callerSaved) : LvP x v' :=
  fun k hk a1 a2 a8 a9 => (hc k hk).trans (h k hk a1 a2 a8 a9)

omit G HG in
theorem lvP_fin {x v : Nat → BitVec 64} (h : LvP x v) (h1 : v 1 = x 1) (h2 : v 2 = x 2) (h8 : v 8 = x 8)
    (h9 : v 9 = x 9) : Clobbers x v callerSaved := by
  intro k hk
  by_cases a1 : k = 1; · subst a1; exact h1
  by_cases a2 : k = 2; · subst a2; exact h2
  by_cases a8 : k = 8; · subst a8; exact h8
  by_cases a9 : k = 9; · subst a9; exact h9
  exact h k hk a1 a2 a8 a9

macro "lv_tac" : tactic => `(tactic| ((repeat (refine lvP_upd ?_ (by decide))); first | assumption | exact fun _ _ _ _ _ _ => rfl))

omit G HG in
theorem lv_kd {kd : BitVec 32} {n : Nat} (h : n < 4) :
    (BitVec.signExtend 64 kd = BitVec.ofNat 64 n) = (kd = BitVec.ofNat 32 n) := by
  have : ∀ kd : BitVec 32, ∀ n < 4, (BitVec.signExtend 64 kd = BitVec.ofNat 64 n ↔ kd = BitVec.ofNat 32 n) := by
    intro kd n hn
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl <;> bv_decide
  exact propext (this kd n h)

omit G HG in
theorem lv_b0 {v : BitVec 64} {i : Nat} (h : v.extractLsb' 32 32 = BitVec.ofNat 32 i) (_hi : i < 2 ^ 16) :
    (v.sshiftRight 32 &&& 255#64).setWidth 8 = BitVec.ofNat 8 i := by
  have e : ∀ v : BitVec 64, (v.sshiftRight 32 &&& 255#64).setWidth 8 = (v.extractLsb' 32 32).setWidth 8 := by
    intro v; bv_decide
  rw [e, h]; apply BitVec.eq_of_toNat_eq; simp; try omega

omit G HG in
theorem lv_b1 {v : BitVec 64} {i : Nat} (h : v.extractLsb' 32 32 = BitVec.ofNat 32 i) (hi : i < 2 ^ 16) :
    (BitVec.signExtend 64 ((BitVec.extractLsb' 0 32 (v.sshiftRight 32)).sshiftRight 8) &&& 255#64).setWidth 8 =
      BitVec.ofNat 8 (i / 256) := by
  have e : ∀ v : BitVec 64, v.extractLsb' 32 32 < 0x10000#32 →
      (BitVec.signExtend 64 ((BitVec.extractLsb' 0 32 (v.sshiftRight 32)).sshiftRight 8) &&& 255#64).setWidth 8 =
      (v.extractLsb' 32 32).extractLsb' 8 8 := by
    intro v; bv_decide
  rw [e _ (by rw [h]; apply BitVec.lt_def.2; simp; omega), h]
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega

/-- The frame of `load_lv`/`store_lv` (`s1`, `s0`, `ra` saved at `24`, `32`, `40`). -/
abbrev lvFr (x : Nat → BitVec 64) (w0 w1 w2 : BitVec (8 * 8)) : IP :=
  iprop(ptsN (x 2 - 48) (.own 1) rwPerm 8 w0 ∗ ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 w1 ∗
      ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 w2 ∗ ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))

/-- The continuation of `load_lv`/`store_lv` on an lvalue that is not a property. -/
abbrev lvK0 (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `load_lv` from `40001694`: `emit_op_effect(c, op, pops, pushes)`, then the operand `i`. -/
theorem ld_go {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {i op pops pushes : Nat} {w0 w1 w2 : BitVec (8 * 8)}
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (hv : LvP x v) (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 48) (h9 : v 9 = x 10) (h10 : v 10 = x 10)
    (h8 : v 8 = (x 11).sshiftRight 32) (h11 : v 11 = BitVec.ofNat 64 op) (h12 : v 12 = BitVec.ofNat 64 pops)
    (h13 : v 13 = BitVec.ofNat 64 pushes) (hop : op < 256) (hpo : pops ≤ e.sp) (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 190 -∗ lvFr x w0 w1 w2 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      lvK0 x f fa s (e.emitIns op pops pushes (Em.u16b i)) Φ -∗
      WP (AExpr.run ⟨&load_lv+0x44#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5⟩ HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_regs u hu
  have pu : LvP x u := by rw [← hu]; lv_tac
  have hu2 : u 2 = x 2 - 48 := by rw [← hu]; sl_simp; exact h2
  iapply emit_op_effect_spec (x := u) (op := op) (pops := pops) (pushes := pushes)
    (by rw [← hu]; sl_simp; try exact hv0)
    (by rw [pu 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [hu2]; bv_omega) (by rw [hu2]; bv_omega) (by rw [← hu]; sl_simp; rw [h10]; exact hc) hal
    (by rw [← hu]; sl_simp; exact h11) (by rw [← hu]; sl_simp; exact h12) (by rw [← hu]; sl_simp; exact h13)
    hop hpo hpu $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [hu2, show x 2 - 48 - 1520 = x 2 - 1568 by bv_omega]; iexact Hs
  · rw [show u 10 = x 10 by rw [← hu]; sl_simp; exact h10]; iexact Hfs
  iintro %hp %x1 %hc1 Hs HW HV Hfs HE
  have p1 := lvP_clob pu hc1
  have g9 : x1 9 = x 10 := by rw [hc1 9 (by decide), ← hu]; sl_simp; exact h9
  have g8 : x1 8 = (x 11).sshiftRight 32 := by rw [hc1 8 (by decide), ← hu]; sl_simp; exact h8
  have g2 : x1 2 = x 2 - 48 := by rw [hc1 2 (by decide), hu2]
  have g0 : x1 0 = 0 := by rw [hc1 0 (by decide), ← hu]; sl_simp; try exact hv0
  rw [show u 1 &&& 18446744073709551614#64 = &load_lv+0x48#64 by rw [← hu]; sl_simp,
    show u 2 - 1520 = x 2 - 1568 by rw [hu2]; bv_omega, show u 10 = x 10 by rw [← hu]; sl_simp; exact h10]
  sl_step Hc
  all_goals try (rw [g9])
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have py : LvP x y := by rw [← hy]; lv_tac
  have hy2 : y 2 = x 2 - 48 := by rw [← hy]; sl_simp; exact g2
  have hy10 : y 10 = s := by rw [← hy]; sl_simp
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 184 (by bv_omega)).1 $$ Hs
  iapply emit_byte_em (x := y) (by rw [← hy]; sl_simp; try exact g0)
    (by rw [py 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) $$ HC HΦ HV [Hs] HW [HE]
  · rw [hy2, show x 2 - 48 - 1472 = x 2 - 1520 by bv_omega]; iexact Hs
  · rw [hy10]; iexact HE
  iintro %z %hcz Hs HW HV HE
  have pz := lvP_clob py hcz
  have f8 : z 8 = (x 11).sshiftRight 32 := by rw [hcz 8 (by decide), ← hy]; sl_simp; exact g8
  have f9 : z 9 = x 10 := by rw [hcz 9 (by decide), ← hy]; sl_simp; exact g9
  have f2 : z 2 = x 2 - 48 := by rw [hcz 2 (by decide), hy2]
  rw [show y 1 &&& 18446744073709551614#64 = &load_lv+0x54#64 by rw [← hy]; sl_simp,
    show y 2 - 1472 = x 2 - 1520 by rw [hy2]; bv_omega, hy10,
    show (y 11).setWidth 8 = BitVec.ofNat 8 i by rw [← hy]; sl_simp; rw [g8]; exact lv_b0 hi hi16]
  sl_step Hc
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  all_goals try (rw [f9])
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u2 hu2
  have cu : Clobbers x u2 callerSaved := lvP_fin (by rw [← hu2]; lv_tac) (by rw [← hu2]; sl_simp)
    (by rw [← hu2]; sl_simp; rw [f2]; bv_omega) (by rw [← hu2]; sl_simp) (by rw [← hu2]; sl_simp)
  ihave ⟨Hs6, Hs⟩ := (slots_split (a := x 2 - 1520) (b := x 2 - 1472) 6 178 (by bv_omega)).1 $$ Hs
  iapply emit_byte_em (x := u2) (by rw [cu 0 (by decide)]; rw [← hv0, hv 0 (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by rw [cu 3 (by decide)]; exact hgp) (by rw [cu 2 (by decide)]; exact hsp)
    (by rw [cu 2 (by decide)]; bv_omega) (by rw [show u2 10 = s by rw [← hu2]; sl_simp]; exact hal)
    $$ HC HΦ HV [Hs S0 S1 S2 S3 S4 S5] HW [HE]
  · rw [cu 2 (by decide)]
    iapply (slots_split (a := x 2 - 1472) (b := x 2 - 48) 178 6 (by bv_omega)).2
    iframe Hs
    iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
    iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
    iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
    iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
    iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
    iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
    iempintro
  · rw [show u2 10 = s by rw [← hu2]; sl_simp]; iexact HE
  iintro %z2 %hcz2 Hs HW HV HE
  rw [show u2 1 = x 1 by rw [← hu2]; sl_simp, cu 2 (by decide), show u2 10 = s by rw [← hu2]; sl_simp,
    show (u2 11).setWidth 8 = BitVec.ofNat 8 (i / 256) by rw [← hu2]; sl_simp; rw [f8]; exact lv_b1 hi hi16]
  rw [show e.emitIns op pops pushes (Em.u16b i) = ((e.emitOpEffect op pops pushes).emitByte
    (BitVec.ofNat 8 i)).emitByte (BitVec.ofNat 8 (i / 256)) from rfl]
  iapply K $$ %z2 %(cu.trans hcz2) [H6 Hs6 Hs] HW HV Hfs HE
  iapply (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 190 (by bv_omega)).2
  iframe H6
  iapply (slots_split (a := x 2 - 1520) (b := x 2 - 1472) 6 184 (by bv_omega)).2
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `store_lv` from `400014c4`: `emit_op_effect(c, op, pops, pushes)`, then the operand `i`. -/
theorem st_go {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {i op pops pushes : Nat} {w0 w1 w2 : BitVec (8 * 8)}
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (hv : LvP x v) (hv0 : v 0 = 0) (h2 : v 2 = x 2 - 48) (h9 : v 9 = x 10)
    (h8 : v 8 = (x 11).sshiftRight 32) (h11 : v 11 = BitVec.ofNat 64 op) (h12 : v 12 = BitVec.ofNat 64 pops)
    (h13 : v 13 = BitVec.ofNat 64 pushes) (hop : op < 256) (hpo : pops ≤ e.sp) (hpu : pushes ≤ 4) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 190 -∗ lvFr x w0 w1 w2 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      lvK0 x f fa s (e.emitIns op pops pushes (Em.u16b i)) Φ -∗
      WP (AExpr.run ⟨&store_lv+0x54#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5⟩ HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have pu : LvP x u := by rw [← hu]; lv_tac
  have hu2 : u 2 = x 2 - 48 := by rw [← hu]; sl_simp; exact h2
  iapply emit_op_effect_spec (x := u) (op := op) (pops := pops) (pushes := pushes)
    (by rw [← hu]; sl_simp; try exact hv0)
    (by rw [pu 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [hu2]; bv_omega) (by rw [hu2]; bv_omega) (by rw [← hu]; sl_simp; rw [h9]; exact hc) hal
    (by rw [← hu]; sl_simp; exact h11) (by rw [← hu]; sl_simp; exact h12) (by rw [← hu]; sl_simp; exact h13)
    hop hpo hpu $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [hu2, show x 2 - 48 - 1520 = x 2 - 1568 by bv_omega]; iexact Hs
  · rw [show u 10 = x 10 by rw [← hu]; sl_simp; exact h9]; iexact Hfs
  iintro %hp %x1 %hc1 Hs HW HV Hfs HE
  have p1 := lvP_clob pu hc1
  have g9 : x1 9 = x 10 := by rw [hc1 9 (by decide), ← hu]; sl_simp; exact h9
  have g8 : x1 8 = (x 11).sshiftRight 32 := by rw [hc1 8 (by decide), ← hu]; sl_simp; exact h8
  have g2 : x1 2 = x 2 - 48 := by rw [hc1 2 (by decide), hu2]
  have g0 : x1 0 = 0 := by rw [hc1 0 (by decide), ← hu]; sl_simp; try exact hv0
  rw [show u 1 &&& 18446744073709551614#64 = &store_lv+0x5c#64 by rw [← hu]; sl_simp,
    show u 2 - 1520 = x 2 - 1568 by rw [hu2]; bv_omega, show u 10 = x 10 by rw [← hu]; sl_simp; exact h9]
  sl_step Hc
  all_goals try (rw [g9])
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have py : LvP x y := by rw [← hy]; lv_tac
  have hy2 : y 2 = x 2 - 48 := by rw [← hy]; sl_simp; exact g2
  have hy10 : y 10 = s := by rw [← hy]; sl_simp
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 184 (by bv_omega)).1 $$ Hs
  iapply emit_byte_em (x := y) (by rw [← hy]; sl_simp; try exact g0)
    (by rw [py 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega) (by rw [hy10]; exact hal) $$ HC HΦ HV [Hs] HW [HE]
  · rw [hy2, show x 2 - 48 - 1472 = x 2 - 1520 by bv_omega]; iexact Hs
  · rw [hy10]; iexact HE
  iintro %z %hcz Hs HW HV HE
  have pz := lvP_clob py hcz
  have f8 : z 8 = (x 11).sshiftRight 32 := by rw [hcz 8 (by decide), ← hy]; sl_simp; exact g8
  have f9 : z 9 = x 10 := by rw [hcz 9 (by decide), ← hy]; sl_simp; exact g9
  have f2 : z 2 = x 2 - 48 := by rw [hcz 2 (by decide), hy2]
  rw [show y 1 &&& 18446744073709551614#64 = &store_lv+0x68#64 by rw [← hy]; sl_simp,
    show y 2 - 1472 = x 2 - 1520 by rw [hy2]; bv_omega, hy10,
    show (y 11).setWidth 8 = BitVec.ofNat 8 i by rw [← hy]; sl_simp; rw [g8]; exact lv_b0 hi hi16]
  sl_step Hc
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  all_goals try (rw [f9])
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  all_goals try (rw [f2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u2 hu2
  have cu : Clobbers x u2 callerSaved := lvP_fin (by rw [← hu2]; lv_tac) (by rw [← hu2]; sl_simp)
    (by rw [← hu2]; sl_simp; rw [f2]; bv_omega) (by rw [← hu2]; sl_simp) (by rw [← hu2]; sl_simp)
  ihave ⟨Hs6, Hs⟩ := (slots_split (a := x 2 - 1520) (b := x 2 - 1472) 6 178 (by bv_omega)).1 $$ Hs
  iapply emit_byte_em (x := u2) (by rw [cu 0 (by decide)]; rw [← hv0, hv 0 (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by rw [cu 3 (by decide)]; exact hgp) (by rw [cu 2 (by decide)]; exact hsp)
    (by rw [cu 2 (by decide)]; bv_omega) (by rw [show u2 10 = s by rw [← hu2]; sl_simp]; exact hal)
    $$ HC HΦ HV [Hs S0 S1 S2 S3 S4 S5] HW [HE]
  · rw [cu 2 (by decide)]
    iapply (slots_split (a := x 2 - 1472) (b := x 2 - 48) 178 6 (by bv_omega)).2
    iframe Hs
    iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
    iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
    iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
    iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
    iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
    iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
    iempintro
  · rw [show u2 10 = s by rw [← hu2]; sl_simp]; iexact HE
  iintro %z2 %hcz2 Hs HW HV HE
  rw [show u2 1 = x 1 by rw [← hu2]; sl_simp, cu 2 (by decide), show u2 10 = s by rw [← hu2]; sl_simp,
    show (u2 11).setWidth 8 = BitVec.ofNat 8 (i / 256) by rw [← hu2]; sl_simp; rw [f8]; exact lv_b1 hi hi16]
  rw [show e.emitIns op pops pushes (Em.u16b i) = ((e.emitOpEffect op pops pushes).emitByte
    (BitVec.ofNat 8 i)).emitByte (BitVec.ofNat 8 (i / 256)) from rfl]
  iapply K $$ %z2 %(cu.trans hcz2) [H6 Hs6 Hs] HW HV Hfs HE
  iapply (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 190 (by bv_omega)).2
  iframe H6
  iapply (slots_split (a := x 2 - 1520) (b := x 2 - 1472) 6 184 (by bv_omega)).2
  iframe

omit HG in
theorem lvFr_slots (x : Nat → BitVec 64) (w0 w1 w2 w3 w4 w5 : BitVec (8 * 8)) :
    ⊢ ptsN (x 2 - 48) (.own 1) rwPerm 8 w0 -∗ ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 w1 -∗
      ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 w2 -∗ ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 w3 -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 -∗ slots (x 2 - 48) 6 := by
  iintro S0 S1 S2 S3 S4 S5
  iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
  iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
  iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
  iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
  iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
  iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
  iempintro

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `load_lv(c, lv)` (`40001650`), with `lv` of kind `kd` and index `i` in `a1`. -/
theorem load_lv_spec0 {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (hpo : kd = 3#32 → 2 ≤ e.sp) (k4 : kd ≠ 4#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvK0 x f fa s (lvLoad e kd i) Φ -∗
      WP (AExpr.run ⟨&load_lv#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb0
  · have k3 : kd = 3#32 := by rw [← hk]; bv_decide
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    have cv : Clobbers x v callerSaved := lvP_fin (by rw [← hv]; lv_tac) (by rw [← hv]; sl_simp)
      (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp)
    have cv10 : v 10 = x 10 := by rw [← hv]; sl_simp
    rw [show lvLoad e kd i = e.emitOpEffect 39 2 1 by simp [lvLoad, k3]; rfl]
    ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 190 (by bv_omega)).1 $$ Hs
    iapply emit_op_effect_spec (x := v) (op := 39) (pops := 2) (pushes := 1) (by rw [cv 0 (by decide)]; exact hx0)
      (by rw [cv 3 (by decide)]; exact hgp) (by rw [cv 2 (by decide)]; exact hsp)
      (by rw [cv 2 (by decide)]; bv_omega) (by rw [cv10]; exact hc) hal
      (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try rfl)
      (by decide) (hpo k3) (by omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
    · rw [cv 2 (by decide)]; iexact Hs
    · rw [cv10]; iexact Hfs
    iintro %hp %x' %hc' Hs HW HV Hfs HE
    rw [cv 1 (by decide), cv10, cv 2 (by decide)]
    iapply K $$ %x' %(cv.trans hc') [H6 Hs] HW HV Hfs HE
    iapply (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 190 (by bv_omega)).2
    iframe
  have k3 : kd ≠ 3#32 := by rw [← hk]; bv_decide
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 48) 190 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, S1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, S2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, S3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, S4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ H6
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hb1
  · sl_step Hc
    sl_step Hc
    sl_cases hb2
    · have k4 : kd ≠ 4#32 := by rw [← hk]; bv_decide
      have k1 : kd ≠ 1#32 := by rw [← hk]; bv_decide
      have k2 : kd ≠ 2#32 := by rw [← hk]; bv_decide
      sl_step Hc
      all_goals try bv_omega
      sl_step Hc
      all_goals try bv_omega
      sl_step Hc
      sl_step Hc
      sl_regs v hv
      have cv : Clobbers x v callerSaved := lvP_fin (by rw [← hv]; lv_tac) (by rw [← hv]; sl_simp)
        (by rw [← hv]; sl_simp; bv_omega) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp)
      rw [show lvLoad e kd i = e by simp [lvLoad, k1, k2, k3, k4]]
      ihave HF := lvFr_slots x $$ S0 S1 S2 S3 S4 S5
      iapply K $$ %v %cv [Hs HF] HW HV Hfs HE
      iapply (slots_split (a := x 2 - 1568) (b := x 2 - 48) 190 6 (by bv_omega)).2
      iframe
    exact absurd (by rw [← hk]; bv_decide : kd = 4#32) k4
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb3
  · have k1 : kd = 1#32 := by rw [← hk]; bv_decide
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    rw [show lvLoad e kd i = e.emitIns Op.GET_LOCAL 0 1 (Em.u16b i) by simp [lvLoad, k1]]
    iapply ld_go hgp hsp hsl hc hal hi hi16 (v := v) (by rw [← hv]; lv_tac) (by rw [← hv]; sl_simp; try exact hx0)
      (by rw [← hv]; sl_simp; bv_omega) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp)
      (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try rfl)
      (by decide) (by omega) (by omega) $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE K
    simp only [lvFr]; iframe
  have k1 : kd ≠ 1#32 := by rw [← hk]; bv_decide
  sl_step Hc
  sl_step Hc
  sl_cases hb4
  · have k2 : kd ≠ 2#32 := by rw [← hk]; bv_decide
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    have cv : Clobbers x v callerSaved := lvP_fin (by rw [← hv]; lv_tac) (by rw [← hv]; sl_simp)
      (by rw [← hv]; sl_simp; bv_omega) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp)
    rw [show lvLoad e kd i = e by simp [lvLoad, k1, k2, k3, k4]]
    ihave HF := lvFr_slots x $$ S0 S1 S2 S3 S4 S5
    iapply K $$ %v %cv [Hs HF] HW HV Hfs HE
    iapply (slots_split (a := x 2 - 1568) (b := x 2 - 48) 190 6 (by bv_omega)).2
    iframe
  have k2 : kd = 2#32 := by rw [← hk]; bv_decide
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  rw [show lvLoad e kd i = e.emitIns Op.GET_GLOBAL 0 1 (Em.u16b i) by simp [lvLoad, k2]]
  iapply ld_go hgp hsp hsl hc hal hi hi16 (v := v) (by rw [← hv]; lv_tac) (by rw [← hv]; sl_simp; try exact hx0)
    (by rw [← hv]; sl_simp; bv_omega) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp)
    (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try rfl)
    (by decide) (by omega) (by omega) $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE K
  simp only [lvFr]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `store_lv(c, lv)` (`40001470`), with `lv` of kind `kd` and index `i` in `a1`: a syntax error
unless `kd` is `1`, `2` or `3`. -/
theorem store_lv_spec0 {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (h1 : 1 ≤ e.sp) (h3 : kd = 3#32 → 3 ≤ e.sp) (k4 : kd ≠ 4#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvK0 x f fa s (lvStore e kd i) Φ -∗
      WP (AExpr.run ⟨&store_lv#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb0
  · have k3 : kd = 3#32 := by rw [← hk]; bv_decide
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    have cv : Clobbers x v callerSaved := lvP_fin (by rw [← hv]; lv_tac) (by rw [← hv]; sl_simp)
      (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp)
    have cv10 : v 10 = x 10 := by rw [← hv]; sl_simp
    rw [show lvStore e kd i = e.emitOpEffect 40 3 1 by simp [lvStore, k3]; rfl]
    ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 190 (by bv_omega)).1 $$ Hs
    iapply emit_op_effect_spec (x := v) (op := 40) (pops := 3) (pushes := 1) (by rw [cv 0 (by decide)]; exact hx0)
      (by rw [cv 3 (by decide)]; exact hgp) (by rw [cv 2 (by decide)]; exact hsp)
      (by rw [cv 2 (by decide)]; bv_omega) (by rw [cv10]; exact hc) hal
      (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try rfl)
      (by decide) (h3 k3) (by omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
    · rw [cv 2 (by decide)]; iexact Hs
    · rw [cv10]; iexact Hfs
    iintro %hp %x' %hc' Hs HW HV Hfs HE
    rw [cv 1 (by decide), cv10, cv 2 (by decide)]
    iapply K $$ %x' %(cv.trans hc') [H6 Hs] HW HV Hfs HE
    iapply (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 190 (by bv_omega)).2
    iframe
  have k3 : kd ≠ 3#32 := by rw [← hk]; bv_decide
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 48) 190 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, S1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, S2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, S3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, S4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ H6
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hb1
  · sl_step Hc
    sl_step Hc
    sl_cases hb2
    · sl_step Hc
      all_goals try bv_omega
      sl_step Hc
      all_goals try bv_omega
      sl_step Hc
      all_goals try bv_omega
      sl_step Hc
      all_goals try bv_omega
      sl_regs y hy
      ihave ⟨H10, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1488) 10 180 (by bv_omega)).1 $$ Hs
      iapply syntax_error_lit (x := y) (pm := pm) (fa := fa) (fn := fn) 356 (cMsg "invalid assignment target")
        (by rw [← hy]; sl_simp; try exact hx0) (by rw [← hy]; sl_simp; exact hgp)
        (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp)
        (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) $$ HC HV [Hs] HW HΦ
      rw [← hy]; sl_simp; rw [show x 2 + 18446744073709551568#64 - 1440 = x 2 - 1488 by bv_omega]; iexact Hs
    exact absurd (by rw [← hk]; bv_decide : kd = 4#32) k4
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb3
  · have KK : kd = 1#32 := by rw [← hk]; bv_decide
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have pu : LvP x u := by rw [← hu]; lv_tac
    have hu2 : u 2 = x 2 - 48 := by rw [← hu]; sl_simp; bv_omega
    have hu10 : u 10 = x 10 := by rw [← hu]; sl_simp
    iapply emit_op_effect_spec (x := u) (op := 2) (pops := 1) (pushes := 2)
      (by rw [← hu]; sl_simp; try exact hx0)
      (by rw [pu 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [hu2]; bv_omega) (by rw [hu2]; bv_omega) (by rw [hu10]; exact hc) hal
      (by rw [← hu]; sl_simp; try rfl) (by rw [← hu]; sl_simp; try rfl) (by rw [← hu]; sl_simp; try rfl)
      (by decide) h1 (by omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
    · rw [hu2, show x 2 - 48 - 1520 = x 2 - 1568 by bv_omega]; iexact Hs
    · rw [hu10]; iexact Hfs
    iintro %hp %x1 %hc1 Hs HW HV Hfs HE
    have g0 : x1 0 = 0 := by rw [hc1 0 (by decide), ← hu]; sl_simp; try exact hx0
    rw [show u 1 &&& 18446744073709551614#64 = &store_lv+0x98#64 by rw [← hu]; sl_simp,
      show u 2 - 1520 = x 2 - 1568 by rw [hu2]; bv_omega, hu10]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    rw [show lvStore e kd i = (e.emitOpEffect 2 1 2).emitIns Op.SET_LOCAL 1 0 (Em.u16b i) by simp [lvStore, KK]; rfl]
    iapply st_go hgp hsp hsl hc hal hi hi16 (v := v) (by rw [← hv]; exact lvP_upd (lvP_upd (lvP_upd (lvP_clob pu hc1) (by decide)) (by decide)) (by decide))
      (by rw [← hv]; sl_simp <;> exact g0)
      (by rw [← hv]; sl_simp; rw [hc1 2 (by decide), hu2])
      (by rw [← hv]; sl_simp; rw [hc1 9 (by decide), ← hu]; sl_simp)
      (by rw [← hv]; sl_simp; rw [hc1 8 (by decide), ← hu]; sl_simp)
      (by rw [← hv]; sl_simp <;> rfl) (by rw [← hv]; sl_simp <;> rfl) (by rw [← hv]; sl_simp <;> rfl)
      (by decide) (by simp only [Em.emitOpEffect]; omega) (by omega) $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE K
    simp only [lvFr]; iframe
  have k1 : kd ≠ 1#32 := by rw [← hk]; bv_decide
  sl_step Hc
  sl_step Hc
  sl_cases hb4
  · sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    all_goals try bv_omega
    sl_regs y hy
    ihave ⟨H10, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1488) 10 180 (by bv_omega)).1 $$ Hs
    iapply syntax_error_lit (x := y) (pm := pm) (fa := fa) (fn := fn) 356 (cMsg "invalid assignment target")
      (by rw [← hy]; sl_simp; try exact hx0) (by rw [← hy]; sl_simp; exact hgp)
      (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) $$ HC HV [Hs] HW HΦ
    rw [← hy]; sl_simp; rw [show x 2 + 18446744073709551568#64 - 1440 = x 2 - 1488 by bv_omega]; iexact Hs
  have KK : kd = 2#32 := by rw [← hk]; bv_decide
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have pu : LvP x u := by rw [← hu]; lv_tac
  have hu2 : u 2 = x 2 - 48 := by rw [← hu]; sl_simp; bv_omega
  have hu10 : u 10 = x 10 := by rw [← hu]; sl_simp
  iapply emit_op_effect_spec (x := u) (op := 2) (pops := 1) (pushes := 2)
    (by rw [← hu]; sl_simp; try exact hx0)
    (by rw [pu 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [hu2]; bv_omega) (by rw [hu2]; bv_omega) (by rw [hu10]; exact hc) hal
    (by rw [← hu]; sl_simp; try rfl) (by rw [← hu]; sl_simp; try rfl) (by rw [← hu]; sl_simp; try rfl)
    (by decide) h1 (by omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [hu2, show x 2 - 48 - 1520 = x 2 - 1568 by bv_omega]; iexact Hs
  · rw [hu10]; iexact Hfs
  iintro %hp %x1 %hc1 Hs HW HV Hfs HE
  have g0 : x1 0 = 0 := by rw [hc1 0 (by decide), ← hu]; sl_simp; try exact hx0
  rw [show u 1 &&& 18446744073709551614#64 = &store_lv+0x48#64 by rw [← hu]; sl_simp,
    show u 2 - 1520 = x 2 - 1568 by rw [hu2]; bv_omega, hu10]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  rw [show lvStore e kd i = (e.emitOpEffect 2 1 2).emitIns Op.SET_GLOBAL 1 0 (Em.u16b i) by simp [lvStore, KK]; rfl]
  iapply st_go hgp hsp hsl hc hal hi hi16 (v := v) (by rw [← hv]; exact lvP_upd (lvP_upd (lvP_upd (lvP_clob pu hc1) (by decide)) (by decide)) (by decide))
    (by rw [← hv]; sl_simp <;> exact g0)
    (by rw [← hv]; sl_simp; rw [hc1 2 (by decide), hu2])
    (by rw [← hv]; sl_simp; rw [hc1 9 (by decide), ← hu]; sl_simp)
    (by rw [← hv]; sl_simp; rw [hc1 8 (by decide), ← hu]; sl_simp)
    (by rw [← hv]; sl_simp <;> rfl) (by rw [← hv]; sl_simp <;> rfl) (by rw [← hv]; sl_simp <;> rfl)
    (by decide) (by simp only [Em.emitOpEffect]; omega) (by omega) $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5] HW Hfs HE K
  simp only [lvFr]; iframe

/-- The continuation of `load_lv`/`store_lv`. -/
abbrev lvK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

theorem lvK_lvK0 {x f : Nat → BitVec 64} {fa s : Addr} {e e0 : Em} {Φ : Byte → IP}
    (hsl : 1584 ≤ (x 2).toNat) (h1 : e.nconsts = e0.nconsts) (h2 : e.nics = e0.nics) :
    ⊢ slots (x 2 - 1584) 2 -∗ lvCs s e0 -∗ lvK x f fa s e Φ -∗ lvK0 x f fa s e Φ := by
  iintro H2 Hc K %x' %hc Hs HW HV Hfs HE
  ihave Hc := lvCs_mono h1 h2 $$ Hc
  iapply K $$ %x' %hc [H2 Hs] HW HV Hfs HE Hc
  iapply (slots_split (a := x 2 - 1584) (b := x 2 - 1568) 2 196 (by bv_omega)).2
  iframe

omit G HG in
theorem lv_s0 {v : BitVec 64} {i : Nat} (h : v.extractLsb' 32 32 = BitVec.ofNat 32 i) (hi : i < 2 ^ 16) :
    v.sshiftRight 32 = BitVec.ofNat 64 i := by
  have e : ∀ v : BitVec 64, v.extractLsb' 32 32 < 0x10000#32 →
      v.sshiftRight 32 = (v.extractLsb' 32 32).setWidth 64 := by
    intro v; bv_decide
  rw [e _ (by rw [h]; apply BitVec.lt_def.2; simp; omega), h]
  apply BitVec.eq_of_toNat_eq; simp; omega


set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `load_lv(c, lv)` (`400017d8`) on a property lvalue (`LV_PROP`, kind `4`). -/
theorem load_lv_prop {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = 4#32) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (hpo : 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ propName i -∗ cpVarsF fa -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lvK x f fa s (lvLoad e 4#32 i) Φ -∗
      WP (AExpr.run ⟨&load_lv#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hnm HV Hs HW Hfs HE Hcs K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨H2, Hs⟩ := (slots_split (a := x 2 - 1584) (b := x 2 - 1568) 2 196 (by bv_omega)).1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb0
  · exfalso; bv_decide
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 48) 190 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, S1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, S2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, S3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, S4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ H6
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hb1
  rotate_left
  · exfalso; bv_decide
  sl_step Hc
  sl_step Hc
  sl_cases hb2
  · exfalso; bv_decide
  sl_step Hc
  sl_cases hb3
  · -- `i ≠ 0`: `emit_prop(c, GET_PROP, i)`
    have hs0 := lv_s0 hi hi16
    have hi0 : i ≠ 0 := by rintro rfl; simp_all
    sl_step Hc
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs v hv
    have cv : Clobbers x v callerSaved := lvP_fin (by rw [← hv]; lv_tac) (by rw [← hv]; sl_simp)
      (by rw [← hv]; sl_simp; bv_omega) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp)
    have cv10 : v 10 = x 10 := by rw [← hv]; sl_simp
    unfold lvCs csAt
    icases Hcs with ⟨%cs, %hcs, H0, Hic⟩
    ihave HF := lvFr_slots x $$ S0 S1 S2 S3 S4 S5
    iapply emit_prop_spec (x := v) (op := 43) (nm := i) (by rw [cv 0 (by decide)]; exact hx0)
      (by rw [cv 3 (by decide)]; exact hgp) (by rw [cv 2 (by decide)]; exact hsp)
      (by rw [cv 2 (by decide)]; exact hsl) (by rw [cv10]; exact hc) hal
      (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try exact hs0) (by decide) (show cPops 43 ≤ e.sp by rw [show cPops 43 = 1 by decide]; exact hpo)
      $$ HC HΦ Hnm HV [H2 Hs HF] HW [Hfs] HE Hic
    · rw [cv 2 (by decide)]
      iapply (slots_split (a := x 2 - 1584) (b := x 2 - 1568) 2 196 (by bv_omega)).2
      iframe H2
      iapply (slots_split (a := x 2 - 1568) (b := x 2 - 48) 190 6 (by bv_omega)).2
      iframe
    · rw [cv10]; iexact Hfs
    iintro %x' %hc' %- Hs HW HV Hfs Hic HE
    rw [cv 1 (by decide), cv10, cv 2 (by decide)]
    rw [show lvLoad e 4#32 i = { e with nics := e.nics + 1 }.emitIns 43 (cPops 43) (cPushes 43) (Em.u16b e.nics)
      by simp [lvLoad, hi0]; rfl]
    iapply K $$ %x' %(cv.trans hc') Hs HW HV Hfs HE
    unfold lvCs csAt
    iexists cs
    isplitr
    · ipureintro; rw [emitIns_nc]; exact hcs
    rw [emitIns_ni]
    iframe
  -- `i = 0`: `emit_op_effect(c, OP_LENGTH, 1, 1)`
  have hi0 : i = 0 := by
    have h := lv_s0 hi hi16
    rw [Classical.not_not.1 hb3] at h
    have := congrArg BitVec.toNat h
    simp at this; omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have cv : Clobbers x v callerSaved := lvP_fin (by rw [← hv]; lv_tac) (by rw [← hv]; sl_simp)
    (by rw [← hv]; sl_simp; bv_omega) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp)
  have cv10 : v 10 = x 10 := by rw [← hv]; sl_simp
  rw [show lvLoad e 4#32 i = e.emitOpEffect 41 1 1 by simp [lvLoad, hi0]]
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 184 (by bv_omega)).1 $$ Hs
  ihave HF := lvFr_slots x $$ S0 S1 S2 S3 S4 S5
  iapply emit_op_effect_spec (x := v) (op := 41) (pops := 1) (pushes := 1) (by rw [cv 0 (by decide)]; exact hx0)
    (by rw [cv 3 (by decide)]; exact hgp) (by rw [cv 2 (by decide)]; exact hsp)
    (by rw [cv 2 (by decide)]; bv_omega) (by rw [cv10]; exact hc) hal
    (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try rfl)
    (by decide) hpo (by omega) $$ HC HΦ HV [Hs HF] HW [Hfs] HE
  · rw [cv 2 (by decide)]
    iapply (slots_split (a := x 2 - 1520) (b := x 2 - 48) 184 6 (by bv_omega)).2
    iframe
  · rw [cv10]; iexact Hfs
  iintro %hp %x' %hc' Hs HW HV Hfs HE
  rw [cv 1 (by decide), cv10, cv 2 (by decide)]
  iapply K $$ %x' %(cv.trans hc') [H2 H6 Hs] HW HV Hfs HE
  · iapply (slots_split (a := x 2 - 1584) (b := x 2 - 1568) 2 196 (by bv_omega)).2
    iframe H2
    iapply (slots_split (a := x 2 - 1568) (b := x 2 - 1520) 6 190 (by bv_omega)).2
    iframe
  iapply lvCs_mono (by simp [Em.emitOpEffect]) (by simp [Em.emitOpEffect]) $$ Hcs

omit G HG in
theorem lv_msg316 : (postText.drop 316).take ((cMsg "assigning to .length is not supported").length + 1) =
    cMsg "assigning to .length is not supported" ++ [0] := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `store_lv(c, lv)` (`400015f8`) on a property lvalue (`LV_PROP`, kind `4`): a syntax error for
`.length`. -/
theorem store_lv_prop {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = 4#32) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (hpo : 2 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ propName i -∗ cpVarsF fa -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lvK x f fa s (lvStore e 4#32 i) Φ -∗
      WP (AExpr.run ⟨&store_lv#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hnm HV Hs HW Hfs HE Hcs K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨H2, Hs⟩ := (slots_split (a := x 2 - 1584) (b := x 2 - 1568) 2 196 (by bv_omega)).1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb0
  · exfalso; bv_decide
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 48) 190 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, S1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, S2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, S3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, S4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ H6
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hb1
  rotate_left
  · exfalso; bv_decide
  sl_step Hc
  sl_step Hc
  sl_cases hb2
  · exfalso; bv_decide
  sl_step Hc
  sl_cases hb3
  · -- `.length`: a syntax error
    sl_step Hc
    sl_step Hc
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    all_goals try bv_omega
    sl_regs y hy
    ihave ⟨H10, Hs⟩ := (slots_split (a := x 2 - 1568) (b := x 2 - 1488) 10 180 (by bv_omega)).1 $$ Hs
    iapply syntax_error_lit (x := y) (pm := pm) (fa := fa) (fn := fn) 316 (cMsg "assigning to .length is not supported")
      (by rw [← hy]; sl_simp; try exact hx0) (by rw [← hy]; sl_simp; exact hgp)
      (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp)
      lv_msg316 (by decide) (by decide +kernel) (by decide +kernel) (by decide) $$ HC HV [Hs] HW HΦ
    rw [← hy]; sl_simp; rw [show x 2 + 18446744073709551568#64 - 1440 = x 2 - 1488 by bv_omega]; iexact Hs
  have hs0 := lv_s0 hi hi16
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have cv : Clobbers x v callerSaved := lvP_fin (by rw [← hv]; lv_tac) (by rw [← hv]; sl_simp)
    (by rw [← hv]; sl_simp; bv_omega) (by rw [← hv]; sl_simp) (by rw [← hv]; sl_simp)
  have cv10 : v 10 = x 10 := by rw [← hv]; sl_simp
  unfold lvCs csAt
  icases Hcs with ⟨%cs, %hcs, H0, Hic⟩
  ihave HF := lvFr_slots x $$ S0 S1 S2 S3 S4 S5
  iapply emit_prop_spec (x := v) (op := 44) (nm := i) (by rw [cv 0 (by decide)]; exact hx0)
    (by rw [cv 3 (by decide)]; exact hgp) (by rw [cv 2 (by decide)]; exact hsp)
    (by rw [cv 2 (by decide)]; exact hsl) (by rw [cv10]; exact hc) hal
    (by rw [← hv]; sl_simp; try rfl) (by rw [← hv]; sl_simp; try exact hs0) (by decide)
    (show cPops 44 ≤ e.sp by rw [show cPops 44 = 2 by decide]; exact hpo)
    $$ HC HΦ Hnm HV [H2 Hs HF] HW [Hfs] HE Hic
  · rw [cv 2 (by decide)]
    iapply (slots_split (a := x 2 - 1584) (b := x 2 - 1568) 2 196 (by bv_omega)).2
    iframe H2
    iapply (slots_split (a := x 2 - 1568) (b := x 2 - 48) 190 6 (by bv_omega)).2
    iframe
  · rw [cv10]; iexact Hfs
  iintro %x' %hc' %- Hs HW HV Hfs Hic HE
  rw [cv 1 (by decide), cv10, cv 2 (by decide)]
  rw [show lvStore e 4#32 i = { e with nics := e.nics + 1 }.emitIns 44 (cPops 44) (cPushes 44) (Em.u16b e.nics)
    by simp [lvStore]; rfl]
  iapply K $$ %x' %(cv.trans hc') Hs HW HV Hfs HE
  unfold lvCs csAt
  iexists cs
  isplitr
  · ipureintro; rw [emitIns_nc]; exact hcs
  rw [emitIns_ni]
  iframe


set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `load_lv(c, lv)` (`400017d8`), with `lv` of kind `kd` and index `i` in `a1`. -/
theorem load_lv_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (hpo : kd = 3#32 → 2 ≤ e.sp) (hp4 : kd = 4#32 → 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lvK x f fa s (lvLoad e kd i) Φ -∗
      WP (AExpr.run ⟨&load_lv#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #HP HV Hs HW Hfs HE Hcs K
  by_cases k4 : kd = 4#32
  · subst k4
    unfold lvPN
    icases HP with (%h | #HP)
    · exact absurd rfl h
    iapply load_lv_prop hx0 hgp hsp hsl hc hal hk hi hi16 (hp4 rfl) $$ HC HΦ HP HV Hs HW Hfs HE Hcs K
  ihave ⟨H2, Hs⟩ := (slots_split (a := x 2 - 1584) (b := x 2 - 1568) 2 196 (by bv_omega)).1 $$ Hs
  iapply load_lv_spec0 hx0 hgp hsp (by omega) hc hal hk hi hi16 hpo k4 $$ HC HΦ HV Hs HW Hfs HE
  iapply lvK_lvK0 hsl (lvLoad_nc e kd i) (lvLoad_ni k4) $$ H2 Hcs K

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `store_lv(c, lv)` (`400015f8`), with `lv` of kind `kd` and index `i` in `a1`: a syntax error
unless `kd` is `1` to `4` (and for `.length`). -/
theorem store_lv_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1584 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i) (hi16 : i < 2 ^ 16)
    (h1 : 1 ≤ e.sp) (h3 : kd = 3#32 → 3 ≤ e.sp) (h4 : kd = 4#32 → 2 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗ slots (x 2 - 1584) 198 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗ lvK x f fa s (lvStore e kd i) Φ -∗
      WP (AExpr.run ⟨&store_lv#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #HP HV Hs HW Hfs HE Hcs K
  by_cases k4 : kd = 4#32
  · subst k4
    unfold lvPN
    icases HP with (%h | #HP)
    · exact absurd rfl h
    iapply store_lv_prop hx0 hgp hsp hsl hc hal hk hi hi16 (h4 rfl) $$ HC HΦ HP HV Hs HW Hfs HE Hcs K
  ihave ⟨H2, Hs⟩ := (slots_split (a := x 2 - 1584) (b := x 2 - 1568) 2 196 (by bv_omega)).1 $$ Hs
  iapply store_lv_spec0 hx0 hgp hsp (by omega) hc hal hk hi hi16 h1 h3 k4 $$ HC HΦ HV Hs HW Hfs HE
  iapply lvK_lvK0 hsl (lvStore_nc e kd i) (lvStore_ni k4) $$ H2 Hcs K

end JuicySteak.Sep
