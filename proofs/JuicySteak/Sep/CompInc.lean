/-
`increment` (`400015bc`): `++`/`--` on an lvalue.
-/
import JuicySteak.Sep.CompLv
import JuicySteak.Sep.CompPop

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

namespace Em
variable (e : Em)

theorem emitIns_maxSp (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).maxSp = max e.maxSp (e.sp - pops + pushes) := by
  simp [emitIns_eq]

theorem emitIns_sp (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).sp = e.sp - pops + pushes := by
  simp [emitIns_eq]

theorem emitIns_nl (op pops pushes : Nat) (args : List (BitVec 8)) :
    (e.emitIns op pops pushes args).nlocals = e.nlocals := by
  simp [emitIns_eq]

/-- `emitIns_inv`, with the bounds on the length and the depth taken from the result. -/
theorem emitIns_inv' {opn : List (Nat × Nat)} (hI : e.Inv opn) {op pops pushes : Nat}
    {args : List (BitVec 8)} (hop : op < Op.COUNT) (hnj : ¬ IsJmp op)
    (hargs : args.length = opArgBytes op) (heff : effOf op args = (pops, pushes))
    (hpops : pops ≤ e.sp) (hm : (e.emitIns op pops pushes args).maxSp ≤ 30000)
    (hL : (e.emitIns op pops pushes args).len ≤ 65535)
    (hc : op = Op.CONST → u16l args < e.nconsts)
    (hl : op = Op.GET_LOCAL ∨ op = Op.SET_LOCAL → u16l args < e.nlocals)
    (hg : op = Op.GET_GLOBAL ∨ op = Op.SET_GLOBAL → u16l args < 4096)
    (hp : op = Op.GET_PROP ∨ op = Op.SET_PROP → u16l args < e.nics := by nprop) :
    (e.emitIns op pops pushes args).Inv opn ∧ e.Ext (e.emitIns op pops pushes args) := by
  rw [emitIns_maxSp] at hm
  rw [eI_len] at hL
  exact e.emitIns_inv hI hop hnj hargs heff hpops (by omega) (by unfold opSize; omega) hc hl hg hp

end Em

variable [G : JuicyGS] [HG : HeapGS]
open Em


/-- The code of postfix `x++`/`x--` (`b = 1`/`0`) on a local or global before its `emit_pop`. -/
def incPre (e : Em) (kd : BitVec 32) (i b : Nat) : Em :=
  lvStore ((((lvLoad e kd i).emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1) kd i

/-- The code `increment(c, lv, b, pre)` emits for an lvalue of kind `kd` (`1` to `4`) and
index `i`. -/
noncomputable def incr (e : Em) (kd : BitVec 32) (i b : Nat) (pre : Bool) : Em :=
  if kd = 3#32 then
    if pre then lvStore ((lvLoad (e.emitOpEffect 3 2 4) kd i).emitOpEffect (32 - b) 1 1) kd i
    else (lvStore ((lvLoad (e.emitOpEffect 3 2 4) kd i).emitOpEffect (32 - b) 1 1) kd i).emitOpEffect (31 + b) 1 1
  else if kd = 4#32 then
    if pre then lvStore ((lvLoad (e.emitOpEffect 2 1 2) kd i).emitOpEffect (32 - b) 1 1) kd i
    else (lvStore ((lvLoad (e.emitOpEffect 2 1 2) kd i).emitOpEffect (32 - b) 1 1) kd i).emitOpEffect (31 + b) 1 1
  else if pre then lvStore ((lvLoad e kd i).emitOpEffect (32 - b) 1 1) kd i
  else (incPre e kd i b).emitPop

omit G HG in
theorem ee_ins (e : Em) (op po pu : Nat) : e.emitOpEffect op po pu = e.emitIns op po pu [] := rfl

omit G HG in
open Classical in
theorem emitPop_nc (e : Em) : e.emitPop.nconsts = e.nconsts := by
  unfold emitPop; split
  · rfl
  split
  · rfl
  exact emitIns_nc _ _ _ _ _

omit G HG in
theorem incr_nc (e : Em) (kd : BitVec 32) (i b : Nat) (pre : Bool) :
    (incr e kd i b pre).nconsts = e.nconsts := by
  unfold incr incPre; repeat' split
  all_goals simp only [emitPop_nc, lvStore_nc, ee_ins, emitIns_nc, lvLoad_nc]

omit G HG in
open Classical in
theorem emitPop_ni (e : Em) : e.emitPop.nics = e.nics := by
  unfold emitPop; split
  · rfl
  split
  · rfl
  exact emitIns_ni _ _ _ _ _

omit G HG in
theorem incr_ni {e : Em} {kd : BitVec 32} {i b : Nat} {pre : Bool} (k4 : kd ≠ 4#32) :
    (incr e kd i b pre).nics = e.nics := by
  unfold incr incPre; repeat' split
  all_goals simp_all only [emitPop_ni, lvStore_ni, ee_ins, emitIns_ni, lvLoad_ni, ne_eq, not_false_eq_true]

omit G HG in
theorem eff_u16 (i : Nat) :
    effOf Op.GET_LOCAL (Em.u16b i) = (0, 1) ∧ effOf Op.GET_GLOBAL (Em.u16b i) = (0, 1) ∧
    effOf Op.SET_LOCAL (Em.u16b i) = (1, 0) ∧ effOf Op.SET_GLOBAL (Em.u16b i) = (1, 0) := by
  simp [effOf, FnCode.effect, FnCode.byte, Em.u16b, Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP,
    Op.SET_LOCAL, Op.SET_GLOBAL]

omit G HG in
theorem eff_ops (b : Nat) (hb : b ≤ 1) :
    effOf 30 [] = (1, 1) ∧ effOf 2 [] = (1, 2) ∧ effOf 3 [] = (2, 4) ∧ effOf 39 [] = (2, 1) ∧
    effOf 40 [] = (3, 1) ∧ effOf (32 - b) [] = (1, 1) ∧ effOf (31 + b) [] = (1, 1) ∧
    32 - b < Op.COUNT ∧ ¬ IsJmp (32 - b) ∧ opArgBytes (32 - b) = 0 ∧
    31 + b < Op.COUNT ∧ ¬ IsJmp (31 + b) ∧ opArgBytes (31 + b) = 0 := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

macro "inc_inv" : tactic => `(tactic| (
  simp only [Em.emitIns_maxSp, Em.emitIns_sp, Em.eI_len, Em.emitIns_nl, Em.u16b, List.length_cons,
    List.length_nil] at *; omega))

macro "nop" : tactic => `(tactic| (intro h; first | exact absurd h (by decide) |
  (simp only [Op.CONST, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL] at h; omega)))

omit G HG in
theorem incPre_inv {e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i b : Nat} (hI : e.Inv opn)
    (hb : b ≤ 1) (hi16 : i < 2 ^ 16) (hk : kd = 1#32 ∨ kd = 2#32) (hl : kd = 1#32 → i < e.nlocals)
    (hg : kd = 2#32 → i < 4096) (hL : (incPre e kd i b).len ≤ 65535)
    (hm : (incPre e kd i b).maxSp ≤ 30000) :
    (incPre e kd i b).Inv opn ∧ 1 ≤ (incPre e kd i b).sp := by
  obtain ⟨o1, o2, o3, o4, o5, o6, -, o8, o9, o10, -⟩ := eff_ops b hb
  obtain ⟨u1, u2, u3, u4⟩ := eff_u16 i
  have hu := u16l_u16b i (by omega)
  have ee : ∀ (e : Em) op po pu, e.emitOpEffect op po pu = e.emitIns op po pu [] := fun _ _ _ _ => rfl
  rcases hk with k | k
  · have hl := hl k
    simp only [incPre, lvLoad, lvStore, k, if_true, ee] at hL hm ⊢
    obtain ⟨I1, -⟩ := e.emitIns_inv' hI (by decide) (by decide) rfl u1 (Nat.zero_le _) (by inc_inv) (by inc_inv)
      (by nop) (fun _ => by rw [hu]; exact hl) (by nop)
    obtain ⟨I2, -⟩ := Em.emitIns_inv' _ I1 (by decide) (by decide) rfl o1 (by inc_inv) (by inc_inv) (by inc_inv)
      (by nop) (by nop) (by nop)
    obtain ⟨I3, -⟩ := Em.emitIns_inv' _ I2 (by decide) (by decide) rfl o2 (by inc_inv) (by inc_inv) (by inc_inv)
      (by nop) (by nop) (by nop)
    obtain ⟨I4, -⟩ := Em.emitIns_inv' _ I3 (args := []) o8 o9 (by rw [o10]; rfl) o6 (by inc_inv) (by inc_inv) (by inc_inv)
      (by nop) (by nop) (by nop)
    obtain ⟨I5, -⟩ := Em.emitIns_inv' _ I4 (by decide) (by decide) rfl o2 (by inc_inv) (by inc_inv) (by inc_inv)
      (by nop) (by nop) (by nop)
    obtain ⟨I6, -⟩ := Em.emitIns_inv' _ I5 (by decide) (by decide) rfl u3 (by inc_inv) (by inc_inv) (by inc_inv)
      (by nop) (fun _ => by rw [hu]; inc_inv) (by nop)
    exact ⟨I6, by inc_inv⟩
  · have k1 : kd ≠ 1#32 := by rw [k]; decide
    simp only [incPre, lvLoad, lvStore, k, if_true, if_false, ee,
      show ((2#32 : BitVec 32) = 1#32) = False by decide] at hL hm ⊢
    obtain ⟨I1, -⟩ := e.emitIns_inv' hI (by decide) (by decide) rfl u2 (Nat.zero_le _) (by inc_inv) (by inc_inv)
      (by nop) (by nop) (fun _ => by rw [hu]; exact hg k)
    obtain ⟨I2, -⟩ := Em.emitIns_inv' _ I1 (by decide) (by decide) rfl o1 (by inc_inv) (by inc_inv) (by inc_inv)
      (by nop) (by nop) (by nop)
    obtain ⟨I3, -⟩ := Em.emitIns_inv' _ I2 (by decide) (by decide) rfl o2 (by inc_inv) (by inc_inv) (by inc_inv)
      (by nop) (by nop) (by nop)
    obtain ⟨I4, -⟩ := Em.emitIns_inv' _ I3 (args := []) o8 o9 (by rw [o10]; rfl) o6 (by inc_inv) (by inc_inv) (by inc_inv)
      (by nop) (by nop) (by nop)
    obtain ⟨I5, -⟩ := Em.emitIns_inv' _ I4 (by decide) (by decide) rfl o2 (by inc_inv) (by inc_inv) (by inc_inv)
      (by nop) (by nop) (by nop)
    obtain ⟨I6, -⟩ := Em.emitIns_inv' _ I5 (by decide) (by decide) rfl u4 (by inc_inv) (by inc_inv) (by inc_inv)
      (by nop) (by nop) (fun _ => by rw [hu]; exact hg k)
    exact ⟨I6, by inc_inv⟩

omit G HG in
theorem cp_inc {b : Nat} (hb : b ≤ 1) : cPops (32 - b) = 1 ∧ cPushes (32 - b) = 1 ∧
    cPops (31 + b) = 1 ∧ cPushes (31 + b) = 1 := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

theorem emAt_ok {s : Addr} {e : Em} : emAt s e ⊢ ⌜e.len ≤ 65535 ∧ e.maxSp ≤ 30000⌝ ∗ emAt s e := by
  iintro HE
  ihave ⟨%hl, Hl, K⟩ := emAt_len $$ HE
  ihave HE := K $$ Hl
  unfold emAt
  icases HE with ⟨%hb, HB⟩
  isplitr
  · ipureintro; exact ⟨by omega, hb.2.1⟩
  isplitr
  · ipureintro; exact hb
  iexact HB

/-- The registers `increment` keeps besides `ra`, `sp`, `s0`-`s3`. -/
def IncP (x v : Nat → BitVec 64) : Prop :=
  ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k

/-- The registers in the body of `increment`. -/
def IncR (x : Nat → BitVec 64) (b : Nat) (v : Nat → BitVec 64) : Prop :=
  IncP x v ∧ v 2 = x 2 - 64 ∧ v 8 = x 10 ∧ v 9 = x 13 ∧ v 18 = BitVec.ofNat 64 (32 - b) ∧
    v 19 = BitVec.ofNat 64 b

omit G HG in
theorem incP_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : IncP x v)
    (hj : j ∈ [1, 2, 8, 9, 18, 19] ∨ j ∈ callerSaved) : IncP x (updX v j w) := by
  intro k hk a1 a2 a8 a9 a18 a19
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · simp at hj; omega
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk a1 a2 a8 a9 a18 a19

omit G HG in
theorem incR_upd {x v : Nat → BitVec 64} {b j : Nat} {w : BitVec 64} (h : IncR x b v)
    (hj : j = 1 ∨ j ∈ callerSaved) : IncR x b (updX v j w) := by
  obtain ⟨hp, h2, h8, h9, h18, h19⟩ := h
  have n : j ≠ 2 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 18 ∧ j ≠ 19 := by
    rcases hj with rfl | hj
    · omega
    · simp [callerSaved] at hj; omega
  have hj' : j ∈ [1, 2, 8, 9, 18, 19] ∨ j ∈ callerSaved := by
    rcases hj with rfl | hj
    · exact Or.inl (by decide)
    · exact Or.inr hj
  refine ⟨incP_upd hp hj', ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [updX, Ne.symm n.1, Ne.symm n.2.1, Ne.symm n.2.2.1, Ne.symm n.2.2.2.1, Ne.symm n.2.2.2.2,
      _root_.false_and, if_false] <;> assumption

omit G HG in
theorem incR_clob {x v v' : Nat → BitVec 64} {b : Nat} (h : IncR x b v) (hc : Clobbers v v' callerSaved) :
    IncR x b v' := by
  obtain ⟨hp, h2, h8, h9, h18, h19⟩ := h
  refine ⟨fun k hk a1 a2 a8 a9 a18 a19 => (hc k hk).trans (hp k hk a1 a2 a8 a9 a18 a19), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc 2 (by decide)]; exact h2
  · rw [hc 8 (by decide)]; exact h8
  · rw [hc 9 (by decide)]; exact h9
  · rw [hc 18 (by decide)]; exact h18
  · rw [hc 19 (by decide)]; exact h19

omit G HG in
theorem incP_fin {x v : Nat → BitVec 64} (h : IncP x v) (h1 : v 1 = x 1) (h2 : v 2 = x 2) (h8 : v 8 = x 8)
    (h9 : v 9 = x 9) (h18 : v 18 = x 18) (h19 : v 19 = x 19) : Clobbers x v callerSaved := by
  intro k hk
  by_cases a1 : k = 1; · subst a1; exact h1
  by_cases a2 : k = 2; · subst a2; exact h2
  by_cases a8 : k = 8; · subst a8; exact h8
  by_cases a9 : k = 9; · subst a9; exact h9
  by_cases a18 : k = 18; · subst a18; exact h18
  by_cases a19 : k = 19; · subst a19; exact h19
  exact h k hk a1 a2 a8 a9 a18 a19

macro "inc_tac" : tactic => `(tactic| ((repeat (refine incR_upd ?_ (by decide))); first | assumption |
  (apply incR_clob (by assumption) (by assumption))))

omit HG in
theorem incFr_slots (x : Nat → BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec (8 * 8)) :
    ⊢ ptsN (x 2 - 64) (.own 1) rwPerm 8 w0 -∗ ptsN (x 2 - 64 + 8) (.own 1) rwPerm 8 w1 -∗
      ptsN (x 2 - 64 + 8 + 8) (.own 1) rwPerm 8 w2 -∗ ptsN (x 2 - 64 + 8 + 8 + 8) (.own 1) rwPerm 8 w3 -∗
      ptsN (x 2 - 64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 -∗
      ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 -∗
      ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w6 -∗
      ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w7 -∗ slots (x 2 - 64) 8 := by
  iintro S0 S1 S2 S3 S4 S5 S6 S7
  iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
  iapply slots_succ.2; isplitl [S1]; · iexists _; iexact S1
  iapply slots_succ.2; isplitl [S2]; · iexists _; iexact S2
  iapply slots_succ.2; isplitl [S3]; · iexists _; iexact S3
  iapply slots_succ.2; isplitl [S4]; · iexists _; iexact S4
  iapply slots_succ.2; isplitl [S5]; · iexists _; iexact S5
  iapply slots_succ.2; isplitl [S6]; · iexists _; iexact S6
  iapply slots_succ.2; isplitl [S7]; · iexists _; iexact S7
  iempintro

omit G HG in
theorem IncR.r0 {x v : Nat → BitVec 64} {b : Nat} (h : IncR x b v) (hx0 : x 0 = 0) : v 0 = 0 := by
  rw [h.1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx0]

omit G HG in
theorem IncR.r3 {x v : Nat → BitVec 64} {b : Nat} (h : IncR x b v) (hgp : x 3 = gpAddr) : v 3 = gpAddr := by
  rw [h.1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hgp]

omit G HG in
theorem inc_s2 {b : Nat} (hb : b ≤ 1) :
    BitVec.signExtend 64 (32#32 - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) = BitVec.ofNat 64 (32 - b) := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

omit G HG in
theorem inc_s3 {b : Nat} (hb : b ≤ 1) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) = BitVec.ofNat 64 b := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

omit HG in
theorem slots_join {a b : Addr} (k j n : Nat) (hb : b = a + BitVec.ofNat 64 (8 * k)) (hn : k + j = n) :
    ⊢ slots a k -∗ slots b j -∗ slots a n := by
  subst hn
  iintro H1 H2
  iapply (slots_split k j hb).2
  iframe

/-- The continuation of `increment` on an lvalue that is not a property. -/
abbrev incK0 (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1632) 204 -∗ rtWorld -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- The continuation of `increment`. -/
abbrev incK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1648) 206 -∗ rtWorld -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

theorem incK_incK0 {x f : Nat → BitVec 64} {fa s : Addr} {e e0 : Em} {Φ : Byte → IP}
    (hsl : 1648 ≤ (x 2).toNat) (h1 : e.nconsts = e0.nconsts) (h2 : e.nics = e0.nics) :
    ⊢ slots (x 2 - 1648) 2 -∗ lvCs s e0 -∗ incK x f fa s e Φ -∗ incK0 x f fa s e Φ := by
  iintro H2 Hc K %x' %hc Hs HW HV Hfs HE
  ihave Hc := lvCs_mono h1 h2 $$ Hc
  iapply K $$ %x' %hc [H2 Hs] HW HV Hfs HE Hc
  iapply (slots_split (a := x 2 - 1648) (b := x 2 - 1632) 2 204 (by bv_omega)).2
  iframe

theorem incK_incK0P {x f : Nat → BitVec 64} {fa s : Addr} {e e0 : Em} {Φ : Byte → IP} {P : Prop}
    (hsl : 1648 ≤ (x 2).toNat) (h1 : e.nconsts = e0.nconsts) (h2 : e.nics = e0.nics) :
    ⊢ slots (x 2 - 1648) 2 -∗ lvCs s e0 -∗ (⌜P⌝ -∗ incK x f fa s e Φ) -∗ ⌜P⌝ -∗ incK0 x f fa s e Φ := by
  iintro H2 Hc K %hP
  iapply incK_incK0 hsl h1 h2 $$ H2 Hc
  iapply K $$ %hP

/-- The frame of `increment`: `lv` at `8`, `s3`-`s0`, `ra` at `24`-`56`. -/
abbrev incFr (x : Nat → BitVec 64) (w0 w2 : BitVec (8 * 8)) : IP :=
  iprop(ptsN (x 2 - 64) (.own 1) rwPerm 8 w0 ∗ ptsN (x 2 - 64 + 8) (.own 1) rwPerm 8 (x 11) ∗
    ptsN (x 2 - 64 + 8 + 8) (.own 1) rwPerm 8 w2 ∗ ptsN (x 2 - 64 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 19) ∗
    ptsN (x 2 - 64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
    ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))

/-- The bounds `increment` checks on the way that its final state may not imply: the code of a
postfix `x++`/`x--` before the peephole of its `emit_pop`. -/
def IncB (e : Em) (kd : BitVec 32) (i b : Nat) (pre : Bool) : Prop :=
  pre = false → kd ≠ 3#32 → kd ≠ 4#32 → (incPre e kd i b).len ≤ 65535 ∧ (incPre e kd i b).maxSp ≤ 30000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `increment` from `40001604`: prefix `++`/`--` on a local or global after `load_lv`. -/
theorem inc_C {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {kd : BitVec 32} {i b : Nat} {w0 w2 : BitVec (8 * 8)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1632 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16) (hb : b ≤ 1) (R : IncR x b v) (h1 : 1 ≤ e.sp) (k3 : kd ≠ 3#32) (k4 : kd ≠ 4#32) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1632) 196 -∗ incFr x w0 w2 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      incK0 x f fa s (lvStore (e.emitOpEffect (32 - b) 1 1) kd i) Φ -∗
      WP (AExpr.run ⟨&increment+0x50#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5, S6, S7⟩ HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : IncR x b u := by rw [← hu]; inc_tac
  have hu10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact R.2.2.1
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1584) 6 190 (by bv_omega)).1 $$ Hs
  iapply emit_op_spec (x := u) (op := 32 - b) (Ru.r0 hx0) (Ru.r3 hgp) (by rw [Ru.2.1]; bv_omega)
    (by rw [Ru.2.1]; bv_omega) (by rw [hu10]; exact hc) hal (by rw [← hu]; sl_simp; exact R.2.2.2.2.1)
    (by omega) (by rw [(cp_inc hb).1]; exact h1) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Ru.2.1, show x 2 - 64 - 1520 = x 2 - 1584 by bv_omega]; iexact Hs
  · rw [hu10]; iexact Hfs
  iintro %hp1 %x1 %hc1 Hs HW HV Hfs HE
  have R1 := incR_clob Ru hc1
  rw [show u 1 &&& 18446744073709551614#64 = &increment+0x5c#64 by rw [← hu]; sl_simp,
    show u 2 - 1520 = x 2 - 1584 by rw [Ru.2.1]; bv_omega, hu10, (cp_inc hb).1, (cp_inc hb).2.1]
  ihave Hs := slots_join (a := x 2 - 1632) (b := x 2 - 1584) 6 190 196 (by bv_omega) rfl $$ H6 Hs
  sl_step Hc
  sl_step Hc with S6
  all_goals try (rw [R1.2.1]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [R1.2.1]; bv_omega)
  sl_step Hc with S7
  all_goals try (rw [R1.2.1]; bv_omega)
  sl_step Hc with S5
  all_goals try (rw [R1.2.1]; bv_omega)
  sl_step Hc with S4
  all_goals try (rw [R1.2.1]; bv_omega)
  sl_step Hc with S3
  all_goals try (rw [R1.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have cw : Clobbers x w callerSaved := incP_fin (by rw [← hw]; (repeat (refine incP_upd ?_ (by decide))); exact R1.1)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; rw [R1.2.1]; bv_omega) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
  have hw10 : w 10 = x 10 := by rw [← hw]; sl_simp; exact R1.2.2.1
  ihave HF := incFr_slots x $$ S0 S1 S2 S3 S4 S5 S6 S7
  ihave ⟨H8, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1568) 8 188 (by bv_omega)).1 $$ Hs
  ihave Hs := slots_join (a := x 2 - 1568) (b := x 2 - 64) 188 8 196 (by bv_omega) rfl $$ Hs HF
  iapply store_lv_spec0 (x := w) (by rw [cw 0 (by decide)]; exact hx0) (by rw [cw 3 (by decide)]; exact hgp)
    (by rw [cw 2 (by decide)]; exact hsp) (by rw [cw 2 (by decide)]; omega) (by rw [hw10]; exact hc) hal
    (by rw [← hw]; sl_simp; exact hk) (by rw [← hw]; sl_simp; exact hi) hi16
    (by simp only [Em.emitOpEffect]; omega) (fun h => absurd h k3) k4 $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [cw 2 (by decide)]; iexact Hs
  · rw [hw10]; iexact Hfs
  iintro %x' %hcx Hs HW HV Hfs HE
  rw [show w 1 = x 1 by rw [← hw]; sl_simp, cw 2 (by decide), hw10]
  iapply K $$ %x' %(cw.trans hcx) [H8 Hs] HW HV Hfs HE
  iapply slots_join (a := x 2 - 1632) (b := x 2 - 1568) 8 196 204 (by bv_omega) rfl $$ H8 Hs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `increment` from `40001634`: postfix `++`/`--` on a local or global after `load_lv`. -/
theorem inc_D {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i b : Nat}
    {w0 w2 : BitVec (8 * 8)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1632 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16) (hb : b ≤ 1) (R : IncR x b v) (h1 : 1 ≤ e.sp) (k3 : kd ≠ 3#32) (k4 : kd ≠ 4#32)
    (hP : (lvStore (((e.emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1) kd i).len ≤ 65535 →
      (lvStore (((e.emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1) kd i).maxSp ≤ 30000 →
      (lvStore (((e.emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1) kd i).Inv opn ∧
      1 ≤ (lvStore (((e.emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1) kd i).sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1632) 196 -∗ incFr x w0 w2 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      (⌜(lvStore (((e.emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1) kd i).len ≤ 65535 ∧
        (lvStore (((e.emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1) kd i).maxSp ≤ 30000⌝ -∗
        incK0 x f fa s (lvStore (((e.emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect (32 - b) 1 1) kd i).emitPop Φ) -∗
      WP (AExpr.run ⟨&increment+0x80#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5, S6, S7⟩ HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  have R0 := R
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : IncR x b u := by rw [← hu]; inc_tac
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact R0.2.2.1
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1584) 6 190 (by bv_omega)).1 $$ Hs
  iapply emit_op_effect_spec (x := u) (op := 30) (pops := 1) (pushes := 1) (Ru.r0 hx0) (Ru.r3 hgp)
    (by rw [Ru.2.1]; bv_omega) (by rw [Ru.2.1]; bv_omega) (by rw [u10]; exact hc) hal
    (by rw [← hu]; sl_simp <;> (try rw [R0.r0 hx0]) <;> rfl) (by rw [← hu]; sl_simp <;> (try rw [R0.r0 hx0]) <;> rfl) (by rw [← hu]; sl_simp <;> (try rw [R0.r0 hx0]) <;> rfl)
    (by decide) (h1) (by omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Ru.2.1, show x 2 - 64 - 1520 = x 2 - 1584 by bv_omega]; iexact Hs
  · rw [u10]; iexact Hfs
  iintro %hp1 %x1 %hc1 Hs HW HV Hfs HE
  have R1 := incR_clob Ru hc1
  rw [show u 1 &&& 18446744073709551614#64 = &increment+0x94#64 by rw [← hu]; sl_simp,
    show u 2 - 1520 = x 2 - 1584 by rw [Ru.2.1]; bv_omega, u10]
  ihave Hs := slots_join (a := x 2 - 1632) (b := x 2 - 1584) 6 190 196 (by bv_omega) rfl $$ H6 Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have Ry : IncR x b y := by rw [← hy]; inc_tac
  have y10 : y 10 = x 10 := by rw [← hy]; sl_simp; exact R1.2.2.1
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1584) 6 190 (by bv_omega)).1 $$ Hs
  iapply emit_op_effect_spec (x := y) (op := 2) (pops := 1) (pushes := 2) (Ry.r0 hx0) (Ry.r3 hgp)
    (by rw [Ry.2.1]; bv_omega) (by rw [Ry.2.1]; bv_omega) (by rw [y10]; exact hc) hal
    (by rw [← hy]; sl_simp <;> (try rw [R1.r0 hx0]) <;> rfl) (by rw [← hy]; sl_simp <;> (try rw [R1.r0 hx0]) <;> rfl) (by rw [← hy]; sl_simp <;> (try rw [R1.r0 hx0]) <;> rfl)
    (by decide) (by simp only [Em.emitOpEffect]; omega) (by omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Ry.2.1, show x 2 - 64 - 1520 = x 2 - 1584 by bv_omega]; iexact Hs
  · rw [y10]; iexact Hfs
  iintro %hp2 %x2 %hc2 Hs HW HV Hfs HE
  have R2 := incR_clob Ry hc2
  rw [show y 1 &&& 18446744073709551614#64 = &increment+0xa8#64 by rw [← hy]; sl_simp,
    show y 2 - 1520 = x 2 - 1584 by rw [Ry.2.1]; bv_omega, y10]
  ihave Hs := slots_join (a := x 2 - 1632) (b := x 2 - 1584) 6 190 196 (by bv_omega) rfl $$ H6 Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have Rz : IncR x b z := by rw [← hz]; inc_tac
  have z10 : z 10 = x 10 := by rw [← hz]; sl_simp; exact R2.2.2.1
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1584) 6 190 (by bv_omega)).1 $$ Hs
  iapply emit_op_spec (x := z) (op := 32 - b) (Rz.r0 hx0) (Rz.r3 hgp) (by rw [Rz.2.1]; bv_omega)
    (by rw [Rz.2.1]; bv_omega) (by rw [z10]; exact hc) hal (by rw [← hz]; sl_simp; exact R2.2.2.2.2.1)
    (by omega) (by rw [(cp_inc hb).1]; simp only [Em.emitOpEffect]; omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Rz.2.1, show x 2 - 64 - 1520 = x 2 - 1584 by bv_omega]; iexact Hs
  · rw [z10]; iexact Hfs
  iintro %hp3 %x3 %hc3 Hs HW HV Hfs HE
  have R3 := incR_clob Rz hc3
  rw [show z 1 &&& 18446744073709551614#64 = &increment+0xb4#64 by rw [← hz]; sl_simp,
    show z 2 - 1520 = x 2 - 1584 by rw [Rz.2.1]; bv_omega, z10, (cp_inc hb).1, (cp_inc hb).2.1]
  ihave Hs := slots_join (a := x 2 - 1632) (b := x 2 - 1584) 6 190 196 (by bv_omega) rfl $$ H6 Hs
  sl_step Hc with S1
  all_goals try (rw [R3.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v4 hv4
  have Rv4 : IncR x b v4 := by rw [← hv4]; inc_tac
  have v410 : v4 10 = x 10 := by rw [← hv4]; sl_simp; exact R3.2.2.1
  iapply store_lv_spec0 (x := v4) (Rv4.r0 hx0) (Rv4.r3 hgp) (by rw [Rv4.2.1]; bv_omega) (by rw [Rv4.2.1]; bv_omega)
    (by rw [v410]; exact hc) hal (by rw [← hv4]; sl_simp; exact hk) (by rw [← hv4]; sl_simp; exact hi) hi16
    (by simp only [Em.emitOpEffect]; omega) (fun h => absurd h k3) k4 $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Rv4.2.1, show x 2 - 64 - 1568 = x 2 - 1632 by bv_omega]; iexact Hs
  · rw [v410]; iexact Hfs
  iintro %x4 %hc4 Hs HW HV Hfs HE
  have R4 := incR_clob Rv4 hc4
  rw [show v4 1 &&& 18446744073709551614#64 = &increment+0xc0#64 by rw [← hv4]; sl_simp,
    show v4 2 - 1568 = x 2 - 1632 by rw [Rv4.2.1]; bv_omega, v410]
  sl_step Hc
  sl_step Hc with S6
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc with S7
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc with S5
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc with S4
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc with S3
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have cw : Clobbers x w callerSaved := incP_fin (by rw [← hw]; (repeat (refine incP_upd ?_ (by decide))); exact R4.1)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; rw [R4.2.1]; bv_omega) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
  have hw10 : w 10 = x 10 := by rw [← hw]; sl_simp; exact R4.2.2.1
  ihave ⟨%hok, HE⟩ := emAt_ok $$ HE
  obtain ⟨hI', hs1⟩ := hP hok.1 hok.2
  ihave HF := incFr_slots x $$ S0 S1 S2 S3 S4 S5 S6 S7
  ihave ⟨H14, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1520) 14 182 (by bv_omega)).1 $$ Hs
  ihave Hs := slots_join (a := x 2 - 1520) (b := x 2 - 64) 182 8 190 (by bv_omega) rfl $$ Hs HF
  iapply emit_pop_spec (x := w) (by rw [cw 0 (by decide)]; exact hx0) (by rw [cw 3 (by decide)]; exact hgp)
    (by rw [cw 2 (by decide)]; exact hsp) (by rw [cw 2 (by decide)]; omega) (by rw [hw10]; exact hc) hal
    hI' hs1 $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [cw 2 (by decide)]; iexact Hs
  · rw [hw10]; iexact Hfs
  iintro %x' %hcx Hs HW HV Hfs HE
  rw [show w 1 = x 1 by rw [← hw]; sl_simp, cw 2 (by decide), hw10]
  iapply K $$ %hok %x' %(cw.trans hcx) [H14 Hs] HW HV Hfs HE
  iapply slots_join (a := x 2 - 1632) (b := x 2 - 1520) 14 190 204 (by bv_omega) rfl $$ H14 Hs

omit G HG in
theorem inc_tail {b : Nat} (hb : b ≤ 1) : BitVec.ofNat 64 b + 31#64 = BitVec.ofNat 64 (31 + b) := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `increment` from `40001818`: `++`/`--` on an element. -/
theorem inc_B {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {i b : Nat} {pre : Bool}
    {w0 w2 : BitVec (8 * 8)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1632 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = 3#32) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16) (hb : b ≤ 1) (h13 : x 13 = if pre then 1#64 else 0#64) (R : IncR x b v)
    (hv10 : v 10 = x 10) (h2 : 2 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1632) 196 -∗ incFr x w0 w2 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      incK0 x f fa s (if pre then lvStore ((lvLoad (e.emitOpEffect 3 2 4) 3#32 i).emitOpEffect (32 - b) 1 1) 3#32 i
        else (lvStore ((lvLoad (e.emitOpEffect 3 2 4) 3#32 i).emitOpEffect (32 - b) 1 1) 3#32 i).emitOpEffect
          (31 + b) 1 1) Φ -∗
      WP (AExpr.run ⟨&increment+0xe0#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ HV Hs ⟨S0, S1, S2, S3, S4, S5, S6, S7⟩ HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  have L3 : ∀ e : Em, lvLoad e 3#32 i = e.emitOpEffect 39 2 1 := fun e => by simp [lvLoad]; rfl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : IncR x b u := by rw [← hu]; inc_tac
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact hv10
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1584) 6 190 (by bv_omega)).1 $$ Hs
  iapply emit_op_effect_spec (x := u) (op := 3) (pops := 2) (pushes := 4) (Ru.r0 hx0) (Ru.r3 hgp)
    (by rw [Ru.2.1]; bv_omega) (by rw [Ru.2.1]; bv_omega) (by rw [u10]; exact hc) hal
    (by rw [← hu]; sl_simp <;> (try rw [R.r0 hx0]) <;> rfl) (by rw [← hu]; sl_simp <;> (try rw [R.r0 hx0]) <;> rfl)
    (by rw [← hu]; sl_simp <;> (try rw [R.r0 hx0]) <;> rfl)
    (by decide) h2 (by omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Ru.2.1, show x 2 - 64 - 1520 = x 2 - 1584 by bv_omega]; iexact Hs
  · rw [u10]; iexact Hfs
  iintro %hp1 %x1 %hc1 Hs HW HV Hfs HE
  have R1 := incR_clob Ru hc1
  rw [show u 1 &&& 18446744073709551614#64 = &increment+0xf0#64 by rw [← hu]; sl_simp,
    show u 2 - 1520 = x 2 - 1584 by rw [Ru.2.1]; bv_omega, u10]
  ihave Hs := slots_join (a := x 2 - 1632) (b := x 2 - 1584) 6 190 196 (by bv_omega) rfl $$ H6 Hs
  sl_step Hc with S1
  all_goals try (rw [R1.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v2 hv2
  have Rv2 : IncR x b v2 := by rw [← hv2]; inc_tac
  have v210 : v2 10 = x 10 := by rw [← hv2]; sl_simp; exact R1.2.2.1
  iapply load_lv_spec0 (x := v2) (kd := 3#32) (Rv2.r0 hx0) (Rv2.r3 hgp) (by rw [Rv2.2.1]; bv_omega) (by rw [Rv2.2.1]; bv_omega)
    (by rw [v210]; exact hc) hal (by rw [← hv2]; sl_simp <;> exact hk) (by rw [← hv2]; sl_simp; exact hi) hi16
    (fun _ => by simp only [Em.emitOpEffect]; omega) (by decide) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Rv2.2.1, show x 2 - 64 - 1568 = x 2 - 1632 by bv_omega]; iexact Hs
  · rw [v210]; iexact Hfs
  iintro %x2 %hc2 Hs HW HV Hfs HE
  have R2 := incR_clob Rv2 hc2
  rw [show v2 1 &&& 18446744073709551614#64 = &increment+0xfc#64 by rw [← hv2]; sl_simp,
    show v2 2 - 1568 = x 2 - 1632 by rw [Rv2.2.1]; bv_omega, v210]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have Rz : IncR x b z := by rw [← hz]; inc_tac
  have z10 : z 10 = x 10 := by rw [← hz]; sl_simp; exact R2.2.2.1
  ihave ⟨H6, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1584) 6 190 (by bv_omega)).1 $$ Hs
  iapply emit_op_spec (x := z) (op := 32 - b) (Rz.r0 hx0) (Rz.r3 hgp) (by rw [Rz.2.1]; bv_omega)
    (by rw [Rz.2.1]; bv_omega) (by rw [z10]; exact hc) hal (by rw [← hz]; sl_simp; exact R2.2.2.2.2.1)
    (by omega) (by rw [(cp_inc hb).1, L3]; simp only [Em.emitOpEffect]; omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Rz.2.1, show x 2 - 64 - 1520 = x 2 - 1584 by bv_omega]; iexact Hs
  · rw [z10]; iexact Hfs
  iintro %hp3 %x3 %hc3 Hs HW HV Hfs HE
  have R3 := incR_clob Rz hc3
  rw [show z 1 &&& 18446744073709551614#64 = &increment+0x108#64 by rw [← hz]; sl_simp,
    show z 2 - 1520 = x 2 - 1584 by rw [Rz.2.1]; bv_omega, z10, (cp_inc hb).1, (cp_inc hb).2.1]
  ihave Hs := slots_join (a := x 2 - 1632) (b := x 2 - 1584) 6 190 196 (by bv_omega) rfl $$ H6 Hs
  sl_step Hc with S1
  all_goals try (rw [R3.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v4 hv4
  have Rv4 : IncR x b v4 := by rw [← hv4]; inc_tac
  have v410 : v4 10 = x 10 := by rw [← hv4]; sl_simp; exact R3.2.2.1
  iapply store_lv_spec0 (x := v4) (kd := 3#32) (Rv4.r0 hx0) (Rv4.r3 hgp) (by rw [Rv4.2.1]; bv_omega) (by rw [Rv4.2.1]; bv_omega)
    (by rw [v410]; exact hc) hal (by rw [← hv4]; sl_simp <;> exact hk) (by rw [← hv4]; sl_simp; exact hi) hi16
    (by rw [L3]; simp only [Em.emitOpEffect]; omega) (fun _ => by rw [L3]; simp only [Em.emitOpEffect]; omega)
    (by decide) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Rv4.2.1, show x 2 - 64 - 1568 = x 2 - 1632 by bv_omega]; iexact Hs
  · rw [v410]; iexact Hfs
  iintro %x4 %hc4 Hs HW HV Hfs HE
  have R4 := incR_clob Rv4 hc4
  rw [show v4 1 &&& 18446744073709551614#64 = &increment+0x114#64 by rw [← hv4]; sl_simp,
    show v4 2 - 1568 = x 2 - 1632 by rw [Rv4.2.1]; bv_omega, v410]
  have S3e : ∀ e : Em, lvStore e 3#32 i = e.emitOpEffect 40 3 1 := fun e => by simp [lvStore]; rfl
  sl_step Hc
  sl_cases hpre
  · have hp : pre = true := by
      rw [R4.2.2.2.1, R4.r0 hx0, h13] at hpre; cases pre <;> simp_all
    subst hp
    rw [if_pos rfl]
    sl_step Hc with S7
    all_goals try (rw [R4.2.1]; bv_omega)
    sl_step Hc with S6
    all_goals try (rw [R4.2.1]; bv_omega)
    sl_step Hc with S5
    all_goals try (rw [R4.2.1]; bv_omega)
    sl_step Hc with S4
    all_goals try (rw [R4.2.1]; bv_omega)
    sl_step Hc with S3
    all_goals try (rw [R4.2.1]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have cw : Clobbers x w callerSaved := incP_fin (by rw [← hw]; (repeat (refine incP_upd ?_ (by decide))); exact R4.1)
      (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; rw [R4.2.1]; bv_omega) (by rw [← hw]; sl_simp)
      (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
    ihave HF := incFr_slots x $$ S0 S1 S2 S3 S4 S5 S6 S7
    iapply K $$ %w %cw [Hs HF] HW HV Hfs HE
    iapply slots_join (a := x 2 - 1632) (b := x 2 - 64) 196 8 204 (by bv_omega) rfl $$ Hs HF
  have hp : pre = false := by
    rw [R4.2.2.2.1, R4.r0 hx0, h13] at hpre; cases pre <;> simp_all
  subst hp
  rw [if_neg Bool.false_ne_true]
  sl_step Hc
  sl_step Hc with S6
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc with S7
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc with S5
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc with S4
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc with S3
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have cw : Clobbers x w callerSaved := incP_fin (by rw [← hw]; (repeat (refine incP_upd ?_ (by decide))); exact R4.1)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; rw [R4.2.1]; bv_omega) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
  have hw10 : w 10 = x 10 := by rw [← hw]; sl_simp; exact R4.2.2.1
  ihave HF := incFr_slots x $$ S0 S1 S2 S3 S4 S5 S6 S7
  ihave ⟨H14, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1520) 14 182 (by bv_omega)).1 $$ Hs
  ihave Hs := slots_join (a := x 2 - 1520) (b := x 2 - 64) 182 8 190 (by bv_omega) rfl $$ Hs HF
  iapply emit_op_spec (x := w) (op := 31 + b) (by rw [cw 0 (by decide)]; exact hx0) (by rw [cw 3 (by decide)]; exact hgp)
    (by rw [cw 2 (by decide)]; exact hsp) (by rw [cw 2 (by decide)]; omega) (by rw [hw10]; exact hc) hal
    (by rw [← hw]; sl_simp; rw [R4.2.2.2.2.2]; exact inc_tail hb) (by omega)
    (by rw [(cp_inc hb).2.2.1, S3e, L3]; simp only [Em.emitOpEffect]; omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [cw 2 (by decide)]; iexact Hs
  · rw [hw10]; iexact Hfs
  iintro %hp5 %x' %hcx Hs HW HV Hfs HE
  rw [show w 1 = x 1 by rw [← hw]; sl_simp, cw 2 (by decide), hw10, (cp_inc hb).2.2.1, (cp_inc hb).2.2.2]
  iapply K $$ %x' %(cw.trans hcx) [H14 Hs] HW HV Hfs HE
  iapply slots_join (a := x 2 - 1632) (b := x 2 - 1520) 14 190 204 (by bv_omega) rfl $$ H14 Hs


omit G HG in
theorem lvLoad4_sp (e : Em) (i : Nat) (h : 1 ≤ e.sp) : (lvLoad e 4#32 i).sp = e.sp := by
  unfold lvLoad; repeat' split
  all_goals simp_all [Em.emitOpEffect, emitIns_sp]
  all_goals omega

omit G HG in
theorem eOE_sp (e : Em) (op po pu : Nat) : (e.emitOpEffect op po pu).sp = e.sp - po + pu := by
  simp [Em.emitOpEffect]

theorem lvPN_4 {i : Nat} : lvPN 4#32 i ⊢ propName i := by
  unfold lvPN; iintro (%h | H)
  · exact absurd rfl h
  · iexact H

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `increment` from `400019fc`: `++`/`--` on a property. -/
theorem inc_P {x v f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {i b : Nat} {pre : Bool}
    {w0 w2 : BitVec (8 * 8)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1648 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = 4#32) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16) (hb : b ≤ 1) (h13 : x 13 = if pre then 1#64 else 0#64) (R : IncR x b v)
    (hv10 : v 10 = x 10) (h1 : 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ propName i -∗ cpVarsF fa -∗ slots (x 2 - 1648) 198 -∗ incFr x w0 w2 -∗
      rtWorld -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗
      incK x f fa s (if pre then lvStore ((lvLoad (e.emitOpEffect 2 1 2) 4#32 i).emitOpEffect (32 - b) 1 1) 4#32 i
        else (lvStore ((lvLoad (e.emitOpEffect 2 1 2) 4#32 i).emitOpEffect (32 - b) 1 1) 4#32 i).emitOpEffect
          (31 + b) 1 1) Φ -∗
      WP (AExpr.run ⟨&increment+0x13c#64, v, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hnm HV Hs ⟨S0, S1, S2, S3, S4, S5, S6, S7⟩ HW Hfs HE Hcs K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  have L4 : (lvLoad (e.emitOpEffect 2 1 2) 4#32 i).sp = e.sp + 1 := by
    rw [lvLoad4_sp _ _ (by rw [eOE_sp]; omega), eOE_sp]; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have Ru : IncR x b u := by rw [← hu]; inc_tac
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp; exact hv10
  ihave ⟨H8, Hs⟩ := (slots_split (a := x 2 - 1648) (b := x 2 - 1584) 8 190 (by bv_omega)).1 $$ Hs
  iapply emit_op_effect_spec (x := u) (op := 2) (pops := 1) (pushes := 2) (Ru.r0 hx0) (Ru.r3 hgp)
    (by rw [Ru.2.1]; bv_omega) (by rw [Ru.2.1]; bv_omega) (by rw [u10]; exact hc) hal
    (by rw [← hu]; sl_simp <;> (try rw [R.r0 hx0]) <;> rfl) (by rw [← hu]; sl_simp <;> (try rw [R.r0 hx0]) <;> rfl)
    (by rw [← hu]; sl_simp <;> (try rw [R.r0 hx0]) <;> rfl)
    (by decide) h1 (by omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Ru.2.1, show x 2 - 64 - 1520 = x 2 - 1584 by bv_omega]; iexact Hs
  · rw [u10]; iexact Hfs
  iintro %hp1 %x1 %hc1 Hs HW HV Hfs HE
  have R1 := incR_clob Ru hc1
  rw [show u 1 &&& 18446744073709551614#64 = &increment+0x14c#64 by rw [← hu]; sl_simp,
    show u 2 - 1520 = x 2 - 1584 by rw [Ru.2.1]; bv_omega, u10]
  ihave Hs := slots_join (a := x 2 - 1648) (b := x 2 - 1584) 8 190 198 (by bv_omega) rfl $$ H8 Hs
  ihave Hcs := lvCs_mono (e := e) (e' := e.emitOpEffect 2 1 2) (by simp [Em.emitOpEffect])
    (by simp [Em.emitOpEffect]) $$ Hcs
  sl_step Hc with S1
  all_goals try (rw [R1.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v2 hv2
  have Rv2 : IncR x b v2 := by rw [← hv2]; inc_tac
  have v210 : v2 10 = x 10 := by rw [← hv2]; sl_simp; exact R1.2.2.1
  iapply load_lv_prop (x := v2) (Rv2.r0 hx0) (Rv2.r3 hgp) (by rw [Rv2.2.1]; bv_omega) (by rw [Rv2.2.1]; bv_omega)
    (by rw [v210]; exact hc) hal (by rw [← hv2]; sl_simp <;> exact hk) (by rw [← hv2]; sl_simp; exact hi) hi16
    (by simp only [Em.emitOpEffect]; omega) $$ HC HΦ Hnm HV [Hs] HW [Hfs] HE Hcs
  · rw [Rv2.2.1, show x 2 - 64 - 1584 = x 2 - 1648 by bv_omega]; iexact Hs
  · rw [v210]; iexact Hfs
  iintro %x2 %hc2 Hs HW HV Hfs HE Hcs
  have R2 := incR_clob Rv2 hc2
  rw [show v2 1 &&& 18446744073709551614#64 = &increment+0x158#64 by rw [← hv2]; sl_simp,
    show v2 2 - 1584 = x 2 - 1648 by rw [Rv2.2.1]; bv_omega, v210]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have Rz : IncR x b z := by rw [← hz]; inc_tac
  have z10 : z 10 = x 10 := by rw [← hz]; sl_simp; exact R2.2.2.1
  ihave ⟨H8, Hs⟩ := (slots_split (a := x 2 - 1648) (b := x 2 - 1584) 8 190 (by bv_omega)).1 $$ Hs
  iapply emit_op_spec (x := z) (op := 32 - b) (Rz.r0 hx0) (Rz.r3 hgp) (by rw [Rz.2.1]; bv_omega)
    (by rw [Rz.2.1]; bv_omega) (by rw [z10]; exact hc) hal (by rw [← hz]; sl_simp; exact R2.2.2.2.2.1)
    (by omega) (by rw [(cp_inc hb).1, L4]; omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Rz.2.1, show x 2 - 64 - 1520 = x 2 - 1584 by bv_omega]; iexact Hs
  · rw [z10]; iexact Hfs
  iintro %hp3 %x3 %hc3 Hs HW HV Hfs HE
  have R3 := incR_clob Rz hc3
  rw [show z 1 &&& 18446744073709551614#64 = &increment+0x108#64 by rw [← hz]; sl_simp,
    show z 2 - 1520 = x 2 - 1584 by rw [Rz.2.1]; bv_omega, z10, (cp_inc hb).1, (cp_inc hb).2.1]
  ihave Hs := slots_join (a := x 2 - 1648) (b := x 2 - 1584) 8 190 198 (by bv_omega) rfl $$ H8 Hs
  ihave Hcs := lvCs_mono (e := lvLoad (e.emitOpEffect 2 1 2) 4#32 i)
    (e' := (lvLoad (e.emitOpEffect 2 1 2) 4#32 i).emitOpEffect (32 - b) 1 1) (by simp [Em.emitOpEffect])
    (by simp [Em.emitOpEffect]) $$ Hcs
  sl_step Hc with S1
  all_goals try (rw [R3.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v4 hv4
  have Rv4 : IncR x b v4 := by rw [← hv4]; inc_tac
  have v410 : v4 10 = x 10 := by rw [← hv4]; sl_simp; exact R3.2.2.1
  iapply store_lv_prop (x := v4) (Rv4.r0 hx0) (Rv4.r3 hgp) (by rw [Rv4.2.1]; bv_omega) (by rw [Rv4.2.1]; bv_omega)
    (by rw [v410]; exact hc) hal (by rw [← hv4]; sl_simp <;> exact hk) (by rw [← hv4]; sl_simp; exact hi) hi16
    (by rw [eOE_sp, L4]; omega)
    $$ HC HΦ Hnm HV [Hs] HW [Hfs] HE Hcs
  · rw [Rv4.2.1, show x 2 - 64 - 1584 = x 2 - 1648 by bv_omega]; iexact Hs
  · rw [v410]; iexact Hfs
  iintro %x4 %hc4 Hs HW HV Hfs HE Hcs
  have R4 := incR_clob Rv4 hc4
  rw [show v4 1 &&& 18446744073709551614#64 = &increment+0x114#64 by rw [← hv4]; sl_simp,
    show v4 2 - 1584 = x 2 - 1648 by rw [Rv4.2.1]; bv_omega, v410]
  sl_step Hc
  sl_cases hpre
  · have hp : pre = true := by
      rw [R4.2.2.2.1, R4.r0 hx0, h13] at hpre; cases pre <;> simp_all
    subst hp
    rw [if_pos rfl]
    sl_step Hc with S7
    all_goals try (rw [R4.2.1]; bv_omega)
    sl_step Hc with S6
    all_goals try (rw [R4.2.1]; bv_omega)
    sl_step Hc with S5
    all_goals try (rw [R4.2.1]; bv_omega)
    sl_step Hc with S4
    all_goals try (rw [R4.2.1]; bv_omega)
    sl_step Hc with S3
    all_goals try (rw [R4.2.1]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs w hw
    have cw : Clobbers x w callerSaved := incP_fin (by rw [← hw]; (repeat (refine incP_upd ?_ (by decide))); exact R4.1)
      (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; rw [R4.2.1]; bv_omega) (by rw [← hw]; sl_simp)
      (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
    ihave HF := incFr_slots x $$ S0 S1 S2 S3 S4 S5 S6 S7
    iapply K $$ %w %cw [Hs HF] HW HV Hfs HE Hcs
    iapply slots_join (a := x 2 - 1648) (b := x 2 - 64) 198 8 206 (by bv_omega) rfl $$ Hs HF
  have hp : pre = false := by
    rw [R4.2.2.2.1, R4.r0 hx0, h13] at hpre; cases pre <;> simp_all
  subst hp
  rw [if_neg Bool.false_ne_true]
  sl_step Hc
  sl_step Hc with S6
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc with S7
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc with S5
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc with S4
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc with S3
  all_goals try (rw [R4.2.1]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have cw : Clobbers x w callerSaved := incP_fin (by rw [← hw]; (repeat (refine incP_upd ?_ (by decide))); exact R4.1)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp; rw [R4.2.1]; bv_omega) (by rw [← hw]; sl_simp)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp)
  have hw10 : w 10 = x 10 := by rw [← hw]; sl_simp; exact R4.2.2.1
  ihave HF := incFr_slots x $$ S0 S1 S2 S3 S4 S5 S6 S7
  ihave ⟨H16, Hs⟩ := (slots_split (a := x 2 - 1648) (b := x 2 - 1520) 16 182 (by bv_omega)).1 $$ Hs
  ihave Hs := slots_join (a := x 2 - 1520) (b := x 2 - 64) 182 8 190 (by bv_omega) rfl $$ Hs HF
  have S4e : ∀ e : Em, (lvStore e 4#32 i).sp = e.sp - 2 + 1 := fun e => by simp [lvStore, emitIns_sp]
  iapply emit_op_spec (x := w) (op := 31 + b) (by rw [cw 0 (by decide)]; exact hx0) (by rw [cw 3 (by decide)]; exact hgp)
    (by rw [cw 2 (by decide)]; exact hsp) (by rw [cw 2 (by decide)]; omega) (by rw [hw10]; exact hc) hal
    (by rw [← hw]; sl_simp; rw [R4.2.2.2.2.2]; exact inc_tail hb) (by omega)
    (by rw [(cp_inc hb).2.2.1, S4e, eOE_sp, L4]; omega) $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [cw 2 (by decide)]; iexact Hs
  · rw [hw10]; iexact Hfs
  iintro %hp5 %x' %hcx Hs HW HV Hfs HE
  rw [show w 1 = x 1 by rw [← hw]; sl_simp, cw 2 (by decide), hw10, (cp_inc hb).2.2.1, (cp_inc hb).2.2.2]
  ihave Hcs := lvCs_mono (e' := (lvStore ((lvLoad (e.emitOpEffect 2 1 2) 4#32 i).emitOpEffect (32 - b) 1 1) 4#32 i).emitOpEffect
    (31 + b) 1 1) (by simp [Em.emitOpEffect]) (by simp [Em.emitOpEffect]) $$ Hcs
  iapply K $$ %x' %(cw.trans hcx) [H16 Hs] HW HV Hfs HE Hcs
  iapply slots_join (a := x 2 - 1648) (b := x 2 - 1520) 16 190 206 (by bv_omega) rfl $$ H16 Hs

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `increment(c, lv, inc, prefix)` (`400015bc`), with `lv` of kind `kd` and index `i` in `a1`,
`inc = b` and `prefix = pre`. -/
theorem increment_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i b : Nat}
    {pre : Bool}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1648 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16) (hk4 : kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32 ∨ kd = 4#32)
    (hb : b ≤ 1) (h12 : x 12 = BitVec.ofNat 64 b) (h13 : x 13 = if pre then 1#64 else 0#64)
    (hI : e.Inv opn) (hl : kd = 1#32 → i < e.nlocals) (hg : kd = 2#32 → i < 4096)
    (h3 : kd = 3#32 → 2 ≤ e.sp) (h4 : kd = 4#32 → 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗ slots (x 2 - 1648) 206 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗
      (⌜kd ≠ 0#32⌝ -∗ ⌜IncB e kd i b pre⌝ -∗ incK x f fa s (incr e kd i b pre) Φ) -∗
      WP (AExpr.run ⟨&increment#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #HPN HV Hs HW Hfs HE Hcs K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨H2, Hs⟩ := (slots_split (a := x 2 - 1648) (b := x 2 - 1632) 2 204 (by bv_omega)).1 $$ Hs
  have hsl' : 1632 ≤ (x 2).toNat := by omega
  ihave ⟨Hs, H8⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 64) 196 8 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H8⟩ := slots_succ.1 $$ H8
  ihave ⟨⟨%w1, S1⟩, H8⟩ := slots_succ.1 $$ H8
  ihave ⟨⟨%w2, S2⟩, H8⟩ := slots_succ.1 $$ H8
  ihave ⟨⟨%w3, S3⟩, H8⟩ := slots_succ.1 $$ H8
  ihave ⟨⟨%w4, S4⟩, H8⟩ := slots_succ.1 $$ H8
  ihave ⟨⟨%w5, S5⟩, H8⟩ := slots_succ.1 $$ H8
  ihave ⟨⟨%w6, S6⟩, H8⟩ := slots_succ.1 $$ H8
  ihave ⟨⟨%w7, S7⟩, -⟩ := slots_succ.1 $$ H8
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hb0
  · have k0 : kd = 0#32 := by rw [← hk]; bv_decide
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    ihave ⟨H16, Hs⟩ := (slots_split (a := x 2 - 1632) (b := x 2 - 1504) 16 180 (by bv_omega)).1 $$ Hs
    iapply syntax_error_lit (x := y) (pm := pm) (fa := fa) (fn := fn) 416 (cMsg "invalid increment operand")
      (by rw [← hy]; sl_simp; try exact hx0) (by rw [← hy]; sl_simp; exact hgp)
      (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) $$ HC HV [Hs] HW HΦ
    rw [← hy]; sl_simp; rw [show x 2 + 18446744073709551552#64 - 1440 = x 2 - 1504 by bv_omega]; iexact Hs
  have k0 : kd ≠ 0#32 := by rw [← hk]; bv_decide
  ihave K := K $$ %k0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hb3
  · have k3 : kd = 3#32 := by rw [← hk]; bv_decide
    sl_regs u hu
    have R : IncR x b u := by
      rw [← hu]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · repeat (refine incP_upd ?_ (by decide))
        exact fun _ _ _ _ _ _ _ _ => rfl
      all_goals sl_simp
      all_goals first | bv_omega | rw [h12]; first | exact inc_s2 hb | exact inc_s3 hb
    have u10 : u 10 = x 10 := by rw [← hu]; sl_simp
    have h2 := h3 k3
    subst k3
    ihave K := K $$ %(fun _ h => absurd rfl h)
    ihave K := incK_incK0 hsl (incr_nc ..) (incr_ni (by decide)) $$ H2 Hcs K
    rw [show incr e 3#32 i b pre = _ from if_pos rfl]
    iapply inc_B (v := u) (w0 := w0) (w2 := w2) hx0 hgp hsp hsl' hc hal hk hi hi16 hb h13 R u10 h2
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5 S6 S7] HW Hfs HE K
    simp only [incFr]; iframe
  have k3 : kd ≠ 3#32 := by rw [← hk]; bv_decide
  sl_step Hc
  sl_step Hc
  sl_cases hb4
  · have k4 : kd = 4#32 := by rw [← hk]; bv_decide
    sl_regs u hu
    have R : IncR x b u := by
      rw [← hu]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · repeat (refine incP_upd ?_ (by decide))
        exact fun _ _ _ _ _ _ _ _ => rfl
      all_goals sl_simp
      all_goals first | bv_omega | rw [h12]; first | exact inc_s2 hb | exact inc_s3 hb
    have u10 : u 10 = x 10 := by rw [← hu]; sl_simp
    have h1 := h4 k4
    subst k4
    ihave #Hnm := lvPN_4 $$ HPN
    ihave K := K $$ %(fun _ _ h => absurd rfl h)
    rw [show incr e 4#32 i b pre = (if pre then lvStore ((lvLoad (e.emitOpEffect 2 1 2) 4#32 i).emitOpEffect (32 - b) 1 1) 4#32 i
        else (lvStore ((lvLoad (e.emitOpEffect 2 1 2) 4#32 i).emitOpEffect (32 - b) 1 1) 4#32 i).emitOpEffect
          (31 + b) 1 1) from by unfold incr; rw [if_neg (by decide), if_pos rfl]]
    ihave Hs := (slots_split (a := x 2 - 1648) (b := x 2 - 1632) 2 196 (by bv_omega)).2 $$ [H2 Hs]
    · iframe
    iapply inc_P (v := u) (w0 := w0) (w2 := w2) hx0 hgp hsp hsl hc hal hk hi hi16 hb h13 R u10 h1
      $$ HC HΦ Hnm HV Hs [S0 S1 S2 S3 S4 S5 S6 S7] HW Hfs HE Hcs K
    simp only [incFr]; iframe
  have k4 : kd ≠ 4#32 := by rw [← hk]; bv_decide
  ihave K := incK_incK0P hsl (incr_nc ..) (incr_ni k4) $$ H2 Hcs K
  sl_regs u hu
  have R : IncR x b u := by
    rw [← hu]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · repeat (refine incP_upd ?_ (by decide))
      exact fun _ _ _ _ _ _ _ _ => rfl
    all_goals sl_simp
    all_goals first | bv_omega | rw [h12]; first | exact inc_s2 hb | exact inc_s3 hb
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp
  have u11 : u 11 = x 11 := by rw [← hu]; sl_simp
  sl_step Hc
  sl_regs v hv
  have Rv : IncR x b v := by rw [← hv]; inc_tac
  have v10 : v 10 = x 10 := by rw [← hv]; sl_simp; try exact u10
  have v11 : v 11 = x 11 := by rw [← hv]; sl_simp; try exact u11
  iapply load_lv_spec0 (x := v) (Rv.r0 hx0) (Rv.r3 hgp) (by rw [Rv.2.1]; bv_omega) (by rw [Rv.2.1]; bv_omega)
    (by rw [v10]; exact hc) hal (by rw [v11]; exact hk)
    (by rw [v11]; exact hi) hi16 (fun h => absurd h k3) k4 $$ HC HΦ HV [Hs] HW [Hfs] HE
  · rw [Rv.2.1, show x 2 - 64 - 1568 = x 2 - 1632 by bv_omega]; iexact Hs
  · rw [v10]; iexact Hfs
  iintro %x1 %hc1 Hs HW HV Hfs HE
  have R1 := incR_clob Rv hc1
  rw [show v 1 &&& 18446744073709551614#64 = &increment+0x4c#64 by rw [← hv]; sl_simp,
    show v 2 - 1568 = x 2 - 1632 by rw [Rv.2.1]; bv_omega, v10]
  have k12 : kd = 1#32 ∨ kd = 2#32 := by
    rcases hk4 with h | h | h | h | h
    · exact absurd h k0
    · exact .inl h
    · exact .inr h
    · exact absurd h k3
    · exact absurd h k4
  have h1 : 1 ≤ (lvLoad e kd i).sp := by
    rcases k12 with h | h <;> simp [lvLoad, h, emitIns_sp]
  sl_step Hc
  sl_cases hpre
  · have hp : pre = false := by
      rw [R1.2.2.2.1, R1.r0 hx0, h13] at hpre; cases pre <;> simp_all
    subst hp
    rw [show incr e kd i b false = (lvStore ((((lvLoad e kd i).emitOpEffect 30 1 1).emitOpEffect 2 1 2).emitOpEffect
      (32 - b) 1 1) kd i).emitPop by simp [incr, k3, k4, incPre]]
    iapply inc_D (v := x1) (w0 := w0) (w2 := w2) (opn := opn) hx0 hgp hsp hsl' hc hal hk hi hi16 hb R1 h1 k3 k4
      (fun hL hm => incPre_inv hI hb hi16 k12 hl hg hL hm)
      $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5 S6 S7] HW Hfs HE [K]
    · simp only [incFr]; iframe
    iintro %hB
    iapply K $$ %(fun _ _ _ => hB)
  have hp : pre = true := by
    rw [R1.2.2.2.1, R1.r0 hx0, h13] at hpre; cases pre <;> simp_all
  subst hp
  ihave K := K $$ %(fun h => absurd h (by decide))
  rw [show incr e kd i b true = lvStore ((lvLoad e kd i).emitOpEffect (32 - b) 1 1) kd i by simp [incr, k3, k4]]
  iapply inc_C (v := x1) (w0 := w0) (w2 := w2) hx0 hgp hsp hsl' hc hal hk hi hi16 hb R1 h1 k3 k4
    $$ HC HΦ HV Hs [S0 S1 S2 S3 S4 S5 S6 S7] HW Hfs HE K
  simp only [incFr]; iframe


end JuicySteak.Sep
