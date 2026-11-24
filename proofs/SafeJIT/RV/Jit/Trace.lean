import SafeJIT.RV.Jit.Frame

/-! # Trajectory of the JIT compiler

Exact (`exec`-level) descriptions of what the main loop does to the state: which `pcMap` entries
each step writes, and that the code buffer only grows. -/

set_option mvcgen.warning false

open Std.Do

namespace SafeJIT.Jit

def exec {α} (m : JM α) (i : JIn) (s : JS) : α × JS := ((m.run i).run s).run

theorem triple_exec {α} {m : JM α} {P : JS → Prop} {Q : α → JS → Prop}
    (h : ⦃fun _ s => ⌜P s⌝⦄ m ⦃⇓ r _ s => ⌜Q r s⌝⦄) (i : JIn) (s : JS) (hs : P s) :
    Q (exec m i s).1 (exec m i s).2 := by
  have := h i s hs
  simpa [exec, wp, Triple] using this

theorem exec_bind {α β} (m : JM α) (f : α → JM β) (i : JIn) (s : JS) :
    exec (m >>= f) i s = exec (f (exec m i s).1) i (exec m i s).2 := (Eq.trans rfl rfl)

/-- The snapshot of `s` with its first `n` pc map entries. -/
def snap (s : JS) (n : Nat) : Snap :=
  ⟨s.buf, s.pcMap.take n, s.pcMap.length, s.deoptExit, s.epilogue, s.fix, s.failed, []⟩

theorem pfx_snap (s : JS) (n : Nat) (h : FixW s) : Pfx (snap s n) s :=
  ⟨List.prefix_refl _, List.take_prefix _ _, rfl, rfl, rfl, List.prefix_refl _, ⟨h.1, h.2.1,
    by simp [snap]⟩, id⟩

@[simp] theorem exec_setPcMap (j : Nat) (v : Int) (i : JIn) (s : JS) :
    exec (setPcMap j v) i s = ((), { s with pcMap := s.pcMap.set j v }) := (Eq.trans rfl rfl)

theorem clearPcMap_exec (i : JIn) (a n : Nat) (s : JS) :
    let s' := (exec (clearPcMap a n) i s).2
    s'.buf = s.buf ∧ s'.pcMap.length = s.pcMap.length ∧
    (∀ j, (j < a ∨ a + n ≤ j) → s'.pcMap[j]? = s.pcMap[j]?) ∧
    (∀ j, a ≤ j → j < a + n → j < s.pcMap.length → s'.pcMap[j]? = some (-1)) := by
  induction n generalizing a s with
  | zero => simp [clearPcMap, exec]; intro j h1 h2; omega
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (a + 1) { s with pcMap := s.pcMap.set a (-1) }
    simp only [clearPcMap, exec_bind, exec_setPcMap]
    refine ⟨h1, by simpa using h2, fun j hj => ?_, fun j hj1 hj2 hj3 => ?_⟩
    · rw [h3 j (by omega), List.getElem?_set]; split <;> simp_all; omega
    · by_cases hja : j = a
      · subst hja; rw [h3 j (by omega)]; simp [hj3]
      · exact h4 j (by omega) (by omega) (by simpa using hj3)

theorem clearPcMap_fix (i : JIn) (a n : Nat) (s : JS) :
    (exec (clearPcMap a n) i s).2.fix = s.fix ∧ (exec (clearPcMap a n) i s).2.buf = s.buf := by
  induction n generalizing a s with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [clearPcMap, exec_bind, exec_setPcMap]
    exact ih (a + 1) _

@[simp] theorem exec_pure {α} (a : α) (i : JIn) (s : JS) : exec (pure a : JM α) i s = (a, s) := (Eq.trans rfl rfl)
@[simp] theorem exec_read (i : JIn) (s : JS) : exec (read : JM JIn) i s = (i, s) := (Eq.trans rfl rfl)
@[simp] theorem exec_get (i : JIn) (s : JS) : exec (get : JM JS) i s = (s, s) := (Eq.trans rfl rfl)
@[simp] theorem exec_modify (f : JS → JS) (i : JIn) (s : JS) :
    exec (modify f : JM Unit) i s = ((), f s) := (Eq.trans rfl rfl)
@[simp] theorem exec_len (i : JIn) (s : JS) : exec len i s = (s.buf.length, s) := (Eq.trans rfl rfl)
@[simp] theorem exec_ite {α} (c : Prop) [Decidable c] (a b : JM α) (i : JIn) (s : JS) :
    exec (if c then a else b) i s = if c then exec a i s else exec b i s := by split <;> rfl

def faState (i : JIn) (s : JS) : JS :=
  { s with stype := List.replicate i.fc.maxStack AT_UNKNOWN
           ltype := List.replicate (max i.fc.nlocals 1) AT_UNKNOWN
           ssrc := List.replicate i.fc.maxStack (-1) }

@[simp] theorem exec_forgetAll (i : JIn) (s : JS) : exec forgetAll i s = ((), faState i s) := (Eq.trans rfl rfl)

/-- The state when a reachable step sets its `pc_map` entry (no code emitted yet). -/
def preInsn (pc : Nat) (i : JIn) (s : JS) : JS :=
  let d := i.fc.depthAt pc
  let s1 := { s with pcMap := s.pcMap.set pc (-1), guards := [] }
  let s2 := if d < (s1.pb : Int) then { s1 with pb := d.toNat } else s1
  let s3 := if i.tgts.getD pc 0 ≠ 0 then faState i { s2 with pb := d.toNat } else s2
  { s3 with pcMap := s3.pcMap.set pc s3.buf.length }

/-- The state after the checks of the loop facts (at a target) and `setHead`: where the code of
the body starts. -/
def preBody (pc : Nat) (i : JIn) (s : JS) : JS :=
  let s1 := preInsn pc i s
  let s2 := if i.tgts.getD pc 0 ≠ 0 then (exec (checkFacts (i.lf.getD pc 0)) i s1).2 else s1
  { s2 with head := s2.head.set pc s2.buf.length }

/-- The result of `genBody` in a reachable step. -/
def postStub (pc : Nat) (i : JIn) (s : JS) : Nat × JS :=
  exec (genBody pc (i.fc.byte pc) (i.fc.depthAt pc)) i (preBody pc i s)

theorem genStep_exec (pc : Nat) (i : JIn) (s : JS) :
    exec (genStep pc) i s =
      if i.fc.depthAt pc < 0 then
        (⟨SafeJIT.Sep.opSize (i.fc.byte pc), by simp only [SafeJIT.Sep.opSize]; omega⟩,
         (exec (clearPcMap (pc + 1) (SafeJIT.Sep.opSize (i.fc.byte pc) - 1)) i
            { s with pcMap := s.pcMap.set pc (-1) }).2)
      else
        (⟨SafeJIT.Sep.opSize (i.fc.byte pc) + (postStub pc i s).1, by simp only [SafeJIT.Sep.opSize]; omega⟩,
         (exec (clearPcMap (pc + 1) (SafeJIT.Sep.opSize (i.fc.byte pc) + (postStub pc i s).1 - 1)) i
            (postStub pc i s).2).2) := by
  by_cases hd : i.fc.depthAt pc < 0 <;> by_cases ht : i.tgts.getD pc 0 ≠ 0 <;>
    by_cases hp : i.fc.depthAt pc < (s.pb : Int) <;>
    simp only [genStep, exec_bind, exec_read, exec_setPcMap, exec_pure, exec_modify,
      exec_get, exec_len, exec_forgetAll, postStub, preBody, preInsn, hd, ht, hp, if_true, if_false, ne_eq,
      setHead,
      not_false_eq_true] <;> rfl

theorem take_of_prefix {α} {l₁ l₂ : List α} {n : Nat} (h : l₁.take n <+: l₂)
    (hl : l₂.length = l₁.length) : l₂.take n = l₁.take n := by
  have := List.prefix_iff_eq_take.1 h
  rw [List.length_take, ← hl] at this
  rw [this]
  rcases Nat.le_total n l₂.length with h' | h'
  · rw [Nat.min_eq_left h']
  · rw [Nat.min_eq_right h', List.take_length, List.take_of_length_le h']

theorem preInsn_fix (pc : Nat) (i : JIn) (s : JS) :
    (preInsn pc i s).fix = s.fix ∧ (preInsn pc i s).buf = s.buf := by
  simp only [preInsn]; split <;> split <;> exact ⟨rfl, rfl⟩

theorem preInsn_len (pc : Nat) (i : JIn) (s : JS) :
    (preInsn pc i s).pcMap.length = s.pcMap.length := by
  simp only [preInsn]; split <;> split <;> simp [faState]

theorem preInsn_pcMap (pc : Nat) (i : JIn) (s : JS) :
    (preInsn pc i s).pcMap = (s.pcMap.set pc (-1)).set pc s.buf.length := by
  simp only [preInsn]; split <;> split <;> simp [faState]

theorem exec_setHead (pc : Nat) (v : Int) (i : JIn) (s : JS) :
    exec (setHead pc v) i s = ((), { s with head := s.head.set pc v }) := (Eq.trans rfl rfl)

/-- An invariant of `checkFacts` and `setHead` carries over from `preInsn` to `preBody`. -/
theorem preBody_inv {P : JIn → JS → Prop}
    (hc : ∀ f, ⦃fun i s => ⌜P i s⌝⦄ checkFacts f ⦃⇓ _ i s => ⌜P i s⌝⦄)
    (hh : ∀ pc v, ⦃fun i s => ⌜P i s⌝⦄ setHead pc v ⦃⇓ _ i s => ⌜P i s⌝⦄)
    {pc : Nat} {i : JIn} {s : JS} (h : P i (preInsn pc i s)) : P i (preBody pc i s) := by
  have hx : ∀ {m : JM Unit}, ⦃fun i s => ⌜P i s⌝⦄ m ⦃⇓ _ i s => ⌜P i s⌝⦄ → ∀ s, P i s → P i (exec m i s).2 :=
    fun hm s hs => by have := hm i s hs; simpa [exec, wp, Triple] using this
  have h2 : P i (if i.tgts.getD pc 0 ≠ 0 then (exec (checkFacts (i.lf.getD pc 0)) i (preInsn pc i s)).2
      else preInsn pc i s) := by
    split
    · exact hx (hc _) _ h
    · exact h
  have := hx (hh pc (if i.tgts.getD pc 0 ≠ 0 then (exec (checkFacts (i.lf.getD pc 0)) i (preInsn pc i s)).2
      else preInsn pc i s).buf.length) _ h2
  simpa only [preBody, exec_setHead] using this

theorem preBody_pre {σ : Snap} {pc : Nat} {i : JIn} {s : JS} (h : Pre σ (preInsn pc i s)) :
    Pre σ (preBody pc i s) :=
  preBody_inv (P := fun _ s => Pre σ s) (fun f => checkFacts_spec f σ) (fun pc v => setHead_spec pc v σ) h

theorem postStub_spec (pc : Nat) (i : JIn) (s : JS) (hw : FixW s) :
    let s' := (postStub pc i s).2
    s.buf <+: s'.buf ∧ s'.pcMap.length = s.pcMap.length ∧
    s'.pcMap.take (pc + 1) = (preInsn pc i s).pcMap.take (pc + 1) ∧
    s.fix <+: s'.fix ∧ FixC s.buf.length s.fix.length s'.fix s'.buf.length := by
  intro s'
  obtain ⟨hf, hb⟩ := preInsn_fix pc i s
  have hl := preInsn_len pc i s
  have h0 : Pre (snap (preInsn pc i s) (pc + 1)) (preInsn pc i s) :=
    ⟨pfx_snap _ _ (by show FixC 0 0 _ _; rw [hf, hb]; exact hw), by simp [snap],
      by simp only [preInsn]; split <;> split <;> simp [faState]⟩
  have h1 := triple_exec (genBody_spec pc (i.fc.byte pc) (i.fc.depthAt pc) _
    (by simp [snap]; omega) (by simp only [snap])) i _ (preBody_pre h0)
  obtain ⟨⟨hB, hP, hL, -, -, hF, hC⟩, -⟩ := h1
  simp only [snap, hf, hb] at hB hF hC
  exact ⟨hB, hL.trans hl, take_of_prefix hP (hL.trans rfl), hF, hC.1⟩

theorem genStep_fix (pc : Nat) (i : JIn) (s : JS) (hw : FixW s) :
    let r := (exec (genStep pc) i s).2
    s.fix <+: r.fix ∧ FixC s.buf.length s.fix.length r.fix r.buf.length := by
  intro r
  simp only [r, genStep_exec]
  split
  · obtain ⟨h1, h2⟩ := clearPcMap_fix i (pc + 1) (SafeJIT.Sep.opSize (i.fc.byte pc) - 1)
      { s with pcMap := s.pcMap.set pc (-1) }
    rw [h1, h2]
    exact ⟨List.prefix_refl _, hw.1, hw.2.1, by simp⟩
  · obtain ⟨h1, h2⟩ := clearPcMap_fix i (pc + 1)
      (SafeJIT.Sep.opSize (i.fc.byte pc) + (postStub pc i s).1 - 1) (postStub pc i s).2
    rw [h1, h2]
    exact (postStub_spec pc i s hw).2.2.2

theorem genStep_pcMap (pc : Nat) (i : JIn) (s : JS) (hw : FixW s) :
    let r := exec (genStep pc) i s
    r.2.pcMap.length = s.pcMap.length ∧ s.buf <+: r.2.buf ∧
    (∀ j < pc, r.2.pcMap[j]? = s.pcMap[j]?) ∧
    (pc < s.pcMap.length →
      r.2.pcMap[pc]? = some (if i.fc.depthAt pc < 0 then -1 else (s.buf.length : Int))) ∧
    (∀ j, pc < j → j < pc + r.1.1 → j < s.pcMap.length → r.2.pcMap[j]? = some (-1)) := by
  intro r
  simp only [r, genStep_exec]
  split <;> simp only
  · obtain ⟨hb, hl, hout, hin⟩ := clearPcMap_exec i (pc + 1) (SafeJIT.Sep.opSize (i.fc.byte pc) - 1)
      { s with pcMap := s.pcMap.set pc (-1) }
    simp only at hb hl hout hin
    refine ⟨by simpa using hl, by rw [hb]; exact List.prefix_refl _, ?_, ?_, ?_⟩
    · intro j hj; rw [hout j (by omega)]; simp [List.getElem?_set]; omega
    · intro hpc; rw [hout pc (by omega)]; simp [List.getElem?_set, hpc, *]
    · intro j h1 h2 h3; exact hin j h1 (by omega) (by simpa using h3)
  · obtain ⟨hb, hl, hout, hin⟩ := clearPcMap_exec i (pc + 1)
      (SafeJIT.Sep.opSize (i.fc.byte pc) + (postStub pc i s).1 - 1) (postStub pc i s).2
    obtain ⟨pb, pl, pt, -⟩ := postStub_spec pc i s hw
    have hbuf : (preInsn pc i s).pcMap.take (pc + 1) =
        (s.pcMap.set pc (s.buf.length : Int)).take (pc + 1) := by
      rw [preInsn_pcMap]; simp
    rw [hbuf] at pt
    have key : ∀ j ≤ pc, (postStub pc i s).2.pcMap[j]? = (s.pcMap.set pc (s.buf.length : Int))[j]? := by
      intro j hj
      have := congrArg (·[j]?) pt
      simpa [List.getElem?_take, show j < pc + 1 by omega] using this
    refine ⟨hl.trans pl, hb ▸ pb, ?_, ?_, ?_⟩
    · intro j hj; rw [hout j (by omega), key j (by omega)]; simp [List.getElem?_set]; omega
    · intro hpc; rw [hout pc (by omega), key pc (Nat.le_refl _)]; simp [List.getElem?_set, hpc, *]
    · intro j h1 h2 h3; exact hin j h1 (by omega) (by omega)

end SafeJIT.Jit

namespace SafeJIT.Jit

@[spec] theorem saveRegs_spec (k : Nat) (rs : List Nat) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ saveRegs k rs ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction rs generalizing k with
  | nil => mvcgen [saveRegs]
  | cons r rs ih => mvcgen [saveRegs, ih]

@[spec] theorem restoreRegs_spec (k : Nat) (rs : List Nat) (σ : Snap) :
    ⦃fun _ s => ⌜Pre σ s⌝⦄ restoreRegs k rs ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄ := by
  induction rs generalizing k with
  | nil => mvcgen [restoreRegs]
  | cons r rs ih => mvcgen [restoreRegs, ih]

/-- A snapshot that only records the `pcMap` (and the exits). -/
def snap0 (s : JS) : Snap := ⟨[], s.pcMap, s.pcMap.length, s.deoptExit, s.epilogue, [], false, []⟩

theorem pre_snap0 (s : JS) (h : FixW s ∧ ∀ g ∈ s.guards, g < s.buf.length) : Pre (snap0 s) s := by
  simpa [Pre, Pfx, snap0, List.nil_prefix] using h

@[simp] theorem pre_snap0_iff (s0 s : JS) :
    Pre (snap0 s0) s ↔ s.pcMap = s0.pcMap ∧ s.deoptExit = s0.deoptExit ∧ s.epilogue = s0.epilogue ∧
      (FixW s ∧ ∀ g ∈ s.guards, g < s.buf.length) := by
  simp only [Pre, Pfx, snap0, List.nil_prefix, List.length_nil, Nat.zero_le, implies_true,
    and_true, true_and, Bool.false_eq_true, false_implies, List.drop_zero]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩; exact ⟨(h1.eq_of_length h2.symm).symm, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1 ▸ List.prefix_refl _, by rw [h1], h2, h3, h4⟩, h5⟩

theorem genPrologue_pcMap (P : List Int) :
    ⦃fun _ s => ⌜s.pcMap = P ∧ (FixW s ∧ ∀ g ∈ s.guards, g < s.buf.length)⌝⦄ genPrologue
    ⦃⇓ _ _ s => ⌜s.pcMap = P ∧ (FixW s ∧ ∀ g ∈ s.guards, g < s.buf.length)⌝⦄ := by
  mvcgen [genPrologue]
  all_goals first
    | exact pre_snap0 _ ‹_ ∧ _›.2
    | (refine pre_snap0 _ ?_
       first
        | (rename_i h _; exact ((pre_snap0_iff _ _).1 h).2.2.2)
        | (rename_i h _ _; exact ((pre_snap0_iff _ _).1 h).2.2.2))
    | skip
  all_goals simp_all +zetaDelta

/-! ## The trajectory of the main loop -/

/-- The state after the prologue, where the main loop starts. -/
def startState (i : JIn) : JS := (exec genPrologue i (faState i (initState i))).2

/-- The state after the main loop. -/
def loopEnd (i : JIn) : JS := (exec (genFrom i.fc.len 0) i (startState i)).2

theorem compile_eq (i : JIn) : compile i = (exec (genFixups (loopEnd i).fix) i (loopEnd i)).2 := by
  show (exec compileM i (initState i)).2 = _
  simp only [compileM, exec_bind, exec_forgetAll, exec_read, exec_get, loopEnd, startState]

theorem startState_pcMap (i : JIn) :
    (startState i).pcMap = List.replicate i.fc.len 0 ∧ FixW (startState i) :=
  have h := triple_exec (genPrologue_pcMap _) i _ ⟨rfl, by simp [faState, initState, FixC]⟩
  ⟨h.1, h.2.1⟩

/-- The (pc, state) pairs the main loop goes through: `traj i n` is the state after `n` steps
(it stays put once `pc` is past the end). -/
def traj (i : JIn) : Nat → Nat × JS
  | 0 => (0, startState i)
  | n + 1 =>
    let p := traj i n
    if p.1 < i.fc.len then (p.1 + (exec (genStep p.1) i p.2).1.1, (exec (genStep p.1) i p.2).2)
    else p

theorem genFrom_exec (L pc : Nat) (i : JIn) (s : JS) :
    exec (genFrom L pc) i s =
      if pc < L then exec (genFrom L (pc + (exec (genStep pc) i s).1.1)) i (exec (genStep pc) i s).2
      else ((), s) := by
  rw [genFrom]
  by_cases h : pc < L
  · rw [exec_ite, if_pos h, if_pos h, exec_bind]
  · rw [exec_ite, if_neg h, if_neg h, exec_pure]

theorem traj_loopEnd (i : JIn) (n : Nat) :
    (exec (genFrom i.fc.len (traj i n).1) i (traj i n).2).2 = loopEnd i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih, genFrom_exec _ (traj i n).1]
    simp only [traj]
    split <;> simp only [genFrom_exec _ (traj i n).1, *, if_false]

theorem traj_succ_ge (i : JIn) (n : Nat) : (traj i n).1 ≤ (traj i (n + 1)).1 := by
  simp only [traj]; split <;> omega

theorem traj_mono (i : JIn) {n m : Nat} (h : n ≤ m) : (traj i n).1 ≤ (traj i m).1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (traj_succ_ge i _)

theorem traj_pc_ge (i : JIn) (n : Nat) : min n i.fc.len ≤ (traj i n).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [traj]
    split
    · have := (exec (genStep (traj i n).1) i (traj i n).2).1.2; omega
    · omega

theorem traj_stuck (i : JIn) {n : Nat} (h : i.fc.len ≤ (traj i n).1) (k : Nat) :
    traj i (n + k) = traj i n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, traj, ih, if_neg (by omega)]

theorem loopEnd_eq (i : JIn) : loopEnd i = (traj i i.fc.len).2 := by
  rw [← traj_loopEnd i i.fc.len, genFrom_exec, if_neg]
  have := traj_pc_ge i i.fc.len; omega

/-- Every state on the trajectory has well-formed fixups, and each step extends them by fixups
in the newly generated code. -/
theorem traj_fix_succ (i : JIn) (n : Nat) (h : FixW (traj i n).2) :
    (traj i n).2.fix <+: (traj i (n + 1)).2.fix ∧
    FixC (traj i n).2.buf.length (traj i n).2.fix.length (traj i (n + 1)).2.fix
      (traj i (n + 1)).2.buf.length := by
  simp only [traj]; split
  · exact genStep_fix _ i _ h
  · exact ⟨List.prefix_refl _, h.1, h.2.1, by simp⟩

theorem traj_fixW (i : JIn) (n : Nat) : FixW (traj i n).2 := by
  induction n with
  | zero => exact (startState_pcMap i).2
  | succ n ih => exact (traj_fix_succ i n ih).2.weak

theorem traj_buf_succ (i : JIn) (n : Nat) : (traj i n).2.buf <+: (traj i (n + 1)).2.buf := by
  simp only [traj]; split
  · exact (genStep_pcMap _ i _ (traj_fixW i n)).2.1
  · exact List.prefix_refl _

theorem traj_buf_mono (i : JIn) {n m : Nat} (h : n ≤ m) :
    (traj i n).2.buf <+: (traj i m).2.buf := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (traj_buf_succ i _)

/-- The code buffer of every state on the trajectory is a prefix of the final one. -/
theorem traj_buf_loopEnd (i : JIn) (n : Nat) : (traj i n).2.buf <+: (loopEnd i).buf := by
  rw [loopEnd_eq]
  rcases Nat.le_total n i.fc.len with h | h
  · exact traj_buf_mono i h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hs := traj_stuck i (n := i.fc.len) (by have := traj_pc_ge i i.fc.len; omega) k
    rw [hs]; exact List.prefix_refl _

/-- What the `pcMap` says about the instructions compiled so far: a non-negative entry `v` for
`t` means that a step of the main loop compiled the instruction at `t` from a state whose code
buffer had length `v`. -/
def PcMapOK (i : JIn) (s : JS) (pc : Nat) : Prop :=
  s.pcMap.length = i.fc.len ∧
  ∀ t < min pc i.fc.len, ∃ v, s.pcMap[t]? = some v ∧ -1 ≤ v ∧
    (0 ≤ v → ∃ m, (traj i m).1 = t ∧ 0 ≤ i.fc.depthAt t ∧ v = (traj i m).2.buf.length)

theorem traj_pcMapOK (i : JIn) (n : Nat) : PcMapOK i (traj i n).2 (traj i n).1 := by
  induction n with
  | zero => simp [PcMapOK, traj, (startState_pcMap i).1]
  | succ n ih =>
    obtain ⟨hl, hm⟩ := ih
    simp only [traj]
    split
    · rename_i hpc
      obtain ⟨g1, -, g3, g4, g5⟩ := genStep_pcMap (traj i n).1 i (traj i n).2 (traj_fixW i n)
      refine ⟨g1.trans hl, fun t ht => ?_⟩
      rcases Nat.lt_trichotomy t (traj i n).1 with h | h | h
      · obtain ⟨v, hv, hv'⟩ := hm t (by omega)
        exact ⟨v, (g3 t h).trans hv, hv'⟩
      · subst h
        refine ⟨_, g4 (by omega), by split <;> omega, fun hv => ?_⟩
        by_cases hd : i.fc.depthAt (traj i n).1 < 0
        · rw [if_pos hd] at hv; omega
        · exact ⟨n, rfl, by omega, by rw [if_neg hd]⟩
      · exact ⟨-1, g5 t h (by omega) (by omega), by omega, fun hv => by omega⟩
    · exact ⟨hl, hm⟩

/-- **The `pcMap` after the main loop**: every entry is set, and a non-negative entry is the
start of the code of a step of the main loop (at a reachable instruction). -/
theorem loopEnd_pcMap (i : JIn) {t : Nat} (ht : t < i.fc.len) :
    ∃ v, (loopEnd i).pcMap[t]? = some v ∧ -1 ≤ v ∧
      (0 ≤ v → ∃ m, (traj i m).1 = t ∧ 0 ≤ i.fc.depthAt t ∧ v = (traj i m).2.buf.length) := by
  rw [loopEnd_eq]
  have := traj_pc_ge i i.fc.len
  exact (traj_pcMapOK i i.fc.len).2 t (by omega)

/-- The object instructions are compiled by `genObjOp`. -/
theorem exec_genInsn_obj {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h1 : 42 ≤ op) (h2 : op ≤ 44) :
    exec (genInsn pc op d) i s = (0, (exec (genObjOp pc d) i s).2) := by
  rcases (by omega : op = 42 ∨ op = 43 ∨ op = 44) with rfl | rfl | rfl <;>
    simp (config := {decide := true}) [genInsn, exec_bind,
      Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP, Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL,
      Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP,
      Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY,
      Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH] <;> exact Eq.trans rfl rfl

end SafeJIT.Jit
