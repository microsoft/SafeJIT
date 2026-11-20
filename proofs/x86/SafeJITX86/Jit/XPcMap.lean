import SafeJITX86.Jit.XFinal
open Std.Do

/-!
# The pc map of the x86 compile model

As on RV64 (`SafeJIT.Jit.Trace`, `SafeJIT.Jit.Enter`): the main loop records in the pc map where
the code of each reachable instruction starts, and that offset is the code buffer's length at
the step of the trajectory that compiled it (`xjLoopEnd_pcMap`, `xj_entry_step`).
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xj_depthAt_nonneg {m : FnCode} {pc : Nat} (h : 0 ≤ m.depthAt pc) : pc < m.len := by
  unfold FnCode.depthAt at h; split at h
  · assumption
  · omega

private theorem xj_take_of_prefix {α} {l₁ l₂ : List α} {n : Nat} (h : l₁.take n <+: l₂)
    (hl : l₂.length = l₁.length) : l₂.take n = l₁.take n := by
  have := List.prefix_iff_eq_take.1 h
  rw [List.length_take, ← hl] at this
  rw [this]
  rcases Nat.le_total n l₂.length with h' | h'
  · rw [Nat.min_eq_left h']
  · rw [Nat.min_eq_right h', List.take_length, List.take_of_length_le h']

theorem xjPreInsn_facts (pc : Nat) (i : JIn) (s : JS) :
    (xjPreInsn pc i s).fix = s.fix ∧ (xjPreInsn pc i s).buf = s.buf ∧
    (xjPreInsn pc i s).failed = s.failed ∧ (xjPreInsn pc i s).guards = [] ∧
    (xjPreInsn pc i s).pcMap.length = s.pcMap.length ∧
    (xjPreInsn pc i s).deoptExit = s.deoptExit ∧ (xjPreInsn pc i s).epilogue = s.epilogue := by
  simp only [xjPreInsn]; split <;> simp [xjFaState]

/-- The instruction's code and its stub extend the code and fixups, and leave the pc map up to
`pc` as `xjPreInsn` set it. -/
theorem xjPostStub_spec (pc : Nat) (i : JIn) (s : JS) (hw : XFixOK s) :
    XStepExt s (xjPostStub pc i s).2 ∧ (xjPostStub pc i s).2.pcMap.length = s.pcMap.length ∧
    (xjPostStub pc i s).2.pcMap.take (pc + 1) = (xjPreInsn pc i s).pcMap.take (pc + 1) := by
  obtain ⟨hf, hb, hfl, hg, hl, -, -⟩ := xjPreInsn_facts pc i s
  have h0 : XPre (xjSnap (xjPreInsn pc i s) (pc + 1)) (xjPreInsn pc i s) :=
    ⟨xj_pfx_snap _ _ (by unfold XFixOK; rw [hf, hb]; exact hw), by simp [xjSnap], by simp [hg],
      by simp [hg, XGuardW]⟩
  have hC : XPre (xjSnap (xjPreInsn pc i s) (pc + 1)) (if i.tgts.getD pc 0 ≠ 0 then
      (jexec (checkFacts (i.lf.getD pc 0)) i (xjPreInsn pc i s)).2 else xjPreInsn pc i s) := by
    split
    · exact xj_triple_jexec (xcheckFacts_spec _ _) i _ h0
    · exact h0
  have hB : XPre (xjSnap (xjPreInsn pc i s) (pc + 1)) (xjPreBody pc i s) :=
    xj_triple_jexec (xsetHead_spec pc _ _) i _ hC
  have h1 := xj_triple_jexec (xgenInsn_spec pc (i.fc.byte pc) (i.fc.depthAt pc) _
    (by simp [xjSnap]; omega)) i _ hB
  have h2 := xj_triple_jexec (xgenStub_spec pc _ rfl) i _ h1
  have hp := h2.1
  have he := XStepExt.of_pfx hp
  unfold XStepExt at he
  rw [hf, hb, hfl] at he
  exact ⟨he, hp.2.2.1.trans hl, xj_take_of_prefix hp.2.1 hp.2.2.1⟩

/-- **The pc map after a step**: the entry of `pc` is the code's start (or `-1` if `pc` is
unreachable), the entries of the instruction's other bytes are `-1`, and the earlier entries are
left alone. -/
theorem xjgenStep_pcMap (pc : Nat) (i : JIn) (s : JS) (hw : XFixOK s) :
    let r := jexec (genStep pc) i s
    r.2.pcMap.length = s.pcMap.length ∧ s.buf <+: r.2.buf ∧
    (∀ j < pc, r.2.pcMap[j]? = s.pcMap[j]?) ∧
    (pc < s.pcMap.length →
      r.2.pcMap[pc]? = some (if i.fc.depthAt pc < 0 then -1 else (s.buf.length : Int))) ∧
    (∀ j, pc < j → j < pc + r.1.1 → j < s.pcMap.length → r.2.pcMap[j]? = some (-1)) := by
  intro r
  simp only [r, xjexec_genStep]
  split <;> simp only
  · obtain ⟨⟨P, hb⟩, hl, hout, hin⟩ := xjexec_clearPcMap i (pc + 1) (opSize (i.fc.byte pc) - 1)
      { s with pcMap := s.pcMap.set pc (-1) }
    simp only at hb hl hout hin
    refine ⟨by simpa using hl, by rw [hb]; exact List.prefix_refl _, ?_, ?_, ?_⟩
    · intro j hj; rw [hout j (by omega)]; simp [List.getElem?_set]; omega
    · intro hpc; rw [hout pc (by omega)]; simp [*]
    · intro j h1 h2 h3; exact hin j h1 (by omega) (by simpa using h3)
  · obtain ⟨⟨P, hb⟩, hl, hout, hin⟩ := xjexec_clearPcMap i (pc + 1)
      (opSize (i.fc.byte pc) + (xjPostStub pc i s).1 - 1) (xjPostStub pc i s).2
    obtain ⟨pe, pl, pt⟩ := xjPostStub_spec pc i s hw
    have hbuf : (xjPreInsn pc i s).pcMap.take (pc + 1) =
        (s.pcMap.set pc (s.buf.length : Int)).take (pc + 1) := by
      simp only [xjPreInsn]; split <;> simp [xjFaState]
    rw [hbuf] at pt
    have key : ∀ j ≤ pc, (xjPostStub pc i s).2.pcMap[j]? = (s.pcMap.set pc (s.buf.length : Int))[j]? := by
      intro j hj
      have := congrArg (·[j]?) pt
      simpa [List.getElem?_take, show j < pc + 1 by omega] using this
    refine ⟨hl.trans pl, by rw [hb]; exact pe.1, ?_, ?_, ?_⟩
    · intro j hj; rw [hout j (by omega), key j (by omega)]; simp [List.getElem?_set]; omega
    · intro hpc; rw [hout pc (by omega), key pc (Nat.le_refl _)]; simp [*]
    · intro j h1 h2 h3; exact hin j h1 (by omega) (by omega)

theorem xjStart_pcMap (i : JIn) : (xjStart i).pcMap = List.replicate i.fc.len 0 := by
  rw [xjStart_eq]; rfl

/-- What the pc map says about the instructions compiled so far: a non-negative entry `v` for
`t` means that a step of the main loop compiled the instruction at `t` from a state whose code
had length `v`. -/
def XPcMapOK (i : JIn) (s : JS) (pc : Nat) : Prop :=
  s.pcMap.length = i.fc.len ∧
  ∀ t < min pc i.fc.len, ∃ v, s.pcMap[t]? = some v ∧ -1 ≤ v ∧
    (0 ≤ v → ∃ m, (xjTraj i m).1 = t ∧ 0 ≤ i.fc.depthAt t ∧ v = (xjTraj i m).2.buf.length)

theorem xjtraj_pcMapOK (i : JIn) (n : Nat) : XPcMapOK i (xjTraj i n).2 (xjTraj i n).1 := by
  induction n with
  | zero => simp [XPcMapOK, xjTraj, xjStart_pcMap]
  | succ n ih =>
    obtain ⟨hl, hm⟩ := ih
    simp only [xjTraj]
    split
    · rename_i hpc
      obtain ⟨g1, -, g3, g4, g5⟩ := xjgenStep_pcMap (xjTraj i n).1 i (xjTraj i n).2 (xjtraj_ok i n)
      refine ⟨g1.trans hl, fun t ht => ?_⟩
      rcases Nat.lt_trichotomy t (xjTraj i n).1 with h | h | h
      · obtain ⟨v, hv, hv'⟩ := hm t (by omega)
        exact ⟨v, (g3 t h).trans hv, hv'⟩
      · subst h
        refine ⟨_, g4 (by omega), by split <;> omega, fun hv => ?_⟩
        by_cases hd : i.fc.depthAt (xjTraj i n).1 < 0
        · rw [if_pos hd] at hv; omega
        · exact ⟨n, rfl, by omega, by rw [if_neg hd]⟩
      · exact ⟨-1, g5 t h (by omega) (by omega), by omega, fun hv => by omega⟩
    · exact ⟨hl, hm⟩

/-- **The pc map after the main loop**: every entry is set, and a non-negative entry is the
start of the code of a step of the main loop (at a reachable instruction). -/
theorem xjLoopEnd_pcMap (i : JIn) {t : Nat} (ht : t < i.fc.len) :
    ∃ v, (xjLoopEnd i).pcMap[t]? = some v ∧ -1 ≤ v ∧
      (0 ≤ v → ∃ m, (xjTraj i m).1 = t ∧ 0 ≤ i.fc.depthAt t ∧ v = (xjTraj i m).2.buf.length) := by
  rw [xjLoopEnd_eq]
  have := xjtraj_pc_ge i i.fc.len
  exact (xjtraj_pcMapOK i i.fc.len).2 t (by omega)

/-- The first instruction's code starts right after the prologue. -/
theorem xjtraj_pcMap0 (i : JIn) (hl : 0 < i.fc.len) (hd : 0 ≤ i.fc.depthAt 0) :
    ∀ n, (xjTraj i (n + 1)).2.pcMap[0]? = some ((xjStart i).buf.length : Int) := by
  intro n
  induction n with
  | zero =>
    show (if (0 : Nat) < i.fc.len then _ else _ : Nat × JS).2.pcMap[0]? = _
    rw [if_pos hl]
    have := (xjgenStep_pcMap 0 i (xjStart i) (xjtraj_ok i 0)).2.2.2.1
      (by rw [xjStart_pcMap]; simpa using hl)
    simp only [show xjTraj i 0 = (0, xjStart i) from rfl]
    rw [this, if_neg (by omega)]
  | succ n ih =>
    have hp := xjtraj_pc_ge i (n + 1)
    show (if (xjTraj i (n + 1)).1 < i.fc.len then _ else _ : Nat × JS).2.pcMap[0]? = _
    split
    · rw [(xjgenStep_pcMap _ i _ (xjtraj_ok i (n + 1))).2.2.1 0 (by omega)]; exact ih
    · exact ih

theorem xjLoopEnd_pcMap0 (i : JIn) (hd : 0 ≤ i.fc.depthAt 0) :
    (xjLoopEnd i).pcMap.getD 0 (-1) = ((xjStart i).buf.length : Int) := by
  have hl : 0 < i.fc.len := xj_depthAt_nonneg hd
  rw [xjLoopEnd_eq, show i.fc.len = (i.fc.len - 1) + 1 by omega, List.getD_eq_getElem?_getD,
    xjtraj_pcMap0 i hl hd]
  rfl

theorem xjtraj_eq_zero {i : JIn} {m : Nat} (hl : 0 < i.fc.len) (h : (xjTraj i m).1 = 0) : m = 0 := by
  have := xjtraj_pc_ge i m; omega

/-- **The entry for `pc`**: the code of a step of the main loop at `pc`. -/
theorem xj_entry_step {i : JIn} {pc : Nat} (hpc : pc < i.fc.len)
    (hv : 0 ≤ (compile i).pcMap.getD pc (-1)) :
    ∃ m, (xjTraj i m).1 = pc ∧ (compile i).pcMap.getD pc (-1) = ((xjTraj i m).2.buf.length : Int) ∧
      (pc = 0 → m = 0) := by
  rw [(xj_compile_facts i).1] at hv ⊢
  obtain ⟨v, hv', -, hm⟩ := xjLoopEnd_pcMap i hpc
  have hg : (xjLoopEnd i).pcMap.getD pc (-1) = v := by rw [List.getD_eq_getElem?_getD, hv']; rfl
  rw [hg] at hv ⊢
  obtain ⟨m, h1, -, h2⟩ := hm hv
  exact ⟨m, h1, h2, fun h0 => xjtraj_eq_zero (by omega) (h1.trans h0)⟩

end SafeJIT.X86.Jit
