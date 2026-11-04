import JuicySteak.Jit.Step

/-!
# Code facts within a step

`Cd i q s k` says what the final code holds at position `k` of the code emitted so far (state `s`)
in a step of the main loop whose deopt stub starts at `q`: the word of `s`, patched to the code of
the target pc if it is a jump to a bytecode pc, or to the stub if it is a pending guard.
`CF i q s s'` says this for the code emitted between `s` and `s'`. Since the emitters only append
code and pending guards (`Ext`), facts about the code of a whole step split into facts about the
code of each emitter.
-/

set_option mvcgen.warning false

open Std.Do

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image

/-- The snapshot of `s` for the states that extend it within a step. -/
def snapE (s : JS) : Snap :=
  ⟨s.buf, [], s.pcMap.length, s.deoptExit, s.epilogue, s.fix, s.failed, s.guards⟩

/-- Well-formedness of the states within a step. -/
abbrev StW (s : JS) : Prop := FixW s ∧ ∀ g ∈ s.guards, g < s.buf.length

/-- `s'` extends `s` within a step. -/
abbrev Ext (s s' : JS) : Prop := Pre (snapE s) s'

theorem Ext.refl {s : JS} (h : StW s) : Ext s s :=
  ⟨⟨List.prefix_refl _, List.nil_prefix, rfl, rfl, rfl, List.prefix_refl _,
    ⟨h.1.1, h.1.2.1, by simp [snapE]⟩, id⟩, List.prefix_refl _, by simp [snapE], h.2⟩

theorem Ext.sw {s s' : JS} (h : Ext s s') : StW s' := ⟨h.1.2.2.2.2.2.2.1.weak, h.2.2.2⟩

theorem Ext.len {s s' : JS} (h : Ext s s') : s.buf.length ≤ s'.buf.length := h.1.1.length_le

theorem ext_exec {α} {e : JM α} (he : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ e ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄) (i : JIn)
    {s : JS} (h : StW s) : Ext s (exec e i s).2 :=
  triple_exec (he _) i s (Ext.refl h)

theorem mem_iff_of_prefix {α} {l l' : List α} (h : l <+: l') {P : α → Prop} {a : α}
    (hd : ∀ b ∈ l'.drop l.length, P b) (ha : ¬P a) : a ∈ l' ↔ a ∈ l := by
  obtain ⟨t, rfl⟩ := h
  rw [List.drop_left] at hd
  refine ⟨fun h => ?_, List.mem_append_left _⟩
  rcases List.mem_append.1 h with h | h
  · exact h
  · exact absurd (hd a h) ha

theorem Ext.fix_iff {s s' : JS} (h : Ext s s') {k : Nat} (hk : k < s.buf.length) (t : Nat) :
    (k, t) ∈ s'.fix ↔ (k, t) ∈ s.fix :=
  mem_iff_of_prefix (P := fun f => s.buf.length ≤ f.1) h.1.2.2.2.2.2.1 h.1.2.2.2.2.2.2.1.2.2
    (by omega)

theorem Ext.guard_iff {s s' : JS} (h : Ext s s') {k : Nat} (hk : k < s.buf.length) :
    k ∈ s'.guards ↔ k ∈ s.guards :=
  mem_iff_of_prefix (P := fun g => s.buf.length ≤ g) h.2.1 h.2.2.1 (by omega)

theorem Ext.getD {s s' : JS} (h : Ext s s') {k : Nat} (hk : k < s.buf.length) :
    s'.buf.getD k 0 = s.buf.getD k 0 := getD_of_prefix h.1.1 hk

/-- What the final code holds at position `k`, by the state `s` of a step whose stub is at `q`. -/
def Cd (i : JIn) (q : Nat) (s : JS) (k : Nat) : Prop :=
  k < (compile i).buf.length ∧
  (∀ t, (k, t) ∈ s.fix → 0 ≤ (loopEnd i).pcMap.getD t (-1) ∧
      patchOk (s.buf.getD k 0) (poff k (lab i t)) = true ∧
      (compile i).buf.getD k 0 = patchW (s.buf.getD k 0) (poff k (lab i t))) ∧
  ((∀ t, (k, t) ∉ s.fix) → k ∈ s.guards → patchOk (s.buf.getD k 0) (poff k q) = true ∧
      (compile i).buf.getD k 0 = patchW (s.buf.getD k 0) (poff k q)) ∧
  ((∀ t, (k, t) ∉ s.fix) → k ∉ s.guards → (compile i).buf.getD k 0 = s.buf.getD k 0)

/-- The code facts for the code emitted from `s` to `s'` (which has not failed). -/
def CF (i : JIn) (q : Nat) (s s' : JS) : Prop :=
  s'.failed = false ∧ ∀ k, s.buf.length ≤ k → k < s'.buf.length → Cd i q s' k

theorem Ext.failed {s s' : JS} (h : Ext s s') (hf : s'.failed = false) : s.failed = false := by
  cases e : s.failed
  · rfl
  · have := h.1.2.2.2.2.2.2.2 e; rw [hf] at this; exact absurd this (by decide)

theorem Cd.of_ext {i : JIn} {q : Nat} {s s' : JS} {k : Nat} (h : Ext s s') (hk : k < s.buf.length)
    (hc : Cd i q s' k) : Cd i q s k := by
  have e1 := h.fix_iff hk
  have e2 := h.guard_iff hk
  have e3 := h.getD hk
  simp only [Cd, e1, e2, e3] at hc
  exact hc

theorem CF.split {i : JIn} {q : Nat} {s s1 s2 : JS} (h0 : s.buf.length ≤ s1.buf.length)
    (h : Ext s1 s2) (hc : CF i q s s2) : CF i q s s1 ∧ CF i q s1 s2 :=
  ⟨⟨h.failed hc.1, fun k hk1 hk2 => (hc.2 k hk1 (Nat.lt_of_lt_of_le hk2 h.len)).of_ext h hk2⟩,
   ⟨hc.1, fun k hk1 hk2 => hc.2 k (Nat.le_trans h0 hk1) hk2⟩⟩

/-- The split for `a >>= f`. -/
theorem CF.bind {α β} {i : JIn} {q : Nat} {s : JS} {a : JM α} {f : α → JM β}
    (ha : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ a ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄)
    (hf : ∀ σ, ⦃fun _ s => ⌜Pre σ s⌝⦄ f (exec a i s).1 ⦃⇓ _ _ s => ⌜Pre σ s⌝⦄)
    (hs : StW s) (hc : CF i q s (exec (a >>= f) i s).2) :
    CF i q s (exec a i s).2 ∧ CF i q (exec a i s).2 (exec (f (exec a i s).1) i (exec a i s).2).2 := by
  have e1 := ext_exec ha i hs
  rw [exec_bind] at hc
  exact CF.split e1.len (ext_exec hf i e1.sw) hc

/-- A plain word: neither a jump to a bytecode pc nor a guard. -/
theorem Cd.plain {i : JIn} {q : Nat} {s : JS} {k : Nat} (hc : Cd i q s k) (hf : ∀ t, (k, t) ∉ s.fix)
    (hg : k ∉ s.guards) : (compile i).buf[k]? = some (s.buf.getD k 0) := by
  rw [← hc.2.2.2 hf hg, List.getElem?_eq_getElem hc.1]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc.1]

/-- The word appended last by `put`. -/
theorem CF.put {i : JIn} {q : Nat} {s s' : JS} {w : W} (hs : StW s)
    (e : s' = { s with buf := s.buf ++ [w] }) (hc : CF i q s s') :
    (compile i).buf[s.buf.length]? = some w := by
  subst e
  have := (hc.2 s.buf.length (Nat.le_refl _) (by simp)).plain
    (fun t h => Nat.lt_irrefl _ (hs.1.1 _ h)) (fun h => Nat.lt_irrefl _ (hs.2 _ h))
  simpa [List.getD_eq_getElem?_getD] using this

/-! ## The code of a step -/

theorem retB_retB (w : W) (o1 o2 : Int) : retB (retB w o1) o2 = retB w o2 := by
  simp only [retB, encB]; generalize BitVec.ofInt 13 o1 = b1; generalize BitVec.ofInt 13 o2 = b2
  unfold W; bv_decide

theorem retJ_retJ (w : W) (o1 o2 : Int) : retJ (retJ w o1) o2 = retJ w o2 := by
  simp only [retJ, encJ]; generalize BitVec.ofInt 21 o1 = b1; generalize BitVec.ofInt 21 o2 = b2
  unfold W; bv_decide

@[simp] theorem patchW_patchW (w : W) (o1 o2 : Int) : patchW (patchW w o1) o2 = patchW w o2 := by
  by_cases h : w &&& 0x7f = 0x63
  · have e1 : patchW w o1 = retB w o1 := if_pos h
    have e2 : patchW w o2 = retB w o2 := if_pos h
    have e3 : patchW (retB w o1) o2 = retB (retB w o1) o2 := if_pos (by rw [retB_opc]; exact h)
    rw [e1, e3, e2, retB_retB]
  · have e1 : patchW w o1 = retJ w o1 := if_neg h
    have e2 : patchW w o2 = retJ w o2 := if_neg h
    have e3 : patchW (retJ w o1) o2 = retJ (retJ w o1) o2 := if_neg (by rw [retJ_opc]; exact h)
    rw [e1, e3, e2, retJ_retJ]

theorem clearPcMap_failed (i : JIn) (a n : Nat) (s : JS) :
    (exec (clearPcMap a n) i s).2.failed = s.failed := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    simp only [clearPcMap, exec_bind, exec_setPcMap]
    exact ih (a + 1) _

theorem genStub_nil (pc : Nat) (i : JIn) (s : JS) (h : s.guards = []) :
    (exec (genStub pc) i s).2 = s := by
  simp [genStub, exec_bind, exec_get, h]

theorem liCode_short (rd : Nat) (v : Int) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    (liCode rd v).length ≤ 2 := by
  rw [liCode]; split
  · simp
  · rw [if_pos ⟨h1, h2⟩]; split <;> simp

/-- The step of the main loop at a reachable instruction. -/
theorem traj_succ_eq (i : JIn) (m : Nat) (hpc : (traj i m).1 < i.fc.len)
    (hd : ¬i.fc.depthAt (traj i m).1 < 0) :
    let S := (postStub (traj i m).1 i (traj i m).2).2
    (traj i (m + 1)).2.buf = S.buf ∧ (traj i (m + 1)).2.fix = S.fix ∧
    (traj i (m + 1)).2.failed = S.failed ∧
    (traj i (m + 1)).1 = (traj i m).1 + opSize (i.fc.byte (traj i m).1) +
      (postStub (traj i m).1 i (traj i m).2).1 := by
  intro S
  simp only [traj, if_pos hpc, genStep_exec, if_neg hd]
  exact ⟨(clearPcMap_fix ..).2, (clearPcMap_fix ..).1, clearPcMap_failed .., (Nat.add_assoc _ _ _).symm⟩

/-- **The code of a step** at a reachable instruction: the code of `genInsn` (by `CF`) and, if
there are guards, the jump over the deopt stub and the stub. `N` is where the next step's code
starts. -/
theorem step_code {i : JIn} (hok : (compile i).failed = false) (m : Nat)
    (hpc : (traj i m).1 < i.fc.len) (hpc32 : (traj i m).1 < 2 ^ 31)
    (hd : ¬i.fc.depthAt (traj i m).1 < 0) :
    let pc := (traj i m).1
    let s0 := preInsn pc i (traj i m).2
    let S1 := (exec (genInsn pc (i.fc.byte pc) (i.fc.depthAt pc)) i s0).2
    let N := (traj i (m + 1)).2.buf.length
    let l0 := liCode T0 pc
    let l1 := liCode T1 (i.fc.depthAt pc)
    StW s0 ∧ Ext s0 S1 ∧ CF i (S1.buf.length + 1) s0 S1 ∧
    s0.buf.length = (traj i m).2.buf.length ∧
    (S1.guards = [] → S1.buf.length = N) ∧
    (S1.guards ≠ [] → N = S1.buf.length + 1 + l0.length + l1.length + 1 ∧
      l0.length ≤ 2 ∧ l1.length ≤ 2 ∧
      -(2 ^ 20) ≤ poff (N - 1) (proCode i).length ∧ poff (N - 1) (proCode i).length < 2 ^ 20 ∧
      Seg (compile i).buf S1.buf.length
        (encJ (poff S1.buf.length N) ZERO :: l0 ++ l1 ++ [encJ (poff (N - 1) (proCode i).length) ZERO])) := by
  intro pc s0 S1 N l0 l1
  have hd' : ¬i.fc.depthAt pc < 0 := hd
  have hp' : pc < 2 ^ 31 := hpc32
  have hdb := depthAt_lt i.fc pc
  obtain ⟨hf0, hb0⟩ := preInsn_fix pc i (traj i m).2
  have hw := traj_fixW i m
  have hg0 : s0.guards = [] := by simp only [s0, preInsn]
  have hs0 : StW s0 := ⟨by show FixC 0 0 _ _; rw [hf0, hb0]; exact hw, by simp [hg0]⟩
  have he : Ext s0 S1 := triple_exec (genInsn_spec pc _ _ (snapE s0) (by simp [snapE])) i s0 (Ext.refl hs0)
  have hs1 := he.sw
  obtain ⟨tb, tf, tfl, -⟩ := traj_succ_eq i m hpc hd
  have hfl := traj_failed hok (m + 1)
  have hcl := compile_len i (m + 1)
  have hde : S1.deoptExit = (proCode i).length := by
    rw [he.1.2.2.2.1]
    show s0.deoptExit = _
    have : s0.deoptExit = (traj i m).2.deoptExit := by simp only [s0, preInsn]; split <;> rfl
    rw [this, (traj_exits i m).1, startState_eq]
  have hdl : -2 ^ 63 ≤ i.fc.depthAt pc ∧ i.fc.depthAt pc < 2 ^ 63 := by omega
  have hl0 : l0.length ≤ 2 := liCode_short _ _ (by omega) (by omega)
  have hl1 : l1.length ≤ 2 := liCode_short _ _ (by omega) (by omega)
  -- the state after the stub
  by_cases hg : S1.guards = []
  · have e2 : (postStub pc i (traj i m).2).2 = S1 := genStub_nil pc i S1 hg
    rw [e2] at tb tf tfl
    refine ⟨hs0, he, ⟨by rw [← tfl]; exact hfl, fun k hk1 hk2 => ?_⟩, by rw [hb0], fun _ => by simp only [N, tb],
      fun h => absurd hg h⟩
    have hk3 : k < (traj i (m + 1)).2.buf.length := by rw [tb]; exact hk2
    obtain ⟨c1, c2⟩ := final_code i hok (m + 1) k hk3
    rw [tb, tf] at c1 c2
    refine ⟨Nat.lt_of_lt_of_le hk3 hcl, c1, fun _ h => by rw [hg] at h; simp at h, fun h _ => c2 h⟩
  · obtain ⟨g1, g2, g3, g4⟩ := genStub_exec pc i S1 hg hs1.2 (by omega) hdl.1 hdl.2
    have e2 : (postStub pc i (traj i m).2).2 = (exec (genStub pc) i S1).2 := rfl
    rw [e2] at tb tf tfl
    rw [tfl] at hfl
    obtain ⟨g0, g5, g6, g7, g8⟩ := g4 hfl
    have hfix : (exec (genStub pc) i S1).2.fix = S1.fix := by rw [g1]
    rw [hfix] at tf
    have hN : N = S1.buf.length + 1 + l0.length + l1.length + 1 := by simp only [N, tb, g2]; rfl
    refine ⟨hs0, he, ⟨g0, fun k hk1 hk2 => ?_⟩, by rw [hb0], fun h => absurd h hg, fun _ => ⟨hN, hl0, hl1, ?_⟩⟩
    · have hk3 : k < (traj i (m + 1)).2.buf.length := by rw [tb, g2]; omega
      obtain ⟨c1, c2⟩ := final_code i hok (m + 1) k hk3
      rw [tb, tf] at c1 c2
      refine ⟨Nat.lt_of_lt_of_le hk3 hcl, fun t ht => ?_, fun hn hk => ?_, fun hn hk => ?_⟩
      · obtain ⟨d1, d2, d3⟩ := c1 t ht
        by_cases hkg : k ∈ S1.guards
        · rw [(g5 k hkg).2] at d2 d3
          rw [patchOk_patchW] at d2; rw [patchW_patchW] at d3
          exact ⟨d1, d2, d3⟩
        · rw [g3 k hkg hk2] at d2 d3; exact ⟨d1, d2, d3⟩
      · rw [c2 hn, (g5 k hk).2]; exact ⟨(g5 k hk).1, rfl⟩
      · rw [c2 hn, g3 k hk hk2]
    · rw [hde] at g6 g7 g8
      have hN1 : N - 1 = S1.buf.length + 1 + l0.length + l1.length := by omega
      rw [hN1]
      refine ⟨g6, g7, ?_⟩
      have g8' : Seg (traj i (m + 1)).2.buf S1.buf.length
          (encJ (poff S1.buf.length N) ZERO :: l0 ++ l1 ++
            [encJ (poff (S1.buf.length + 1 + l0.length + l1.length) (proCode i).length) ZERO]) := by
        rw [tb, hN]; exact g8
      refine seg_traj (n := m + 1) hok g8' ?_ (fun k t h => by rw [tf] at h; exact Or.inl (hs1.1.1 _ h))
      have : (traj i (m + 1)).2.buf.length = N := rfl
      rw [this]
      simp only [List.length_cons, List.length_append, List.length_nil]
      omega

end JuicySteak.Jit
