import SafeJITX86.Jit.XJcIterTL
import SafeJITX86.Jit.XFinal
import SafeJITX86.Jit.XStart

/-!
# Model facts for one iteration of `jit_compile`'s main loop

* `xjiClr`: the pc map after `clearPcMap`, cleared one entry at a time (as the machine loop does);
* the type arrays keep their lengths along the trajectory (`xji_traj_TL`);
* the trajectory stays on the linear decoding of the code, within the code (`xji_traj_walk`).
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep
open Std.Do

theorem xji_triple {α} {m : JM α} {P : JIn → JS → Prop} {Q : α → JIn → JS → Prop}
    (h : ⦃fun i s => ⌜P i s⌝⦄ m ⦃⇓ r i s => ⌜Q r i s⌝⦄) (i : JIn) (s : JS) (hs : P i s) :
    Q (jexec m i s).1 i (jexec m i s).2 := by
  have := h i s hs
  simp [wp] at this
  exact this

/-! ## Clearing the pc map -/

/-- The pc map with the `n` entries from `a` set to `-1`, in order. -/
def xjiClr (P : List Int) (a : Nat) : Nat → List Int
  | 0 => P
  | n + 1 => xjiClr (P.set a (-1)) (a + 1) n

theorem xjexec_clearPcMap_eq (a n : Nat) (i : JIn) (s : JS) :
    (jexec (clearPcMap a n) i s).2 = { s with pcMap := xjiClr s.pcMap a n } := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    simp only [clearPcMap, jexec_bind, xjexec_setPcMap, xjiClr]
    exact ih (a + 1) _

theorem xjiClr_snoc (P : List Int) (a n : Nat) :
    xjiClr P a (n + 1) = (xjiClr P a n).set (a + n) (-1) := by
  induction n generalizing P a with
  | zero => rfl
  | succ n ih =>
    rw [xjiClr, ih, xjiClr]
    congr 1; omega

@[simp] theorem xjiClr_length (P : List Int) (a n : Nat) : (xjiClr P a n).length = P.length := by
  induction n generalizing P a with
  | zero => rfl
  | succ n ih => simp [xjiClr, ih]

/-! ## The type arrays keep their lengths -/

theorem xji_TL_jexec {α} {m : JM α} (h : ⦃fun i s => ⌜XJiTL i s⌝⦄ m ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄)
    (i : JIn) (s : JS) (hs : XJiTL i s) : XJiTL i (jexec m i s).2 :=
  xji_triple (Q := fun _ i s => XJiTL i s) h i s hs

theorem xji_TL_fa (i : JIn) (s : JS) : XJiTL i (xjFaState i s) := by
  simp [XJiTL, xjFaState]

theorem xji_TL_start (i : JIn) : XJiTL i (xjStart i) := by
  rw [xjStart_eq]; simp [XJiTL, xjFaState]

theorem xji_TL_preInsn (pc : Nat) (i : JIn) (s : JS) (h : XJiTL i s) : XJiTL i (xjPreInsn pc i s) := by
  simp only [xjPreInsn]; split
  · simp [XJiTL, xjFaState]
  · simpa [XJiTL] using h

theorem xji_genInsn_res (pc op : Nat) (d : Int) (i : JIn) (s : JS) (h : XJiTL i s) :
    XJiTL i (jexec (genInsn pc op d) i s).2 ∧ ((jexec (genInsn pc op d) i s).1 = 0 ∨
      (pc + opSize op < i.fc.len ∧
        (jexec (genInsn pc op d) i s).1 = opSize (i.fc.byte (pc + opSize op)))) :=
  xji_triple (P := fun i' s => i' = i ∧ XJiTL i' s) (XJiTL.genInsn_spec pc op d i) i s ⟨rfl, h⟩

theorem xji_TL_postStub (pc : Nat) (i : JIn) (s : JS) (h : XJiTL i s) :
    XJiTL i (xjPostStub pc i s).2 :=
  xji_TL_jexec (XJiTL.genStub_spec pc) i _
    (xji_genInsn_res pc _ _ i _ (xji_TL_preInsn pc i s h)).1

theorem xji_postStub_res (pc : Nat) (i : JIn) (s : JS) (h : XJiTL i s) :
    (xjPostStub pc i s).1 = 0 ∨ (pc + opSize (i.fc.byte pc) < i.fc.len ∧
      (xjPostStub pc i s).1 = opSize (i.fc.byte (pc + opSize (i.fc.byte pc)))) :=
  (xji_genInsn_res pc _ _ i _ (xji_TL_preInsn pc i s h)).2

theorem xji_TL_genStep (pc : Nat) (i : JIn) (s : JS) (h : XJiTL i s) :
    XJiTL i (jexec (genStep pc) i s).2 := by
  rw [xjexec_genStep]; split
  · rw [xjexec_clearPcMap_eq]; exact h
  · rw [xjexec_clearPcMap_eq]; exact xji_TL_postStub pc i s h

theorem xji_traj_TL (i : JIn) (n : Nat) : XJiTL i (xjTraj i n).2 := by
  induction n with
  | zero => exact xji_TL_start i
  | succ n ih =>
    simp only [xjTraj]; split
    · exact xji_TL_genStep _ i _ ih
    · exact ih

/-! ## The trajectory walks the code -/

/-- The number of bytecode bytes a step consumes: the instruction, or the instruction and the
conditional jump fused into it. -/
theorem xji_genStep_size (pc : Nat) (i : JIn) (s : JS) (h : XJiTL i s) :
    (jexec (genStep pc) i s).1.1 = opSize (i.fc.byte pc) ∨
      (pc + opSize (i.fc.byte pc) < i.fc.len ∧ (jexec (genStep pc) i s).1.1 =
        opSize (i.fc.byte pc) + opSize (i.fc.byte (pc + opSize (i.fc.byte pc)))) := by
  rw [xjexec_genStep]; split
  · exact .inl rfl
  · rcases xji_postStub_res pc i s h with h0 | ⟨h1, h2⟩
    · left; simp [h0]
    · right; exact ⟨h1, by simp [h2]⟩

theorem xji_genStep_walk {i : JIn} (hW : i.fc.WalkWF) {pc : Nat} (s : JS) (hs : XJiTL i s)
    (hwk : i.fc.Walk pc) (hpc : pc < i.fc.len) :
    pc + (jexec (genStep pc) i s).1.1 ≤ i.fc.len ∧
      (pc + (jexec (genStep pc) i s).1.1 < i.fc.len →
        i.fc.Walk (pc + (jexec (genStep pc) i s).1.1)) := by
  rcases xji_genStep_size pc i s hs with e | ⟨h1, e⟩ <;> rw [e]
  · exact ⟨(hW pc hwk hpc).2.1, fun _ => hwk.step hpc⟩
  · have w1 := hwk.step hpc
    have := (hW _ w1 h1).2.1
    refine ⟨by omega, fun _ => ?_⟩
    have := w1.step h1; rwa [Nat.add_assoc] at this

theorem xji_traj_walk {i : JIn} (hW : i.fc.WalkWF) (n : Nat) (h : (xjTraj i n).1 < i.fc.len) :
    i.fc.Walk (xjTraj i n).1 := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    simp only [xjTraj] at h ⊢
    by_cases hc : (xjTraj i n).1 < i.fc.len
    · rw [if_pos hc] at h ⊢; exact (xji_genStep_walk hW _ (xji_traj_TL i n) (ih hc) hc).2 h
    · rw [if_neg hc] at h ⊢; exact ih h

/-- A step from a pc in the code ends within the code. -/
theorem xji_traj_next_le {i : JIn} (hW : i.fc.WalkWF) (n : Nat) (h : (xjTraj i n).1 < i.fc.len) :
    (xjTraj i (n + 1)).1 ≤ i.fc.len := by
  simp only [xjTraj, if_pos h]
  exact (xji_genStep_walk hW _ (xji_traj_TL i n) (xji_traj_walk hW n h) h).1

end SafeJIT.X86.Jit
