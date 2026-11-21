import SafeJITX86.Jit.XG.InsnModel
import SafeJITX86.Jit.XFinal

/-! # `genStep` in closed form (for `gen_step`, `XG/GenStep`) -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- The pc map after `clearPcMap a n`, cleared one entry at a time. -/
def xgsClr (P : List Int) (a : Nat) : Nat → List Int
  | 0 => P
  | n + 1 => xgsClr (P.set a (-1)) (a + 1) n

theorem jexec_setPcMap (pc : Nat) (v : Int) (i : JIn) (s : JS) :
    jexec (setPcMap pc v) i s = ((), { s with pcMap := s.pcMap.set pc v }) := rfl

theorem jexec_clearPcMap (a n : Nat) (i : JIn) (s : JS) :
    jexec (clearPcMap a n) i s = ((), { s with pcMap := xgsClr s.pcMap a n }) := by
  induction n generalizing a s with
  | zero => rfl
  | succ n ih =>
    simp only [clearPcMap, jexec_bind, jexec_setPcMap, xgsClr]
    exact ih (a + 1) _

theorem xgsClr_snoc (P : List Int) (a n : Nat) :
    xgsClr P a (n + 1) = (xgsClr P a n).set (a + n) (-1) := by
  induction n generalizing P a with
  | zero => rfl
  | succ n ih =>
    rw [xgsClr, ih, xgsClr]
    congr 1; omega

@[simp] theorem xgsClr_length (P : List Int) (a n : Nat) : (xgsClr P a n).length = P.length := by
  induction n generalizing P a with
  | zero => rfl
  | succ n ih => simp [xgsClr, ih]


/-- `genStep pc` when `pc` is unreachable. -/
theorem xgs_m_unr (pc : Nat) (i : JIn) (s : JS) (hd : i.fc.depthAt pc < 0) :
    (jexec (genStep pc) i s).1.1 = opSize (i.fc.byte pc) ∧
    (jexec (genStep pc) i s).2 =
      { s with pcMap := xgsClr (s.pcMap.set pc (-1)) (pc + 1) (opSize (i.fc.byte pc) - 1) } := by
  rw [xjexec_genStep, if_pos hd, jexec_clearPcMap]
  exact ⟨rfl, rfl⟩

/-- `genStep pc` when `pc` is reachable (`xjPostStub`: after `genInsn` and `genStub`). -/
theorem xgs_m_reach (pc : Nat) (i : JIn) (s : JS) (hd : ¬ i.fc.depthAt pc < 0) :
    (jexec (genStep pc) i s).1.1 = opSize (i.fc.byte pc) + (xjPostStub pc i s).1 ∧
    (jexec (genStep pc) i s).2 =
      let t := (xjPostStub pc i s).2
      { t with pcMap := xgsClr t.pcMap (pc + 1) (opSize (i.fc.byte pc) + (xjPostStub pc i s).1 - 1) } := by
  rw [xjexec_genStep, if_neg hd, jexec_clearPcMap]
  exact ⟨rfl, rfl⟩

/-- `genInsn` returns `0`, or the size of the conditional jump fused into it (the next
instruction). -/
theorem xgs_insn_res (pc op : Nat) (d : Int) (i : JIn) (s : JS) (hop : op < 45) :
    (jexec (genInsn pc op d) i s).1 = 0 ∨
      (pc + opSize op < i.fc.len ∧ (jexec (genInsn pc op d) i s).1 = opSize (i.fc.byte (pc + opSize op))) := by
  by_cases hfb : collectsFeedback op ∧ fbAt i pc = 0
  · left; rw [xgins_m_fb pc op d i s hfb]
  have : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ (8 ≤ op ∧ op ≤ 26) ∨
      (27 ≤ op ∧ op ≤ 32) ∨ op = 33 ∨ (op = 34 ∨ op = 35) ∨ op = 36 ∨ op = 37 ∨ op = 38 ∨ op = 39 ∨
      op = 40 ∨ op = 41 ∨ (42 ≤ op ∧ op ≤ 44) := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hb | hu | rfl | hc | rfl | rfl | rfl | rfl |
    rfl | rfl | ho
  · left; rw [xgins_m_const pc d i s hfb]
  · left; rw [xgins_m_pop pc d i s hfb]
  · left; rw [xgins_m_dup pc d i s hfb]
  · left; rw [xgins_m_dup2 pc d i s hfb]
  · left; rw [xgins_m_getLocal pc d i s hfb]
  · left; rw [xgins_m_setLocal pc d i s hfb]
  · left; rw [xgins_m_getGlobal pc d i s hfb]
  · left; rw [xgins_m_setGlobal pc d i s hfb]
  · by_cases hf : isCompare op ∧ pc + opSize op < i.fc.len ∧
        (i.fc.byte (pc + opSize op) = 34 ∨ i.fc.byte (pc + opSize op) = 35) ∧ i.tgts.getD (pc + opSize op) 0 = 0
    · right; rw [xgins_m_fused pc d i s op hb hfb hf]; exact ⟨hf.2.1, rfl⟩
    · left; rw [xgins_m_binop pc d i s op hb hfb hf]
  · left; rw [xgins_m_unop pc d i s op hu hfb]
  · left; rw [xgins_m_jmp pc d i s hfb]
  · left; rw [xgins_m_cond pc d i s op hc hfb]
  · left; rw [xgins_m_call pc d i s hfb]
  · left; rw [xgins_m_return pc d i s hfb]
  · left; rw [xgins_m_newArray pc d i s hfb]
  · left; rw [xgins_m_getElem pc d i s hfb]
  · left; rw [xgins_m_setElem pc d i s hfb]
  · left; rw [xgins_m_getLength pc d i s hfb]
  · left; rw [xgins_m_obj pc d i s op ho hfb]


/-! `genBody` returns what `genInsn` returns. -/

def XgsRC (m : JM Nat) (e : Nat) : Prop := ∀ i s, (jexec m i s).1 = e
def XgsRI (pc op : Nat) (d : Int) (m : JM Nat) : Prop :=
  ∀ i s, ∃ t, (jexec m i s).1 = (jexec (genInsn pc op d) i t).1

theorem xgs_rc_pure (e : Nat) : XgsRC (pure e) e := fun _ _ => rfl
theorem xgs_rc_bind {α} {e : Nat} {x : JM α} {k : α → JM Nat} (h : ∀ a, XgsRC (k a) e) :
    XgsRC (x >>= k) e := fun i _ => h _ i _
theorem xgs_ri_bind {α} {pc op d} {x : JM α} {k : α → JM Nat} (h : ∀ a, XgsRI pc op d (k a)) :
    XgsRI pc op d (x >>= k) := fun i _ => h _ i _
theorem xgs_ri_insn {pc op d} {k : Nat → JM Nat} (h : ∀ e, XgsRC (k e) e) :
    XgsRI pc op d (genInsn pc op d >>= k) := fun i s => ⟨s, by rw [jexec_bind]; exact h _ i _⟩

theorem xgs_rc_ite {e : Nat} {c : Prop} [Decidable c] {a b : JM Nat} (ha : XgsRC a e) (hb : XgsRC b e) :
    XgsRC (if c then a else b) e := by split <;> assumption

theorem xgs_body_res (pc op : Nat) (d : Int) (i : JIn) (s : JS) :
    ∃ t, (jexec (genBody pc op d) i s).1 = (jexec (genInsn pc op d) i t).1 := by
  revert i s
  show XgsRI pc op d _
  unfold genBody
  repeat' (first
    | refine xgs_ri_insn (fun _ => ?_)
    | refine xgs_ri_bind (fun _ => ?_)
    | refine xgs_rc_bind (fun _ => ?_)
    | exact xgs_rc_pure _
    | refine xgs_rc_ite ?_ ?_
    | (intro _)
    | dsimp only)

end SafeJIT.X86.Jit
