import SafeJIT.X86.Jit.XG.InsnModel
import SafeJIT.X86.Jit.XFinal

/-! # `genStep` in closed form (for `gen_step`, `XG/GenStep`) -/

set_option linter.unusedSimpArgs false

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

/-! ## `genBody` in stages (for `gen_step`'s code after the loop head) -/

/-- The clamped count of top slots the op can take pending (`genBody`'s `keep`). -/
def xgsKeepC (k : Int) : Int :=
  if (if k < 0 then 0 else k) > ((NPOOL - 2 : Nat) : Int) then ((NPOOL - 2 : Nat) : Int)
  else if k < 0 then 0 else k

theorem xgsKeepC_nonneg (k : Int) : 0 ≤ xgsKeepC k := by
  unfold xgsKeepC; simp only [NPOOL]; repeat' split
  all_goals omega

theorem xgsKeepC_le (k : Int) : xgsKeepC k ≤ 2 := by
  unfold xgsKeepC; simp only [NPOOL]; repeat' split
  all_goals omega

theorem xgsKeepC_le' (k : Int) (hk : 0 ≤ k) : xgsKeepC k ≤ k := by
  unfold xgsKeepC; simp only [NPOOL]; repeat' split
  all_goals omega

theorem xgsKeepC_neg (k : Int) (hk : k < 0) : xgsKeepC k = 0 := by
  unfold xgsKeepC; simp only [NPOOL]; repeat' split
  all_goals omega

/-- After the op's code (from `t`, the state after the snapshot): `genInsn`, the reset of `pb`
of a non-virtual op, the flush before a following merge point and the stub. -/
def xgsB3 (i : JIn) (pc op : Nat) (d : Int) (t : JS) : Nat × JS :=
  let r := jexec (genInsn pc op d) i t
  let t6 := if !r.2.virt then { r.2 with pb := INT_MAX } else r.2
  let nx := pc + opSize op + r.1
  let t7 := if nx < i.fc.len ∧ i.tgts.getD nx 0 ≠ 0 then (jexec (flushBelow (i.fc.depthAt nx)) i t6).2
    else t6
  (r.1, (jexec (genStub pc) i t7).2)

/-- The snapshot of the pending slots (`spb := pb`, then `snapN`). -/
def xgsSnap (i : JIn) (d : Int) (t : JS) : JS :=
  (jexec (snapN t.pb (min (d - t.pb).toNat NPOOL)) i { t with spb := t.pb }).2

theorem xgs_jb {α β} (m : JM α) (k : α → JM β) (i : JIn) (s : JS) :
    jexec (m >>= k) i s = jexec (k (jexec m i s).1) i (jexec m i s).2 := by exact jexec_bind m k i s
theorem xgs_jr (i : JIn) (s : JS) : jexec (read : JM JIn) i s = (i, s) := by exact jexec_read i s
theorem xgs_jg (i : JIn) (s : JS) : jexec (get : JM JS) i s = (s, s) := by exact jexec_get i s
theorem xgs_jp {α} (a : α) (i : JIn) (s : JS) : jexec (pure a : JM α) i s = (a, s) := by exact jexec_pure a i s
theorem xgs_jm (g : JS → JS) (i : JIn) (s : JS) :
    jexec (modify g) i s = ((), g s) := by exact jexec_modify' g i s

theorem xgs_virtKeep_eq (pc op : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (virtKeep pc op d) i s = ((jexec (virtKeep pc op d) i s).1, s) ∧
    ((jexec (virtKeep pc op d) i s).1 = -1 ∨ (jexec (virtKeep pc op d) i s).1 = d ∨
      ((jexec (virtKeep pc op d) i s).1 = 1 ∧ (op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE)) ∨
      ((jexec (virtKeep pc op d) i s).1 = 2 ∧ isBinop op)) := by
  rw [virtKeep]
  simp only [xgs_jb, xgs_jr]
  repeat' split
  all_goals simp only [stypeAt, xgs_jb, xgs_jg, xgs_jp, true_and]
  all_goals first
    | simp only [true_or, or_true]
    | (split <;> simp_all)
    | simp_all

theorem xgs_genBody (pc op : Nat) (d : Int) (i : JIn) (u : JS) :
    jexec (genBody pc op d) i u =
      xgsB3 i pc op d (xgsSnap i d (jexec (flushBelow (d - xgsKeepC (jexec (virtKeep pc op d) i u).1)) i
        { u with virt := decide (0 ≤ (jexec (virtKeep pc op d) i u).1) }).2) := by
  have e := (xgs_virtKeep_eq pc op d i u).1
  rw [genBody]
  simp only [xgs_jb, xgs_jr, xgs_jg, xgs_jm]
  generalize jexec (virtKeep pc op d) i u = K at e ⊢
  obtain ⟨k, K⟩ := K
  have e2 := (Prod.mk.inj e).2; subst e2
  dsimp only
  rw [show (if (if k < 0 then 0 else k) > ((NPOOL - 2 : Nat) : Int) then
      ((NPOOL - 2 : Nat) : Int) else if k < 0 then 0 else k) = xgsKeepC k from rfl]
  rw [xgsB3, xgsSnap]
  generalize (jexec (flushBelow (d - xgsKeepC k)) i { K with virt := decide (0 ≤ k) }).2 = F
  generalize (jexec (snapN F.pb (min (d - F.pb).toNat NPOOL)) i { F with spb := F.pb }).2 = P
  generalize jexec (genInsn pc op d) i P = r
  obtain ⟨x, S1⟩ := r
  dsimp only
  by_cases h1 : (!S1.virt) = true
  · rw [if_pos h1, if_pos h1]
    simp only [xgs_jb, xgs_jr, xgs_jg, xgs_jm, xgs_jp]
    by_cases h2 : pc + opSize op + x < i.fc.len ∧ i.tgts.getD (pc + opSize op + x) 0 ≠ 0
    · rw [if_pos h2, if_pos h2]; simp only [xgs_jb, xgs_jp]
    · rw [if_neg h2, if_neg h2]; simp only [xgs_jb, xgs_jp]
  · rw [if_neg h1, if_neg h1]
    simp only [xgs_jb, xgs_jr, xgs_jg, xgs_jm, xgs_jp]
    by_cases h2 : pc + opSize op + x < i.fc.len ∧ i.tgts.getD (pc + opSize op + x) 0 ≠ 0
    · rw [if_pos h2, if_pos h2]; simp only [xgs_jb, xgs_jp]
    · rw [if_neg h2, if_neg h2]; simp only [xgs_jb, xgs_jp]

theorem xgs_snapN_snoc (k c : Nat) (i : JIn) (s : JS) :
    (jexec (snapN k (c + 1)) i s).2 =
      { (jexec (snapN k c) i s).2 with
        spk := (jexec (snapN k c) i s).2.spk.set (k + c - s.pb) (s.pkind.getD (k + c) 0),
        spa := (jexec (snapN k c) i s).2.spa.set (k + c - s.pb) (s.parg.getD (k + c) 0) } := by
  induction c generalizing k s with
  | zero => simp only [snapN, jexec_bind, jexec_modify', jexec_pure, Nat.add_zero]
  | succ c ih =>
    have h1 : ∀ c', (jexec (snapN k (c' + 1)) i s).2 = (jexec (snapN (k + 1) c') i
        { s with spk := s.spk.set (k - s.pb) (s.pkind.getD k 0),
                 spa := s.spa.set (k - s.pb) (s.parg.getD k 0) }).2 := fun _ => rfl
    rw [h1 (c + 1), h1 c, ih, show k + 1 + c = k + (c + 1) by omega]

theorem xgs_snapN_st (k c : Nat) (i : JIn) (s : JS) :
    ∃ a b, (jexec (snapN k c) i s).2 = { s with spk := a, spa := b } := by
  induction c with
  | zero => exact ⟨s.spk, s.spa, by rw [snapN, xgs_jp]⟩
  | succ c ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨a.set (k + c - s.pb) (s.pkind.getD (k + c) 0), b.set (k + c - s.pb) (s.parg.getD (k + c) 0), ?_⟩
    rw [xgs_snapN_snoc, h]

end SafeJIT.X86.Jit
