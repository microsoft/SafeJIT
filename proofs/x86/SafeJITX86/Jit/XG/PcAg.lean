import SafeJITX86.Jit.XG.PcObl
import SafeJITX86.Jit.XG.StepModel
import SafeJITX86.Jit.XPcMap

/-! # `compile` from an uninitialized `pc_map` and type tables

The main loop writes every `pc_map` entry before `genFixups` reads it, so `compileM` run from a
state with any `pc_map` of the right length (and any type tables, which `forgetAll` overwrites)
gives `compile i` (`xjc_compileM_garbage`). -/

namespace SafeJIT.X86.Jit

/-- `P` and `Q` have the same length and agree below `n`. -/
def PAg (n : Nat) (P Q : List Int) : Prop := P.length = Q.length ∧ ∀ j < n, P[j]? = Q[j]?

theorem PAg.set {n : Nat} {P Q : List Int} (h : PAg n P Q) (a : Nat) (v : Int) :
    PAg n (P.set a v) (Q.set a v) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  simp only [List.getElem?_set, h.1, h.2 j hj]

theorem PAg.set_succ {n : Nat} {P Q : List Int} (h : PAg n P Q) (v : Int) :
    PAg (n + 1) (P.set n v) (Q.set n v) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  by_cases hjn : j = n
  · subst hjn; simp [List.getElem?_set, h.1]
  · simp only [List.getElem?_set, h.1, h.2 j (by omega)]

theorem PAg.mono {n m : Nat} {P Q : List Int} (h : PAg n P Q) (hm : m ≤ n) : PAg m P Q :=
  ⟨h.1, fun j hj => h.2 j (by omega)⟩

theorem PAg.pmSets {n : Nat} {P Q : List Int} (h : PAg n P Q) :
    ∀ w : List (Nat × Int), PAg n (Jit.pmSets w P) (Jit.pmSets w Q)
  | [] => h
  | x :: w => by
    show PAg n (Jit.pmSets w (P.set x.1 x.2)) (Jit.pmSets w (Q.set x.1 x.2))
    exact PAg.pmSets (h.set x.1 x.2) w

theorem PAg.clr {n : Nat} {P Q : List Int} (h : PAg n P Q) (a k : Nat) (ha : a ≤ n) :
    PAg (max n (a + k)) (xgsClr P a k) (xgsClr Q a k) := by
  induction k generalizing P Q a n with
  | zero => simpa [xgsClr, Nat.max_eq_left ha] using h
  | succ k ih =>
    by_cases hn : a = n
    · subst hn
      have := ih (h.set_succ (-1)) (a + 1) (by omega)
      simp only [xgsClr]
      exact this.mono (by omega)
    · have := ih (h.set a (-1)) (a + 1) (by omega)
      simp only [xgsClr]
      exact this.mono (by omega)

theorem PAg.eq {n : Nat} {P Q : List Int} (h : PAg n P Q) (hn : P.length ≤ n) : P = Q := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < n
  · exact h.2 j hj
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [← h.1]; omega)]

theorem PObl.ag {α} {m : JM α} (hm : PObl m) {n : Nat} (i : JIn) (s : JS) {Q : List Int}
    (h : PAg n s.pcMap Q) : ∃ Q', PAg n (jexec m i s).2.pcMap Q' ∧
      jexec m i { s with pcMap := Q } = ((jexec m i s).1, { (jexec m i s).2 with pcMap := Q' }) := by
  obtain ⟨w, hw⟩ := hm i s
  have h0 := hw s.pcMap
  refine ⟨pmSets w Q, ?_, hw Q⟩
  have : (jexec m i s).2.pcMap = pmSets w s.pcMap := by
    conv => lhs; rw [show s = { s with pcMap := s.pcMap } from rfl, h0]
  rw [this]; exact h.pmSets w

/-- One step of the main loop, from `pc_map`s that agree below `pc`, agrees below the next pc. -/
theorem xjag_genStep (pc : Nat) (i : JIn) (s : JS) {Q : List Int} (h : PAg pc s.pcMap Q) :
    ∃ Q', PAg (pc + (jexec (genStep pc) i s).1.1) (jexec (genStep pc) i s).2.pcMap Q' ∧
      jexec (genStep pc) i { s with pcMap := Q } =
        ((jexec (genStep pc) i s).1, { (jexec (genStep pc) i s).2 with pcMap := Q' }) := by
  by_cases hd : i.fc.depthAt pc < 0
  · rw [xjexec_genStep, xjexec_genStep, if_pos hd, if_pos hd, jexec_clearPcMap, jexec_clearPcMap]
    refine ⟨_, ?_, rfl⟩
    have := (h.set_succ (-1)).clr (pc + 1) (Sep.opSize (i.fc.byte pc) - 1) (by omega)
    exact this.mono (by simp only [Sep.opSize]; omega)
  · -- the state before `genInsn`
    have hpi : ∃ Q1, PAg (pc + 1) (xjPreInsn pc i s).pcMap Q1 ∧
        xjPreInsn pc i { s with pcMap := Q } = { xjPreInsn pc i s with pcMap := Q1 } := by
      unfold xjPreInsn xjFaState
      by_cases ht : i.tgts.getD pc 0 ≠ 0
      · simp only [if_pos ht]
        exact ⟨_, ((h.set_succ (-1)).set _ _), rfl⟩
      · simp only [if_neg ht]
        exact ⟨_, ((h.set_succ (-1)).set _ _), rfl⟩
    obtain ⟨Q1, h1, e1⟩ := hpi
    have hpb : ∃ Q2, PAg (pc + 1) (xjPreBody pc i s).pcMap Q2 ∧
        xjPreBody pc i { s with pcMap := Q } = { xjPreBody pc i s with pcMap := Q2 } := by
      unfold xjPreBody
      simp only [e1]
      by_cases ht : i.tgts.getD pc 0 ≠ 0
      · simp only [if_pos ht]
        obtain ⟨Q2, h2, e2⟩ := (pobl_checkFacts (i.lf.getD pc 0)).ag i _ h1
        rw [e2]
        exact ⟨Q2, h2, rfl⟩
      · simp only [if_neg ht]
        exact ⟨Q1, h1, rfl⟩
    obtain ⟨Q2, h2, e2⟩ := hpb
    obtain ⟨Q3, h3, e3⟩ := (pobl_genInsn pc (i.fc.byte pc) (i.fc.depthAt pc)).ag i _ h2
    obtain ⟨Q4, h4, e4⟩ := (pobl_genStub pc).ag i _ h3
    have hps : xjPostStub pc i { s with pcMap := Q } =
        ((xjPostStub pc i s).1, { (xjPostStub pc i s).2 with pcMap := Q4 }) := by
      simp only [xjPostStub, xjPostStubG, e2, e3, e4]
    obtain ⟨a1, b1⟩ := xgs_m_reach pc i s hd
    obtain ⟨a2, b2⟩ := xgs_m_reach pc i { s with pcMap := Q } hd
    rw [hps] at a2 b2
    refine ⟨xgsClr Q4 (pc + 1) (Sep.opSize (i.fc.byte pc) + (xjPostStub pc i s).1 - 1), ?_,
      Prod.ext (Subtype.ext (a2.trans a1.symm)) (b2.trans ?_)⟩
    · rw [a1, b1]
      have := h4.clr (pc + 1) (Sep.opSize (i.fc.byte pc) + (xjPostStub pc i s).1 - 1) (by omega)
      exact this.mono (by simp only [Sep.opSize]; omega)
    · rw [b1]

theorem xjag_genFrom (L : Nat) (i : JIn) :
    ∀ n pc, L - pc = n → ∀ (s : JS) (Q : List Int), PAg pc s.pcMap Q →
      ∃ Q', PAg (max pc L) (jexec (genFrom L pc) i s).2.pcMap Q' ∧
        jexec (genFrom L pc) i { s with pcMap := Q } =
          ((), { (jexec (genFrom L pc) i s).2 with pcMap := Q' }) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro pc hn s Q h
    by_cases hpc : pc < L
    · rw [xjexec_genFrom L pc i s, xjexec_genFrom L pc i { s with pcMap := Q }, if_pos hpc, if_pos hpc]
      obtain ⟨Q1, h1, e1⟩ := xjag_genStep pc i s h
      rw [e1]
      have hk := (jexec (genStep pc) i s).1.2
      obtain ⟨Q2, h2, e2⟩ := ih (L - (pc + (jexec (genStep pc) i s).1.1)) (by omega) _ rfl _ _ h1
      refine ⟨Q2, h2.mono (by omega), ?_⟩
      exact e2
    · rw [xjexec_genFrom L pc i s, xjexec_genFrom L pc i { s with pcMap := Q }, if_neg hpc, if_neg hpc]
      exact ⟨Q, h.mono (by omega), rfl⟩

theorem pobl_pushAll : ∀ rs, PObl (pushAll rs)
  | [] => PObl.pure' _
  | r :: rs => PObl.bind' (pobl_PUSH r) (fun _ => pobl_pushAll rs)

theorem pobl_popAll : ∀ rs, PObl (popAll rs)
  | [] => PObl.pure' _
  | r :: rs => PObl.bind' (pobl_POP r) (fun _ => pobl_popAll rs)

theorem pobl_genPrologue : PObl genPrologue := by
  unfold genPrologue
  pobl [pobl_pushAll, pobl_popAll, pobl_ALUI, pobl_MOV, pobl_LOAD, pobl_LI, pobl_JMP_R, pobl_len,
    pobl_STORE32, pobl_RET]

/-- `compileM` from any `pc_map` of length `len` and any type tables is `compile`. -/
theorem xjc_compileM_garbage (i : JIn) (P : List Int) (A B : List Nat) (C : List Int)
    (hP : P.length = i.fc.len) :
    jexec compileM i { initState i with pcMap := P, stype := A, ltype := B, ssrc := C } =
      ((), compile i) := by
  have hc : compile i = (jexec compileM i (initState i)).2 := rfl
  rw [hc]
  simp only [compileM, jexec_bind, jexec_forgetAll, jexec_read]
  have hfa : xjFaState i { initState i with pcMap := P, stype := A, ltype := B, ssrc := C } =
      { xjFaState i (initState i) with pcMap := P } := rfl
  rw [hfa]
  have h0 : PAg 0 (xjFaState i (initState i)).pcMap P := ⟨by simp [xjFaState, initState, hP], by simp⟩
  obtain ⟨Q1, h1, e1⟩ := pobl_genPrologue.ag i _ h0
  rw [e1]
  obtain ⟨Q2, h2, e2⟩ := xjag_genFrom i.fc.len i _ 0 rfl _ _ h1
  rw [e2]
  have hl : (jexec (genFrom i.fc.len 0) i (jexec genPrologue i (xjFaState i (initState i))).2).2.pcMap.length
      ≤ max 0 i.fc.len := by
    have := (xjtraj_pcMapOK i i.fc.len).1
    rw [← xjLoopEnd_eq] at this
    show (xjLoopEnd i).pcMap.length ≤ _
    omega
  rw [← h2.eq hl]

end SafeJIT.X86.Jit
