import SafeJITX86.Jit.Frame
import SafeJITX86.Jit.XStart
import SafeJITX86.Jit.Intf.Inv
open Std.Do

/-!
# The final code of the x86 compile model

As on RV64 (`SafeJIT.Jit.Trace`, `SafeJIT.Jit.Final`): the main loop's trajectory (`xjTraj`)
only extends the code and its fixups; the pc map records where each reachable instruction's
code starts; and the final code (`compile i`) agrees with the code of every step, except for
the `rel32` fields of the jumps to bytecode pcs, which `genFixups` points at the code of their
targets (`xj_final_code`).
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-! ## Executing the main loop -/

theorem xjexec_ite {α} (c : Prop) [Decidable c] (a b : JM α) (i : JIn) (s : JS) :
    jexec (if c then a else b) i s = if c then jexec a i s else jexec b i s := by split <;> rfl

@[simp] theorem xjexec_setPcMap (j : Nat) (v : Int) (i : JIn) (s : JS) :
    jexec (setPcMap j v) i s = ((), { s with pcMap := s.pcMap.set j v }) := rfl

theorem xjexec_clearPcMap (i : JIn) (a n : Nat) (s : JS) :
    let s' := (jexec (clearPcMap a n) i s).2
    (∃ P, s' = { s with pcMap := P }) ∧ s'.pcMap.length = s.pcMap.length ∧
    (∀ j, (j < a ∨ a + n ≤ j) → s'.pcMap[j]? = s.pcMap[j]?) ∧
    (∀ j, a ≤ j → j < a + n → j < s.pcMap.length → s'.pcMap[j]? = some (-1)) := by
  induction n generalizing a s with
  | zero => exact ⟨⟨_, rfl⟩, rfl, fun j _ => rfl, fun j h1 h2 => by omega⟩
  | succ n ih =>
    obtain ⟨⟨P, h0⟩, h2, h3, h4⟩ := ih (a + 1) { s with pcMap := s.pcMap.set a (-1) }
    simp only [clearPcMap, jexec_bind, xjexec_setPcMap]
    refine ⟨⟨P, h0⟩, by simpa using h2, fun j hj => ?_, fun j hj1 hj2 hj3 => ?_⟩
    · rw [h3 j (by omega), List.getElem?_set]; split <;> simp_all; omega
    · by_cases hja : j = a
      · subst hja; rw [h3 j (by omega)]; simp [hj3]
      · exact h4 j (by omega) (by omega) (by simpa using hj3)

/-- `genStep` with the instruction and stub generators abstracted (so that its unfolding does
not unfold them). -/
def xjGenStepG (gi : Nat → Nat → Int → JM Nat) (gs : Nat → JM Unit) (pc : Nat) :
    JM {k : Nat // 0 < k} := do
  let fc := (← read).fc
  let op := fc.byte pc
  setPcMap pc (-1)
  let d := fc.depthAt pc
  if d < 0 then
    clearPcMap (pc + 1) (opSize op - 1)
    return ⟨opSize op, by simp only [opSize]; omega⟩
  else
    modify fun s => { s with guards := [] }
    if (← read).tgts.getD pc 0 ≠ 0 then forgetAll
    setPcMap pc (← len)
    if (← read).tgts.getD pc 0 ≠ 0 then checkFacts ((← read).lf.getD pc 0)
    setHead pc (← len)
    let extra ← gi pc op d
    gs pc
    clearPcMap (pc + 1) (opSize op + extra - 1)
    return ⟨opSize op + extra, by simp only [opSize]; omega⟩

theorem xj_genStep_G : genStep = xjGenStepG genInsn genStub := rfl

/-- The state after the instruction's code and its stub in a reachable step. -/
def xjPostStubG (gi : Nat → Nat → Int → JM Nat) (gs : Nat → JM Unit) (pc : Nat) (i : JIn) (s : JS) :
    Nat × JS :=
  let r := jexec (gi pc (i.fc.byte pc) (i.fc.depthAt pc)) i (xjPreBody pc i s)
  (r.1, (jexec (gs pc) i r.2).2)

theorem xjexec_genStepG (gi : Nat → Nat → Int → JM Nat) (gs : Nat → JM Unit) (pc : Nat) (i : JIn) (s : JS) :
    jexec (xjGenStepG gi gs pc) i s =
      if i.fc.depthAt pc < 0 then
        (⟨opSize (i.fc.byte pc), by simp only [opSize]; omega⟩,
         (jexec (clearPcMap (pc + 1) (opSize (i.fc.byte pc) - 1)) i
            { s with pcMap := s.pcMap.set pc (-1) }).2)
      else
        (⟨opSize (i.fc.byte pc) + (xjPostStubG gi gs pc i s).1, by simp only [opSize]; omega⟩,
         (jexec (clearPcMap (pc + 1) (opSize (i.fc.byte pc) + (xjPostStubG gi gs pc i s).1 - 1)) i
            (xjPostStubG gi gs pc i s).2).2) := by
  rw [xjGenStepG, jexec_bind, jexec_read]
  by_cases hd : i.fc.depthAt pc < 0
  · rw [if_pos hd]
    dsimp only [jexec_bind, jexec_read, xjexec_setPcMap, jexec_pure]
    rw [xjexec_ite, if_pos hd]
    rfl
  · rw [if_neg hd]
    dsimp only [jexec_bind, jexec_read, xjexec_setPcMap, jexec_pure]
    rw [xjexec_ite, if_neg hd]
    by_cases ht : i.tgts.getD pc 0 ≠ 0
    · dsimp only [jexec_bind, jexec_read, xjexec_setPcMap, jexec_pure, xjexec_len, jexec_modify']
      rw [xjexec_ite, if_pos ht]
      dsimp only [jexec_bind, jexec_read, xjexec_setPcMap, jexec_pure, xjexec_len, jexec_modify']
      rw [xjexec_ite, if_pos ht]
      refine Prod.ext (Subtype.ext ?_) ?_ <;>
        dsimp only [xjPostStubG, xjPreBody, xjPreInsn] <;> simp only [if_pos ht] <;> rfl
    · dsimp only [jexec_bind, jexec_read, xjexec_setPcMap, jexec_pure, xjexec_len, jexec_modify']
      rw [xjexec_ite, if_neg ht]
      dsimp only [jexec_bind, jexec_read, xjexec_setPcMap, jexec_pure, xjexec_len, jexec_modify']
      rw [xjexec_ite, if_neg ht]
      refine Prod.ext (Subtype.ext ?_) ?_ <;>
        dsimp only [xjPostStubG, xjPreBody, xjPreInsn] <;> simp only [if_neg ht] <;> rfl

/-- The state after `genInsn` and `genStub` in a reachable step. -/
abbrev xjPostStub (pc : Nat) (i : JIn) (s : JS) : Nat × JS := xjPostStubG genInsn genStub pc i s

theorem xjexec_genStep (pc : Nat) (i : JIn) (s : JS) :
    jexec (genStep pc) i s =
      if i.fc.depthAt pc < 0 then
        (⟨opSize (i.fc.byte pc), by simp only [opSize]; omega⟩,
         (jexec (clearPcMap (pc + 1) (opSize (i.fc.byte pc) - 1)) i
            { s with pcMap := s.pcMap.set pc (-1) }).2)
      else
        (⟨opSize (i.fc.byte pc) + (xjPostStub pc i s).1, by simp only [opSize]; omega⟩,
         (jexec (clearPcMap (pc + 1) (opSize (i.fc.byte pc) + (xjPostStub pc i s).1 - 1)) i
            (xjPostStub pc i s).2).2) := by
  rw [xj_genStep_G]; exact xjexec_genStepG genInsn genStub pc i s

theorem xjexec_genFrom (L pc : Nat) (i : JIn) (s : JS) :
    jexec (genFrom L pc) i s =
      if pc < L then jexec (genFrom L (pc + (jexec (genStep pc) i s).1.1)) i (jexec (genStep pc) i s).2
      else ((), s) := by
  rw [genFrom]
  by_cases h : pc < L
  · rw [xjexec_ite, if_pos h, if_pos h, jexec_bind]
  · rw [xjexec_ite, if_neg h, if_neg h, jexec_pure]

/-! ## The trajectory -/

theorem xjtraj_loopEnd (i : JIn) (n : Nat) :
    (jexec (genFrom i.fc.len (xjTraj i n).1) i (xjTraj i n).2).2 = xjLoopEnd i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih, xjexec_genFrom _ (xjTraj i n).1]
    simp only [xjTraj]
    split <;> simp only [xjexec_genFrom _ (xjTraj i n).1, *, if_false]

theorem xjtraj_succ_ge (i : JIn) (n : Nat) : (xjTraj i n).1 ≤ (xjTraj i (n + 1)).1 := by
  simp only [xjTraj]; split <;> omega

theorem xjtraj_pc_ge (i : JIn) (n : Nat) : min n i.fc.len ≤ (xjTraj i n).1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [xjTraj]
    split
    · have := (jexec (genStep (xjTraj i n).1) i (xjTraj i n).2).1.2; omega
    · omega

theorem xjtraj_stuck (i : JIn) {n : Nat} (h : i.fc.len ≤ (xjTraj i n).1) (k : Nat) :
    xjTraj i (n + k) = xjTraj i n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, xjTraj, ih, if_neg (by omega)]

theorem xjLoopEnd_eq (i : JIn) : xjLoopEnd i = (xjTraj i i.fc.len).2 := by
  rw [← xjtraj_loopEnd i i.fc.len, xjexec_genFrom, if_neg]
  have := xjtraj_pc_ge i i.fc.len; omega

/-! ## Fixups along the trajectory -/

/-- A snapshot of everything in `s` (with the pc map up to `n`). -/
def xjSnap (s : JS) (n : Nat) : XSnap :=
  ⟨s.buf, s.pcMap.take n, s.pcMap.length, s.deoptExit, s.epilogue, s.fix, s.failed, []⟩

/-- The fixups of `s` are well-formed. -/
abbrev XFixOK (s : JS) : Prop := XFixC 0 0 s.fix s.buf.length

theorem xj_pfx_snap (s : JS) (n : Nat) (h : XFixOK s) : XPfx (xjSnap s n) s :=
  ⟨List.prefix_refl _, List.take_prefix _ _, rfl, rfl, rfl, List.prefix_refl _,
    ⟨h.1, h.2.1, by simp [xjSnap]⟩, id⟩

theorem xj_genStep_pfx (pc : Nat) (i : JIn) (s : JS) (h : XFixOK s) :
    XPfx (xjSnap s pc) (jexec (genStep pc) i s).2 :=
  xj_triple_jexec (xgenStep_spec pc _ (by simp [xjSnap]; omega)) i s (xj_pfx_snap s pc h)

theorem XFixC.xtrans {a j : Nat} {F F' : List (Nat × Nat)} {L L' : Nat} (h : XFixC a j F L)
    (hp : F <+: F') (h' : XFixC L F.length F' L') (hj : j ≤ F.length) (ha : a ≤ L) :
    XFixC a j F' L' := by
  refine ⟨h'.1, h'.2.1, fun f hf => ?_⟩
  obtain ⟨G, rfl⟩ := hp
  rw [List.drop_append_of_le_length hj, List.mem_append] at hf
  rcases hf with hf | hf
  · exact h.2.2 f hf
  · have := h'.2.2 f (by rw [List.drop_left]; exact hf)
    omega

/-- The one-step facts: the step extends the code, the fixups (with new fixups in the new
code) and failure. -/
def XStepExt (s s' : JS) : Prop :=
  s.buf <+: s'.buf ∧ s.fix <+: s'.fix ∧ XFixC s.buf.length s.fix.length s'.fix s'.buf.length ∧
    (s.failed = true → s'.failed = true)

theorem XStepExt.of_pfx {s s' : JS} {n : Nat} (h : XPfx (xjSnap s n) s') : XStepExt s s' :=
  ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem XStepExt.refl {s : JS} (h : XFixOK s) : XStepExt s s :=
  ⟨List.prefix_refl _, List.prefix_refl _, ⟨h.1, h.2.1, by simp⟩, id⟩

theorem XStepExt.trans {s1 s2 s3 : JS} (h1 : XStepExt s1 s2) (h2 : XStepExt s2 s3) :
    XStepExt s1 s3 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1,
    h1.2.2.1.xtrans h2.2.1 h2.2.2.1 h1.2.1.length_le h1.1.length_le, fun h => h2.2.2.2 (h1.2.2.2 h)⟩

theorem XStepExt.ok {s s' : JS} (h : XStepExt s s') : XFixOK s' := h.2.2.1.weak

theorem xjtraj_ext_succ (i : JIn) (n : Nat) (h : XFixOK (xjTraj i n).2) :
    XStepExt (xjTraj i n).2 (xjTraj i (n + 1)).2 := by
  simp only [xjTraj]; split
  · exact .of_pfx (xj_genStep_pfx _ i _ h)
  · exact .refl h

theorem xjtraj_ok (i : JIn) (n : Nat) : XFixOK (xjTraj i n).2 := by
  induction n with
  | zero => show XFixOK (xjStart i); simp [XFixC, xjStart_fix]
  | succ n ih => exact (xjtraj_ext_succ i n ih).ok

theorem xjtraj_ext (i : JIn) {n N : Nat} (h : n ≤ N) : XStepExt (xjTraj i n).2 (xjTraj i N).2 := by
  induction h with
  | refl => exact .refl (xjtraj_ok i n)
  | step _ ih => exact ih.trans (xjtraj_ext_succ i _ (xjtraj_ok i _))

theorem xjtraj_ext_loopEnd (i : JIn) (n : Nat) : XStepExt (xjTraj i n).2 (xjLoopEnd i) := by
  rw [xjLoopEnd_eq]
  rcases Nat.le_total n i.fc.len with h | h
  · exact xjtraj_ext i h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hs := xjtraj_stuck i (n := i.fc.len) (by have := xjtraj_pc_ge i i.fc.len; omega) k
    rw [hs]; exact .refl (xjtraj_ok i _)

theorem xjLoopEnd_ok (i : JIn) : XFixOK (xjLoopEnd i) := (xjtraj_ext_loopEnd i 0).ok

/-- The fixups of the final state whose fields reach below the code after `n` steps are those
of that step. -/
theorem xjLoopEnd_fix_iff (i : JIn) (n a t k : Nat) (hk : k < (xjTraj i n).2.buf.length)
    (hin : xjIn32 a k) : (a, t) ∈ (xjLoopEnd i).fix ↔ (a, t) ∈ (xjTraj i n).2.fix := by
  obtain ⟨-, ⟨G, hG⟩, c, -⟩ := xjtraj_ext_loopEnd i n
  constructor
  · intro hm
    rw [← hG, List.mem_append] at hm
    rcases hm with hm | hm
    · exact hm
    · have := c.2.2 (a, t) (by rw [← hG, List.drop_left]; exact hm)
      simp at this; omega
  · intro hm; rw [← hG]; exact List.mem_append_left _ hm

/-! ## `genFixups` -/

private theorem xf_set4_getD (l : List (BitVec 8)) (a k : Nat) (v : BitVec 32) (ha : a + 4 ≤ l.length) :
    ((((l.set a (v.extractLsb' 0 8)).set (a + 1) (v.extractLsb' 8 8)).set (a + 2) (v.extractLsb' 16 8)).set
      (a + 3) (v.extractLsb' 24 8)).getD k 0 = if xjIn32 a k then (le32 v).getD (k - a) 0 else l.getD k 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h : xjIn32 a k
  · rw [if_pos h]
    rcases (by omega : k = a ∨ k = a + 1 ∨ k = a + 2 ∨ k = a + 3) with rfl | rfl | rfl | rfl <;>
      simp [le32] <;> rw [if_pos (by omega)] <;> rfl
  · rw [if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- **`genFixups`** points each jump to a bytecode pc `t` at the code of `t`, unless it fails. -/
theorem xjexec_genFixups (fs : List (Nat × Nat)) (i : JIn) (s : JS)
    (hd : (fs.map Prod.fst).Pairwise (· + 4 ≤ ·)) (hb : ∀ f ∈ fs, f.1 + 4 ≤ s.buf.length) :
    let s' := (jexec (genFixups fs) i s).2
    s'.pcMap = s.pcMap ∧ s'.buf.length = s.buf.length ∧ (s.failed = true → s'.failed = true) ∧
    (∀ k, (∀ a t, (a, t) ∈ fs → ¬ xjIn32 a k) → s'.buf.getD k 0 = s.buf.getD k 0) ∧
    (s'.failed = false → ∀ a t, (a, t) ∈ fs → 0 ≤ s.pcMap.getD t (-1) ∧ ∀ k, xjIn32 a k →
      s'.buf.getD k 0 = (le32 (relTo a (s.pcMap.getD t (-1)).toNat)).getD (k - a) 0) := by
  induction fs generalizing s with
  | nil => simp [genFixups]
  | cons f fs ih =>
    obtain ⟨a, t⟩ := f
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hd
    have hb' : ∀ f ∈ fs, f.1 + 4 ≤ s.buf.length := fun f hf => hb f (List.mem_cons_of_mem _ hf)
    have ha : a + 4 ≤ s.buf.length := hb (a, t) List.mem_cons_self
    have hlater : ∀ b t', (b, t') ∈ fs → a + 4 ≤ b := fun b t' hm => hd.1 b ⟨(b, t'), hm, rfl⟩
    simp only [genFixups, jexec_bind, jexec_get, xjexec_ite]
    by_cases hneg : s.pcMap.getD t (-1) < 0
    · simp only [if_pos hneg, fail, jexec_modify']
      obtain ⟨h1, h2, h3, h4, -⟩ := ih { s with failed := true } hd.2 hb'
      refine ⟨h1, h2, fun _ => h3 rfl, fun k hk => h4 k (fun a' t' h => hk a' t' (List.mem_cons_of_mem _ h)),
        fun hf => ?_⟩
      have := h3 rfl; simp_all
    · simp only [if_neg hneg, patchTo, jexec_modify']
      have := ih { s with buf := ((((s.buf.set a (BitVec.extractLsb' 0 8 (relTo a (s.pcMap.getD t (-1)).toNat))).set
        (a + 1) (BitVec.extractLsb' 8 8 (relTo a (s.pcMap.getD t (-1)).toNat))).set
        (a + 2) (BitVec.extractLsb' 16 8 (relTo a (s.pcMap.getD t (-1)).toNat))).set
        (a + 3) (BitVec.extractLsb' 24 8 (relTo a (s.pcMap.getD t (-1)).toNat))) } hd.2 (by simpa using hb')
      obtain ⟨h1, h2, h3, h4, h5⟩ := this
      refine ⟨h1, by rw [h2]; simp, h3, fun k hk => ?_, fun hf a' t' hm => ?_⟩
      · rw [h4 k (fun a' t' h => hk a' t' (List.mem_cons_of_mem _ h)), xf_set4_getD _ _ _ _ ha,
          if_neg (hk a t List.mem_cons_self)]
      · rcases List.mem_cons.1 hm with he | hm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          refine ⟨by omega, fun k hk => ?_⟩
          rw [h4 k (fun b t'' h hin => by have := hlater b t'' h; omega), xf_set4_getD _ _ _ _ ha,
            if_pos hk]
        · obtain ⟨g1, g2⟩ := h5 hf a' t' hm
          exact ⟨g1, g2⟩

/-! ## The final code -/

theorem xj_compile_facts (i : JIn) :
    (compile i).pcMap = (xjLoopEnd i).pcMap ∧ (compile i).buf.length = (xjLoopEnd i).buf.length ∧
    ((xjLoopEnd i).failed = true → (compile i).failed = true) ∧
    (∀ k, (∀ a t, (a, t) ∈ (xjLoopEnd i).fix → ¬ xjIn32 a k) →
      (compile i).buf.getD k 0 = (xjLoopEnd i).buf.getD k 0) ∧
    ((compile i).failed = false → ∀ a t, (a, t) ∈ (xjLoopEnd i).fix →
      0 ≤ (xjLoopEnd i).pcMap.getD t (-1) ∧ ∀ k, xjIn32 a k →
        (compile i).buf.getD k 0 = (le32 (relTo a (xjLab i t))).getD (k - a) 0) := by
  have h := xj_compile_eq i
  have ok := xjLoopEnd_ok i
  have := xjexec_genFixups (xjLoopEnd i).fix i (xjLoopEnd i) (ok.2.1) ok.1
  rw [← h] at this
  exact this

theorem xj_traj_buf_le (i : JIn) (n : Nat) :
    (xjTraj i n).2.buf.length ≤ (compile i).buf.length := by
  rw [(xj_compile_facts i).2.1]; exact (xjtraj_ext_loopEnd i n).1.length_le

theorem xj_traj_failed (i : JIn) (hf : (compile i).failed = false) (n : Nat) :
    (xjTraj i n).2.failed = false := by
  have h1 := (xjtraj_ext_loopEnd i n).2.2.2
  have h2 := (xj_compile_facts i).2.2.1
  cases h : (xjTraj i n).2.failed
  · rfl
  · rw [h2 (h1 h)] at hf; cases hf

/-- **The final code** agrees with the code buffer after `n` steps, except that the jumps to
bytecode pcs are pointed at the code of their targets. -/
theorem xj_final_code (i : JIn) (hf : (compile i).failed = false) (n k : Nat)
    (hk : k < (xjTraj i n).2.buf.length) :
    (∀ a t, (a, t) ∈ (xjTraj i n).2.fix → xjIn32 a k → 0 ≤ (xjLoopEnd i).pcMap.getD t (-1) ∧
      (compile i).buf.getD k 0 = (le32 (relTo a (xjLab i t))).getD (k - a) 0) ∧
    ((∀ a t, (a, t) ∈ (xjTraj i n).2.fix → ¬ xjIn32 a k) →
      (compile i).buf.getD k 0 = (xjTraj i n).2.buf.getD k 0) := by
  obtain ⟨-, -, -, h4, h5⟩ := xj_compile_facts i
  have hb := (xjtraj_ext_loopEnd i n).1
  refine ⟨fun a t hm hin => ?_, fun hn => ?_⟩
  · obtain ⟨g1, g2⟩ := h5 hf a t ((xjLoopEnd_fix_iff i n a t k hk hin).2 hm)
    exact ⟨g1, g2 k hin⟩
  · rw [h4 k (fun a t hm hin => hn a t ((xjLoopEnd_fix_iff i n a t k hk hin).1 hm) hin)]
    obtain ⟨G, hG⟩ := hb
    rw [← hG]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

end SafeJIT.X86.Jit
