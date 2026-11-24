import SafeJIT.RV.Jit.Intf.Step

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

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image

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

theorem CF.app' {i : JIn} {q : Nat} {s s' : JS} {ws : List W} (hs : StW s)
    (hb : s'.buf = s.buf ++ ws) (hf : s'.fix = s.fix) (hg : s'.guards = s.guards) (hc : CF i q s s') :
    Seg (compile i).buf s.buf.length ws := by
  intro k hk
  have := (hc.2 (s.buf.length + k) (Nat.le_add_right _ _) (by rw [hb]; simp; omega)).plain
    (fun t h => by rw [hf] at h; have := hs.1.1 _ h; simp at this; omega)
    (fun h => by rw [hg] at h; have := hs.2 _ h; omega)
  rw [this, hb]
  simp [List.getD_eq_getElem?_getD, hk]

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

/-- The clamped count of top slots the op can take pending. -/
def keepC (k : Int) : Int :=
  if (if k < 0 then 0 else k) > ((NPOOL - 2 : Nat) : Int) then ((NPOOL - 2 : Nat) : Int)
  else if k < 0 then 0 else k

theorem exec_map_get {α} (g : JS → α) (i : JIn) (s : JS) : exec (g <$> get) i s = (g s, s) := rfl

theorem exec_virtKeep (pc op : Nat) (d : Int) (i : JIn) (s : JS) :
    (exec (virtKeep pc op d) i s).2 = s := by
  simp only [virtKeep, exec_bind, exec_read, exec_get, exec_ite, exec_pure, stypeAt]
  repeat' split
  all_goals first | rfl | simp [exec_bind, exec_get, exec_pure, exec_map_get]

/-! ### The states of the code generation of step `m` -/
namespace St
variable (i : JIn) (m : Nat)

/-- When the step sets its `pc_map` entry (the entry of the step's code). -/
def sE : JS := preInsn (traj i m).1 i (traj i m).2
/-- After the checks of the loop facts: where the code of the body starts. -/
def s0 : JS := preBody (traj i m).1 i (traj i m).2
/-- `virtKeep`'s result. -/
def keep : Int := (exec (virtKeep (traj i m).1 (i.fc.byte (traj i m).1) (i.fc.depthAt (traj i m).1)) i (s0 i m)).1
/-- After the flush of the slots the op can't take pending. -/
def F1 : JS := (exec (flushBelow (i.fc.depthAt (traj i m).1 - keepC (keep i m))) i
  { s0 i m with virt := decide (0 ≤ keep i m) }).2
/-- At the start of the op's code (after the snapshot of the pending slots). -/
def sP : JS := (exec (snapN (F1 i m).pb (min (i.fc.depthAt (traj i m).1 - (F1 i m).pb).toNat NPOOL)) i
  { F1 i m with spb := (F1 i m).pb }).2
/-- `genInsn`'s result. -/
def ins : Nat × JS := exec (genInsn (traj i m).1 (i.fc.byte (traj i m).1) (i.fc.depthAt (traj i m).1)) i (sP i m)
/-- At the end of the op's code. -/
def S1 : JS := (ins i m).2
/-- With the pending base of a non-virtual op reset. -/
def S2 : JS := (exec (if !(S1 i m).virt then modify fun s => { s with pb := INT_MAX } else pure ()) i (S1 i m)).2
/-- The next pc. -/
def nx : Nat := (traj i m).1 + opSize (i.fc.byte (traj i m).1) + (ins i m).1
/-- After the flush before a following merge point. -/
def S3 : JS := (exec (if nx i m < i.fc.len ∧ i.tgts.getD (nx i m) 0 ≠ 0 then
  flushBelow (i.fc.depthAt (nx i m)) else pure ()) i (S2 i m)).2

theorem S2_eq : S2 i m = if !(S1 i m).virt then { S1 i m with pb := INT_MAX } else S1 i m := by
  simp only [S2, exec_ite, exec_modify, exec_pure]; split <;> rfl

theorem S3_eq : S3 i m = if nx i m < i.fc.len ∧ i.tgts.getD (nx i m) 0 ≠ 0 then
    (exec (flushBelow (i.fc.depthAt (nx i m))) i (S2 i m)).2 else S2 i m := by
  simp only [S3, exec_ite, exec_pure]; split <;> rfl

theorem keepC_nonneg (k : Int) : 0 ≤ keepC k := by
  unfold keepC; simp only [NPOOL]; repeat' split
  all_goals omega

/-- The pending base after the flush before the op. -/
def pb1 : Nat := if ((s0 i m).pb : Int) < i.fc.depthAt (traj i m).1 - keepC (keep i m) then
  (i.fc.depthAt (traj i m).1 - keepC (keep i m)).toNat else (s0 i m).pb
/-- The code of the flush before the op. -/
def fw1 : List W := flushW i.fc.nlocals (s0 i m).pkind (s0 i m).parg (s0 i m).pb
  (min (i.fc.depthAt (traj i m).1 - keepC (keep i m) - (s0 i m).pb).toNat NPOOL)
/-- The number of pending slots in the snapshot. -/
def c2 : Nat := min (i.fc.depthAt (traj i m).1 - pb1 i m).toNat NPOOL

theorem sP_eq (hnl : i.fc.nlocals < 2 ^ 20) :
    sP i m = { (s0 i m) with
      buf := (s0 i m).buf ++ fw1 i m, virt := decide (0 ≤ keep i m), pb := pb1 i m, spb := pb1 i m,
      spk := snapL (s0 i m).pkind 0 (pb1 i m) (pb1 i m) (c2 i m) (s0 i m).spk,
      spa := snapL (s0 i m).parg 0 (pb1 i m) (pb1 i m) (c2 i m) (s0 i m).spa } := by
  have hdb := depthAt_lt i.fc (traj i m).1
  have hk := keepC_nonneg (keep i m)
  unfold sP F1
  rw [exec_flushBelow i _ _ (fun _ => by omega), exec_snapN]
  rfl

/-- Whether the op is followed by a merge point (where everything is flushed). -/
abbrev cnd : Prop := nx i m < i.fc.len ∧ i.tgts.getD (nx i m) 0 ≠ 0
/-- The code of the flush before a following merge point. -/
def fw3 : List W := flushW i.fc.nlocals (S1 i m).pkind (S1 i m).parg (S2 i m).pb
  (min (i.fc.depthAt (nx i m) - (S2 i m).pb).toNat NPOOL)

theorem S2_fields : (S2 i m).buf = (S1 i m).buf ∧ (S2 i m).fix = (S1 i m).fix ∧
    (S2 i m).guards = (S1 i m).guards ∧ (S2 i m).pkind = (S1 i m).pkind ∧ (S2 i m).parg = (S1 i m).parg ∧
    (S2 i m).failed = (S1 i m).failed := by
  rw [S2_eq]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem S3_eq' (hnl : i.fc.nlocals < 2 ^ 20) :
    S3 i m = if cnd i m then { (S2 i m) with
        buf := (S1 i m).buf ++ fw3 i m,
        pb := if ((S2 i m).pb : Int) < i.fc.depthAt (nx i m) then (i.fc.depthAt (nx i m)).toNat
          else (S2 i m).pb }
      else S2 i m := by
  have hdb := depthAt_lt i.fc (nx i m)
  obtain ⟨e1, -, -, e4, e5, -⟩ := S2_fields i m
  rw [S3_eq]; unfold cnd; split
  · rw [exec_flushBelow i _ _ (fun _ => by omega)]; simp only [fw3, e1, e4, e5]
  · rfl

theorem S3_fields (hnl : i.fc.nlocals < 2 ^ 20) : (S3 i m).fix = (S1 i m).fix ∧
    (S3 i m).guards = (S1 i m).guards ∧ (S3 i m).failed = (S1 i m).failed ∧
    (S3 i m).spb = (S1 i m).spb ∧ (S3 i m).spk = (S1 i m).spk ∧ (S3 i m).spa = (S1 i m).spa ∧
    (S3 i m).deoptExit = (S1 i m).deoptExit ∧
    (S3 i m).buf = (if cnd i m then (S1 i m).buf ++ fw3 i m else (S1 i m).buf) := by
  rw [S3_eq' i m hnl, S2_eq]; split <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end St

theorem postStub_eq (i : JIn) (m : Nat) :
    postStub (traj i m).1 i (traj i m).2 = ((St.ins i m).1, (exec (genStub (traj i m).1) i (St.S3 i m)).2) := by
  have e := exec_virtKeep (traj i m).1 (i.fc.byte (traj i m).1) (i.fc.depthAt (traj i m).1) i (St.s0 i m)
  simp only [postStub, genBody, exec_bind, exec_read, exec_get, exec_modify]
  rw [show preBody (traj i m).1 i (traj i m).2 = St.s0 i m from rfl]
  generalize hk : exec (virtKeep _ _ _) i (St.s0 i m) = K at e
  obtain ⟨k, K⟩ := K
  dsimp only at e; subst e
  have ek : St.keep i m = k := by simp only [St.keep, hk]
  rw [← ek]
  dsimp only
  rw [show (if (if St.keep i m < 0 then 0 else St.keep i m) > ((NPOOL - 2 : Nat) : Int) then
      ((NPOOL - 2 : Nat) : Int) else if St.keep i m < 0 then 0 else St.keep i m) = keepC (St.keep i m)
      from rfl]
  rw [St.S3_eq, St.S2_eq]
  split
  · rename_i h1
    have h1' : (!(St.S1 i m).virt) = true := h1
    rw [if_pos h1']
    simp only [exec_bind, exec_modify, exec_read, exec_pure, exec_get]
    split
    · rename_i h2
      have h2' : St.nx i m < i.fc.len ∧ i.tgts.getD (St.nx i m) 0 ≠ 0 := h2
      rw [if_pos h2']; rfl
    · rename_i h2
      have h2' : ¬(St.nx i m < i.fc.len ∧ i.tgts.getD (St.nx i m) 0 ≠ 0) := h2
      rw [if_neg h2']; rfl
  · rename_i h1
    have h1' : ¬(!(St.S1 i m).virt) = true := h1
    rw [if_neg h1']
    simp only [exec_bind, exec_modify, exec_read, exec_pure, exec_get]
    split
    · rename_i h2
      have h2' : St.nx i m < i.fc.len ∧ i.tgts.getD (St.nx i m) 0 ≠ 0 := h2
      rw [if_pos h2']; rfl
    · rename_i h2
      have h2' : ¬(St.nx i m < i.fc.len ∧ i.tgts.getD (St.nx i m) 0 ≠ 0) := h2
      rw [if_neg h2']; rfl

/-- **The code of a step** at a reachable instruction: the flush before the op, the code of
`genInsn` (by `CF`), the flush before a following merge point and, if there are guards, the jump
over the deopt stub and the stub. `N` is where the next step's code starts. -/
theorem step_code {i : JIn} (hok : (compile i).failed = false) (hwf : i.fc.CodeWF) (m : Nat)
    (hpc : (traj i m).1 < i.fc.len) (hd : ¬i.fc.depthAt (traj i m).1 < 0) :
    let pc := (traj i m).1
    let sE := St.sE i m
    let s0 := St.s0 i m
    let sP := St.sP i m
    let S1 := St.S1 i m
    let S3 := St.S3 i m
    let N := (traj i (m + 1)).2.buf.length
    let l0 := stubW i.fc.nlocals S3.spb S3.spk S3.spa S3.spb (min (i.fc.depthAt pc - S3.spb).toNat NPOOL) ++
      liCode T0 pc
    let l1 := liCode T1 (i.fc.depthAt pc)
    StW s0 ∧ (StW sE ∧ sE.buf.length = (traj i m).2.buf.length ∧ Ext sE s0 ∧
      CF i (S3.buf.length + 1) sE s0) ∧
    Seg (compile i).buf s0.buf.length (St.fw1 i m) ∧
    StW sP ∧ Ext sP S1 ∧ CF i (S3.buf.length + 1) sP S1 ∧
    (St.cnd i m → Seg (compile i).buf S1.buf.length (St.fw3 i m)) ∧
    (S1.guards = [] → S3.buf.length = N) ∧
    (S1.guards ≠ [] → N = S3.buf.length + 1 + l0.length + l1.length + 1 ∧
      -(2 ^ 20) ≤ poff (N - 1) (proCode i).length ∧ poff (N - 1) (proCode i).length < 2 ^ 20 ∧
      -(2 ^ 20) ≤ poff S3.buf.length N ∧ poff S3.buf.length N < 2 ^ 20 ∧
      Seg (compile i).buf S3.buf.length
        (encJ (poff S3.buf.length N) ZERO :: l0 ++ l1 ++ [encJ (poff (N - 1) (proCode i).length) ZERO])) ∧
    StW S3 := by
  intro pc sE s0 sP S1 S3 N l0 l1
  have hnl : i.fc.nlocals < 2 ^ 20 := by have := hwf.2.2.1; omega
  have hp' : pc < 2 ^ 31 := by have := hwf.2.1; omega
  have hdb := depthAt_lt i.fc pc
  obtain ⟨hf0, hb0⟩ : sE.fix = (traj i m).2.fix ∧ sE.buf = (traj i m).2.buf := preInsn_fix pc i (traj i m).2
  have hw := traj_fixW i m
  have hg0 : sE.guards = [] := by
    show (preInsn pc i (traj i m).2).guards = []; unfold preInsn; dsimp only; repeat' split
    all_goals rfl
  have hsE : StW sE := ⟨by show FixC 0 0 _ _; rw [hf0, hb0]; exact hw, by simp [hg0]⟩
  have hE0 : Ext sE s0 :=
    preBody_inv (P := fun _ s => Pre (snapE sE) s) (fun f => checkFacts_spec f _)
      (fun pc v => setHead_spec pc v _) (Ext.refl hsE)
  have hs0 := hE0.sw
  -- the pre part
  have eP := St.sP_eq i m hnl
  have hP0 : Ext s0 sP := by
    have x1 : Pre (snapE s0) { s0 with virt := decide (0 ≤ St.keep i m) } := Ext.refl hs0
    have x2 : Pre (snapE s0) (St.F1 i m) := triple_exec (flushBelow_spec _ (snapE s0)) i _ x1
    exact triple_exec (snapN_spec _ _ (snapE s0)) i _
      (show Pre (snapE s0) { (St.F1 i m) with spb := (St.F1 i m).pb } from x2)
  have hsP := hP0.sw
  have he : Ext sP S1 := triple_exec (genInsn_spec pc _ _ (snapE sP) (by simp [snapE])) i sP (Ext.refl hsP)
  have hs1 := he.sw
  -- the post part
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := St.S3_fields i m hnl
  have he3 : Ext S1 S3 := by
    have x1 : Pre (snapE S1) (St.S2 i m) := by rw [St.S2_eq]; split <;> exact Ext.refl hs1
    show Pre (snapE S1) (St.S3 i m)
    rw [St.S3_eq]; split
    · exact triple_exec (flushBelow_spec _ (snapE S1)) i _ x1
    · exact x1
  have hs3 := he3.sw
  obtain ⟨tb, tf, tfl, -⟩ := traj_succ_eq i m hpc hd
  rw [postStub_eq] at tb tf tfl
  have hfl := traj_failed hok (m + 1)
  have hcl := compile_len i (m + 1)
  have hde : S3.deoptExit = (proCode i).length := by
    rw [f7, he.1.2.2.2.1]; show sP.deoptExit = _; rw [hP0.1.2.2.2.1]
    show s0.deoptExit = _
    rw [hE0.1.2.2.2.1]; show sE.deoptExit = _
    have : sE.deoptExit = (traj i m).2.deoptExit := by
      show (preInsn pc i (traj i m).2).deoptExit = _; unfold preInsn; dsimp only; repeat' split
      all_goals rfl
    rw [this, (traj_exits i m).1, startState_eq]
  have hd' : ¬i.fc.depthAt pc < 0 := hd
  have hdl : -2 ^ 63 ≤ i.fc.depthAt pc ∧ i.fc.depthAt pc < 2 ^ 63 := by omega
  -- `CF` for all the code of the step up to the stub
  have hCF : CF i (S3.buf.length + 1) sE S3 ∧ (S1.guards = [] → S3.buf.length = N) ∧
      (S1.guards ≠ [] → N = S3.buf.length + 1 + l0.length + l1.length + 1 ∧
        -(2 ^ 20) ≤ poff (N - 1) (proCode i).length ∧ poff (N - 1) (proCode i).length < 2 ^ 20 ∧
        -(2 ^ 20) ≤ poff S3.buf.length N ∧ poff S3.buf.length N < 2 ^ 20 ∧
        Seg (compile i).buf S3.buf.length
          (encJ (poff S3.buf.length N) ZERO :: l0 ++ l1 ++ [encJ (poff (N - 1) (proCode i).length) ZERO])) := by
    by_cases hg : S1.guards = []
    · have hg3 : S3.guards = [] := by rw [f2]; exact hg
      have e2 : (exec (genStub pc) i S3).2 = S3 := genStub_nil pc i S3 hg3
      rw [e2] at tb tf tfl
      refine ⟨⟨by rw [← tfl]; exact hfl, fun k hk1 hk2 => ?_⟩, fun _ => by simp only [N, tb],
        fun h => absurd hg h⟩
      have hk3 : k < (traj i (m + 1)).2.buf.length := by rw [tb]; exact hk2
      obtain ⟨c1, c2⟩ := final_code i hok (m + 1) k hk3
      rw [tb, tf] at c1 c2
      refine ⟨Nat.lt_of_lt_of_le hk3 hcl, c1, fun _ h => by rw [hg3] at h; simp at h, fun h _ => c2 h⟩
    · have hg3 : S3.guards ≠ [] := by rw [f2]; exact hg
      obtain ⟨g1, g2, g3, g4⟩ := genStub_exec pc i S3 hg3 hs3.2 (by omega) hdl.1 hdl.2 hnl
      rw [tfl] at hfl
      obtain ⟨g0, g5, g6, g7, g6', g7', g8⟩ := g4 hfl
      have hfix : (exec (genStub pc) i S3).2.fix = S3.fix := by rw [g1]
      rw [hfix] at tf
      have hN : N = S3.buf.length + 1 + l0.length + l1.length + 1 := by
        show (traj i (m + 1)).2.buf.length = _; rw [tb]; exact g2
      refine ⟨⟨g0, fun k hk1 hk2 => ?_⟩, fun h => absurd h hg, fun _ => ⟨hN, ?_⟩⟩
      · have hk3 : k < (traj i (m + 1)).2.buf.length := by rw [tb, g2]; omega
        obtain ⟨c1, c2⟩ := final_code i hok (m + 1) k hk3
        rw [tb, tf] at c1 c2
        refine ⟨Nat.lt_of_lt_of_le hk3 hcl, fun t ht => ?_, fun hn hk => ?_, fun hn hk => ?_⟩
        · obtain ⟨d1, d2, d3⟩ := c1 t ht
          by_cases hkg : k ∈ S3.guards
          · rw [(g5 k hkg).2] at d2 d3
            rw [patchOk_patchW] at d2; rw [patchW_patchW] at d3
            exact ⟨d1, d2, d3⟩
          · rw [g3 k hkg hk2] at d2 d3; exact ⟨d1, d2, d3⟩
        · rw [c2 hn, (g5 k hk).2]; exact ⟨(g5 k hk).1, rfl⟩
        · rw [c2 hn, g3 k hk hk2]
      · rw [hde] at g6 g7 g8
        have hN1 : N - 1 = S3.buf.length + 1 + l0.length + l1.length := by omega
        rw [hN1]
        rw [show S3.buf.length + 1 + l0.length + l1.length + 1 = N by omega] at g6' g7' g8
        refine ⟨g6, g7, g6', g7', ?_⟩
        have g8' : Seg (traj i (m + 1)).2.buf S3.buf.length
            (encJ (poff S3.buf.length N) ZERO :: l0 ++ l1 ++
              [encJ (poff (S3.buf.length + 1 + l0.length + l1.length) (proCode i).length) ZERO]) := by
          rw [tb]; exact g8
        refine seg_traj (n := m + 1) hok g8' ?_ (fun k t h => by rw [tf] at h; exact Or.inl (hs3.1.1 _ h))
        have : (traj i (m + 1)).2.buf.length = N := rfl
        rw [this]
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
  obtain ⟨hc3, hN0, hG⟩ := hCF
  obtain ⟨hcS1, hc13⟩ := CF.split (Nat.le_trans hE0.len (Nat.le_trans hP0.len he.len)) he3 hc3
  obtain ⟨hcEP, hcP1⟩ := CF.split (Nat.le_trans hE0.len hP0.len) he hcS1
  obtain ⟨hcE0, hc0P⟩ := CF.split hE0.len hP0 hcEP
  refine ⟨hs0, ⟨hsE, by rw [hb0], hE0, hcE0⟩, ?_, hsP, he, hcP1, fun hc => ?_, hN0, hG, hs3⟩
  · exact CF.app' hs0 (by show (St.sP i m).buf = _; rw [eP]) (by show (St.sP i m).fix = _; rw [eP])
      (by show (St.sP i m).guards = _; rw [eP]) hc0P
  · refine CF.app' hs1 (by rw [f8, if_pos hc]) f1 f2 hc13

end SafeJIT.Jit
