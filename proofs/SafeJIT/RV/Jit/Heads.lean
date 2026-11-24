import SafeJIT.RV.Jit.StepSt
import SafeJIT.RV.Jit.FactsTy
import SafeJIT.RV.Jit.HeadKeep
import SafeJIT.RV.Jit.Intf.Facts

/-!
# The loop heads

The compiler records in `head` where the body of each step it has compiled starts (after the checks
of the loop facts). `HdOk` says that every recorded head is the start of the body of some step of
the main loop; it holds for the states of the main loop.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image

/-- Every recorded loop head is where the body of a step of the main loop starts. -/
def HdOk (i : JIn) (hd : List Int) : Prop :=
  ∀ t v, hd[t]? = some v → 0 ≤ v → ∃ m, (traj i m).1 = t ∧ v = ((St.s0 i m).buf.length : Int)

theorem checkFacts_keep (f : BitVec 64) (i : JIn) (s : JS) :
    (exec (checkFacts f) i s).2.stype = s.stype ∧ (exec (checkFacts f) i s).2.ssrc = s.ssrc ∧
    (exec (checkFacts f) i s).2.pb = s.pb ∧ (exec (checkFacts f) i s).2.pkind = s.pkind ∧
    (exec (checkFacts f) i s).2.parg = s.parg :=
  triple_exec (FK.checkFacts_spec s.stype s.ssrc s.pb s.pkind s.parg f) i s
    ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem preInsn_head (pc : Nat) (i : JIn) (s : JS) : (preInsn pc i s).head = s.head := by
  simp only [preInsn]; split <;> split <;> rfl

theorem preBody_head (pc : Nat) (i : JIn) (s : JS) :
    (preBody pc i s).head = s.head.set pc (preBody pc i s).buf.length := by
  simp only [preBody]; split
  · rw [head_exec (fun hd => HK.checkFacts_spec hd _), preInsn_head]
  · rw [preInsn_head]

theorem St.sP_head (i : JIn) (m : Nat) : (St.sP i m).head = (St.s0 i m).head :=
  (head_exec (fun hd => HK.snapN_spec hd _ _) i _).trans
    (head_exec (fun hd => HK.flushBelow_spec hd _) i _)

theorem St.S3_head (i : JIn) (m : Nat) : (St.S3 i m).head = (St.s0 i m).head := by
  have h1 : (St.S1 i m).head = (St.s0 i m).head :=
    (head_exec (fun hd => HK.genInsn_spec hd _ _ _) i _).trans (St.sP_head i m)
  have h2 : (St.S2 i m).head = (St.S1 i m).head := by rw [St.S2_eq]; split <;> rfl
  rw [St.S3_eq]; split
  · rw [head_exec (fun hd => HK.flushBelow_spec hd _), h2, h1]
  · rw [h2, h1]

theorem traj_succ_head (i : JIn) (m : Nat) :
    (traj i (m + 1)).2.head = if (traj i m).1 < i.fc.len ∧ 0 ≤ i.fc.depthAt (traj i m).1 then
      (St.s0 i m).head else (traj i m).2.head := by
  by_cases hp : (traj i m).1 < i.fc.len
  · have e : (traj i (m + 1)).2 = (exec (genStep (traj i m).1) i (traj i m).2).2 := by
      simp only [traj, if_pos hp]
    rw [e, genStep_exec]
    by_cases hd : i.fc.depthAt (traj i m).1 < 0
    · rw [if_pos hd, if_neg (by omega), head_exec (fun hd => HK.clearPcMap_spec hd _ _)]
    · rw [if_neg hd, if_pos ⟨hp, by omega⟩, head_exec (fun hd => HK.clearPcMap_spec hd _ _), postStub_eq,
        head_exec (fun hd => HK.genStub_spec hd _), St.S3_head]
  · simp only [traj, if_neg hp]; rw [if_neg (fun h => hp h.1)]

theorem HdOk.set {i : JIn} {hd : List Int} (h : HdOk i hd) (m : Nat) :
    HdOk i (hd.set (traj i m).1 (St.s0 i m).buf.length) := by
  intro t v ht hv
  rw [List.getElem?_set] at ht
  split at ht
  · rename_i e
    split at ht
    · cases ht; exact ⟨m, e, rfl⟩
    · cases ht
  · exact h t v ht hv

theorem HdOk.s0 {i : JIn} {m : Nat} (h : HdOk i (traj i m).2.head) : HdOk i (St.s0 i m).head := by
  rw [St.s0, preBody_head]; exact h.set m

theorem hdOk_traj (i : JIn) (m : Nat) : HdOk i (traj i m).2.head := by
  induction m with
  | zero =>
    intro t v ht hv
    have : (traj i 0).2.head = List.replicate i.fc.len (-1) := by
      show (startState i).head = _; rw [startState_eq]; rfl
    rw [this, List.getElem?_replicate] at ht
    split at ht
    · cases ht; omega
    · cases ht
  | succ m ih =>
    rw [traj_succ_head]; split
    · exact ih.s0
    · exact ih

theorem hdOk_sP (i : JIn) (m : Nat) : HdOk i (St.sP i m).head := by
  rw [St.sP_head]; exact (hdOk_traj i m).s0

theorem St.s0_tgt {i : JIn} {m : Nat} (ht : i.tgts.getD (traj i m).1 0 ≠ 0) :
    St.s0 i m = { (exec (checkFacts (i.lf.getD (traj i m).1 0)) i (St.sE i m)).2 with
      head := (exec (checkFacts (i.lf.getD (traj i m).1 0)) i (St.sE i m)).2.head.set (traj i m).1
        (exec (checkFacts (i.lf.getD (traj i m).1 0)) i (St.sE i m)).2.buf.length } := by
  simp only [St.s0, St.sE, preBody, if_pos ht]

theorem St.s0_ntgt {i : JIn} {m : Nat} (ht : ¬ i.tgts.getD (traj i m).1 0 ≠ 0) :
    St.s0 i m = { St.sE i m with head := (St.sE i m).head.set (traj i m).1 (St.sE i m).buf.length } := by
  simp only [St.s0, St.sE, preBody, if_neg ht]

theorem St.sE_ltype_tgt {i : JIn} {m : Nat} (ht : i.tgts.getD (traj i m).1 0 ≠ 0) (j : Nat) :
    (St.sE i m).ltype.getD j 0 = 0 := by
  simp only [St.sE, preInsn, if_pos ht, faState]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

/-- At a target, the local types after the checks are unknown or the facts. -/
theorem St.s0_ltype_tgt {i : JIn} {m : Nat} (ht : i.tgts.getD (traj i m).1 0 ≠ 0) {lt : List Nat}
    (himp : impliesF lt (nfact i) (i.lf.getD (traj i m).1 0) = true) (j : Nat) :
    (St.s0 i m).ltype.getD j 0 = 0 ∨ (St.s0 i m).ltype.getD j 0 = lt.getD j 0 := by
  rw [St.s0_tgt ht]
  rcases checkFacts_ltype (i.lf.getD (traj i m).1 0) i (St.sE i m) j with h | ⟨hj, h⟩
  · left; exact h.trans (St.sE_ltype_tgt ht j)
  · have := List.all_eq_true.1 himp j (List.mem_range.2 hj)
    simp only [decide_eq_true_eq] at this
    rcases this with h' | h'
    · left; exact h.trans h'
    · right; exact h.trans h'

end SafeJIT.Jit
