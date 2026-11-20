import SafeJITX86.Jit.XHeadKeep
import SafeJITX86.Jit.XPcMap

/-!
# The loop heads of the x86 compile model

The compiler records in `head` where the body of each step it has compiled starts (after the
checks of the loop facts). `XHdOk` says that every recorded head is the start of the body of some
step of the main loop; it holds for the states of the main loop (as `SafeJIT.Jit.HdOk` on RV64).
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- The state after the checks of the loop facts (at a target) in a reachable step at `pc`. -/
def xjPreChk (pc : Nat) (i : JIn) (s : JS) : JS :=
  if i.tgts.getD pc 0 ≠ 0 then (jexec (checkFacts (i.lf.getD pc 0)) i (xjPreInsn pc i s)).2
  else xjPreInsn pc i s

theorem xjPreBody_eq (pc : Nat) (i : JIn) (s : JS) :
    xjPreBody pc i s = { xjPreChk pc i s with
      head := (xjPreChk pc i s).head.set pc (xjPreChk pc i s).buf.length } := rfl

theorem xjPreInsn_head (pc : Nat) (i : JIn) (s : JS) : (xjPreInsn pc i s).head = s.head := by
  simp only [xjPreInsn]; split <;> rfl

theorem xjPreChk_head (pc : Nat) (i : JIn) (s : JS) : (xjPreChk pc i s).head = s.head := by
  unfold xjPreChk; split
  · rw [xhk_exec (fun hd => XHK.checkFacts_spec (hd := hd) _), xjPreInsn_head]
  · exact xjPreInsn_head pc i s

theorem xjPreBody_head (pc : Nat) (i : JIn) (s : JS) :
    (xjPreBody pc i s).head = s.head.set pc (xjPreBody pc i s).buf.length := by
  rw [xjPreBody_eq]; dsimp only; rw [xjPreChk_head]

theorem xjtraj_succ_head (i : JIn) (m : Nat) :
    (xjTraj i (m + 1)).2.head = if (xjTraj i m).1 < i.fc.len ∧ 0 ≤ i.fc.depthAt (xjTraj i m).1 then
      (xjPreBody (xjTraj i m).1 i (xjTraj i m).2).head else (xjTraj i m).2.head := by
  by_cases hp : (xjTraj i m).1 < i.fc.len
  · have e : (xjTraj i (m + 1)).2 = (jexec (genStep (xjTraj i m).1) i (xjTraj i m).2).2 := by
      simp only [xjTraj, if_pos hp]
    rw [e, xjexec_genStep]
    by_cases hd : i.fc.depthAt (xjTraj i m).1 < 0
    · rw [if_pos hd, if_neg (by omega)]
      obtain ⟨⟨P, hP⟩, -⟩ := xjexec_clearPcMap i ((xjTraj i m).1 + 1)
        (opSize (i.fc.byte (xjTraj i m).1) - 1) { (xjTraj i m).2 with pcMap := (xjTraj i m).2.pcMap.set (xjTraj i m).1 (-1) }
      rw [hP]
    · rw [if_neg hd, if_pos ⟨hp, by omega⟩]
      obtain ⟨⟨P, hP⟩, -⟩ := xjexec_clearPcMap i ((xjTraj i m).1 + 1)
        (opSize (i.fc.byte (xjTraj i m).1) + (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).1 - 1)
        (xjPostStub (xjTraj i m).1 i (xjTraj i m).2).2
      dsimp only; rw [hP]; dsimp only
      simp only [xjPostStubG]
      rw [xhk_exec (fun hd => XHK.genStub_spec (hd := hd) _),
        xhk_exec (fun hd => XHK.genInsn_spec (hd := hd) _ _ _)]
  · simp only [xjTraj, if_neg hp]; rw [if_neg (fun h => hp h.1)]

/-- Every recorded loop head is where the body of a (reachable) step of the main loop starts. -/
def XHdOk (i : JIn) (hd : List Int) : Prop :=
  ∀ t v, hd[t]? = some v → 0 ≤ v → ∃ m, (xjTraj i m).1 = t ∧ (xjTraj i m).1 < i.fc.len ∧
    0 ≤ i.fc.depthAt (xjTraj i m).1 ∧ v = ((xjPreBody (xjTraj i m).1 i (xjTraj i m).2).buf.length : Int)

theorem XHdOk.set {i : JIn} {hd : List Int} (h : XHdOk i hd) (m : Nat) (hp : (xjTraj i m).1 < i.fc.len)
    (hd0 : 0 ≤ i.fc.depthAt (xjTraj i m).1) :
    XHdOk i (hd.set (xjTraj i m).1 (xjPreBody (xjTraj i m).1 i (xjTraj i m).2).buf.length) := by
  intro t v ht hv
  rw [List.getElem?_set] at ht
  split at ht
  · rename_i e
    split at ht
    · cases ht; exact ⟨m, e, hp, hd0, rfl⟩
    · cases ht
  · exact h t v ht hv

theorem xj_hdOk_traj (i : JIn) (m : Nat) : XHdOk i (xjTraj i m).2.head := by
  induction m with
  | zero =>
    intro t v ht hv
    have : (xjTraj i 0).2.head = List.replicate i.fc.len (-1) := by
      show (xjStart i).head = _; rw [xjStart_eq]; rfl
    rw [this, List.getElem?_replicate] at ht
    split at ht
    · cases ht; omega
    · cases ht
  | succ m ih =>
    rw [xjtraj_succ_head]; split
    · rename_i hp
      rw [xjPreBody_head]; exact ih.set m hp.1 hp.2
    · exact ih

theorem xj_getD_set_le {l : List Int} {p t : Nat} {v : Int} {n : Nat} (hl : ∀ t, l.getD t (-1) ≤ n)
    (hv : v ≤ n) : (l.set p v).getD t (-1) ≤ n := by
  have := hl t
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set] at this ⊢
  split
  · split
    · simpa using hv
    · simp
  · exact this

end SafeJIT.X86.Jit
