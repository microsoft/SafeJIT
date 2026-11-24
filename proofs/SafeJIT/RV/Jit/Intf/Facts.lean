import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.Ops
import SafeJIT.RV.Jit.FactsTy

/-! The interface of `SafeJIT.Jit.Facts`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# The checks of the loop facts

At the entry of a loop head, `checkFacts` checks the facts about the types of the locals that the
code from the head on assumes, and deoptimizes if they don't hold.
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem checkOne_ltype (l t : Nat) (i : JIn) (s : JS) :
    (exec (checkOne l t) i s).2.ltype = s.ltype.set l t :=
  triple_exec (LK.checkOne_spec s.ltype l t) i s rfl

/-- The local types after `checkN f l n`: those of the checked locals are their facts. -/
theorem checkN_ltype (f : BitVec 64) (n l : Nat) (i : JIn) (s : JS) (j : Nat) :
    (exec (checkN f l n) i s).2.ltype.getD j 0 = s.ltype.getD j 0 ∨
      (l ≤ j ∧ j < l + n ∧ (exec (checkN f l n) i s).2.ltype.getD j 0 = factOf f j) := by
  induction n generalizing l s with
  | zero => left; rfl
  | succ n ih =>
    simp only [checkN]
    split
    · rcases ih (l + 1) s with h | ⟨a, b, c⟩
      · left; exact h
      · right; exact ⟨by omega, by omega, c⟩
    rw [exec_bind]
    generalize e : exec (checkOne l (factOf f l)) i s = r
    have h1 : r.2.ltype.getD j 0 = s.ltype.getD j 0 ∨ (j = l ∧ r.2.ltype.getD j 0 = factOf f j) := by
      rw [← e, checkOne_ltype]
      by_cases hj : j = l
      · subst hj
        by_cases hl : j < s.ltype.length
        · right; simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hl]
        · left; simp [List.getD_eq_getElem?_getD, List.getElem?_set, hl]
      · left; simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
    rcases ih (l + 1) r.2 with h | ⟨a, b, c⟩
    · rw [h]; rcases h1 with h1 | ⟨rfl, h1⟩
      · left; exact h1
      · right; exact ⟨Nat.le_refl _, by omega, h1⟩
    · right; exact ⟨by omega, by omega, c⟩

theorem checkFacts_ltype (f : BitVec 64) (i : JIn) (s : JS) (j : Nat) :
    (exec (checkFacts f) i s).2.ltype.getD j 0 = s.ltype.getD j 0 ∨
      (j < nfact i ∧ (exec (checkFacts f) i s).2.ltype.getD j 0 = factOf f j) := by
  have := checkN_ltype f (nfact i) 0 i s j
  simp only [checkFacts, exec_bind, exec_read] at this ⊢
  rcases this with h | ⟨-, h1, h2⟩
  · left; exact h
  · right; exact ⟨by omega, h2⟩

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {q : Nat} {s : JS} {ls st : List (BitVec 64)}

/-- The checks of the loop facts `fa`: they deoptimize to `q`, or establish the local types. -/
spec_theorem wp_checkFacts {fa : BitVec 64} (hr : RegsOk ε x ls) (hls : ls.length = ε.i.fc.nlocals)
    (hs : StW s) (hc : CF ε.i q s (exec (checkFacts fa) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ ltV s.ltype ls -∗ jRes ε Φ ls st -∗
      ((∀ x', ⌜RegsOk ε x' ls ∧ (exec (checkFacts fa) ε.i s).2.guards ≠ []⌝ -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B q, x', f⟩) {{ Φ }}) ∧
       (∀ x', ⌜RegsOk ε x' ls⌝ -∗ ltV (exec (checkFacts fa) ε.i s).2.ltype ls -∗ jRes ε Φ ls st -∗
          WP (AExpr.run ⟨ipc ε.B (exec (checkFacts fa) ε.i s).2.buf.length, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
