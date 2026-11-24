import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.LibcSys
import SafeJIT.Sep.Model.Malloc
import SafeJIT.RV.Sep.LayoutRV

/-! The interface of `SafeJIT.Sep.Malloc`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Registers a call may change. -/
def callerSaved : List Nat := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]
omit G in
/-- After a call that clobbers `rs`, the register file as updates of the old one. -/
theorem clobbers_eq {x x' : Nat → BitVec 64} {rs : List Nat} (h : Clobbers x x' rs) (h0 : 0 ∉ rs) :
    x' = rs.foldl (fun y j => updX y j (x' j)) x := by
  have key : ∀ (l : List Nat) (y : Nat → BitVec 64) i, 0 ∉ l →
      l.foldl (fun y j => updX y j (x' j)) y i = if i ∈ l then x' i else y i := by
    intro l; induction l with
    | nil => intro y i _; simp
    | cons j l ih =>
      intro y i hl
      simp only [List.mem_cons, not_or] at hl
      simp only [List.foldl, ih _ _ hl.2, List.mem_cons]
      by_cases hi : i ∈ l
      · simp [hi]
      · by_cases hj : i = j
        · subst hj; simp [updX, Ne.symm hl.1]
        · simp [hi, hj, updX]
  funext i
  rw [key _ _ _ h0]
  split
  · rfl
  · exact h i ‹_›
/-- The RV64 globals, for tactics that need numerals (`bv_omega`). -/
theorem binsAddr_rv : binsAddr = &bins#64 := rfl

/-! ## `malloc` -/

omit G in
theorem clob_restore {x y : Nat → BitVec 64} {rs : List Nat} {r : Nat} {v : BitVec 64}
    (hcl : Clobbers x y rs) (h : v = x r) : Clobbers x (updX y r v) rs := by
  intro j hj; simp only [updX]; split
  · next e => rw [e.1, h]
  · exact hcl j hj
omit G in
theorem clob_set {x y : Nat → BitVec 64} {rs : List Nat} {r : Nat} {v : BitVec 64}
    (hcl : Clobbers x y rs) (h : r ∈ rs) : Clobbers x (updX y r v) rs := by
  intro j hj; simp only [updX]; split
  · next e => exact absurd (e.1 ▸ h) hj
  · exact hcl j hj
/-- Prove `Clobbers x (updX … ) rs` from a hypothesis about the base registers: each update
writes a register in `rs` or restores its value from `x`. -/
macro "clob_auto" : tactic => `(tactic| repeat (first
  | assumption
  | refine clob_set ?_ (by decide)
  | refine clob_restore ?_ rfl))
/-- `malloc(n)`: `0`, or a fresh zero-filled block of `n` bytes. -/
spec_theorem malloc_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ allocInv -∗ slots (x 2 - 48) 6 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        (⌜x' 10 = 0⌝ ∨ mblock (x' 10) (x 10).toNat (List.replicate (x 10).toNat 0)) -∗
        allocInv -∗ slots (x 2 - 48) 6 -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&malloc#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
