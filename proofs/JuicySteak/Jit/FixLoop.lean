import JuicySteak.Jit.Trace
import JuicySteak.Jit.FixTgt

/-! The fixups recorded by the main loop target pcs below the code length. -/

open Std.Do

namespace JuicySteak.Jit

theorem FT.exec {α} {m : JM α} {i0 : JIn}
    (h : ⦃fun i s => ⌜FT i0 i s⌝⦄ m ⦃⇓ _ i s => ⌜FT i0 i s⌝⦄) (s : JS) (hs : FT i0 i0 s) :
    FT i0 i0 (exec m i0 s).2 := by
  have := h i0 s hs
  simpa [JuicySteak.Jit.exec, wp, Triple] using this

theorem FT.startState (i : JIn) : FT i i (startState i) :=
  FT.exec FT.genPrologue_spec _ ⟨rfl, by simp [FixLt, faState, initState]⟩

theorem traj_FT {i : JIn} (hw : i.fc.CodeWF) (n : Nat) : FT i i (traj i n).2 := by
  induction n with
  | zero => exact FT.startState i
  | succ n ih =>
    simp only [traj]; split
    · exact FT.exec (FT.genStep_spec i hw _) _ ih
    · exact ih

theorem loopEnd_fixLt {i : JIn} (hw : i.fc.CodeWF) : ∀ f ∈ (loopEnd i).fix, f.2 < i.fc.len := by
  rw [loopEnd_eq]; exact (traj_FT hw _).2

end JuicySteak.Jit
