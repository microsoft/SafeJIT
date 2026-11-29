/-
Adequacy at the granularity of cycles: `Safe` follows from a state invariant
that every cycle and every syscall preserves without getting stuck.

This is the bridge between the process language's event-by-event steps and
reasoning about whole instructions (`wpS` of `cycle`).
-/
import SafeJIT.RV.Proc.Exec
import SafeJIT.RV.Proc.Theorem

namespace SafeJIT.Proc

open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open Iris.ProgramLogic

/-- At a cycle boundary in `σ`, the process can step and every step lands in
`Inv` (or exits). -/
def StepOK (Inv : PState → Prop) (σ : PState) : Prop :=
  (atEcall σ ∧ (∃ e' σ', syscallStep σ e' σ') ∧
      ∀ e' σ', syscallStep σ e' σ' → e' = Loop → Inv σ') ∨
  (¬ atEcall σ ∧ wpS σ cycle fun _ σ' => Inv σ')

/-- A syscall either exits or returns to a cycle boundary. -/
theorem syscallStep_cases {σ σ' : PState} {e' : Expr} (h : syscallStep σ e' σ') :
    (∃ c, e' = .exited c) ∨ e' = Loop := by
  obtain ⟨o, -, ho⟩ := h
  cases o with
  | exit c => exact .inl ⟨c, ho.1⟩
  | ret r μ os => exact .inr ho.1

section
variable (Inv : PState → Prop)

/-- The configurations reachable under the invariant. -/
def Good : Expr × PState → Prop
  | (.exited _, _) => True
  | (.run m, σ) => wpS σ m fun _ σ' => Inv σ'

variable {Inv}

theorem good_notStuck (hstep : ∀ σ, Inv σ → StepOK Inv σ) :
    ∀ c, Good Inv c → PrimStep.NotStuck (Val := Val) c
  | (.exited _, _), _ => .inl rfl
  | (.run (.pure ()), σ), h => by
    refine .inr ?_
    rcases hstep σ h with ⟨he, ⟨e', σ', hs⟩, -⟩ | ⟨hne, -⟩
    · exact ⟨[], e', σ', [], rfl, rfl, .inl ⟨he, hs⟩⟩
    · exact ⟨[], _, σ, [], rfl, rfl, .inr ⟨hne, rfl, rfl⟩⟩
  | (.run (.impure (.error _) _), _), h => h.elim
  | (.run (.impure (.ok o) k), σ), h => by
    obtain ⟨⟨v, σ', hs⟩, -⟩ := h
    exact .inr ⟨[], _, σ', [], rfl, rfl, v, rfl, hs⟩

theorem good_step (hstep : ∀ σ, Inv σ → StepOK Inv σ) :
    ∀ c c', Good Inv c → Step c c' → Good Inv c'
  | (.exited _, _), _, _, h => h.2.2.elim
  | (.run (.pure ()), σ), (e', σ'), hg, ⟨_, _, h⟩ => by
    rcases h with ⟨he, hs⟩ | ⟨hne, h1, h2⟩
    · rcases hstep σ hg with ⟨-, -, hinv⟩ | ⟨hne, -⟩
      · rcases syscallStep_cases hs with ⟨c, rfl⟩ | rfl
        · trivial
        · exact hinv _ _ hs rfl
      · exact absurd he hne
    · cases h1; cases h2
      rcases hstep _ hg with ⟨he, -⟩ | ⟨-, hw⟩
      · exact absurd he hne
      · exact hw
  | (.run (.impure (.error _) _), _), _, hg, _ => hg.elim
  | (.run (.impure (.ok o) k), σ), (e', σ'), hg, ⟨_, _, v, he, hs⟩ => by
    cases he; exact hg.2 v σ' hs

/-- **Adequacy**: an invariant that holds initially and is preserved by
every cycle and syscall proves `Safe`. -/
theorem safe_of_inv {entry : Addr} {segs : List Segment}
    (hinit : ∀ argv fs σ₀, Init entry segs argv fs σ₀ → Inv σ₀)
    (hstep : ∀ σ, Inv σ → StepOK Inv σ) : Safe entry segs := by
  intro argv fs σ₀ h₀ c hr
  suffices ∀ c c', Reach c c' → Good Inv c → Good Inv c' from
    good_notStuck hstep c (this _ _ hr (hinit argv fs σ₀ h₀))
  intro c c' hr
  induction hr with
  | refl => exact id
  | step hs _ ih => exact fun hg => ih (good_step hstep _ _ hg hs)

/-- `safe_of_inv`, for the argument lists satisfying `P`. -/
theorem safeOn_of_inv {P : List (List Byte) → Prop} {entry : Addr} {segs : List Segment}
    (hinit : ∀ argv fs σ₀, P argv → Init entry segs argv fs σ₀ → Inv σ₀)
    (hstep : ∀ σ, Inv σ → StepOK Inv σ) : SafeOn P entry segs := by
  intro argv fs σ₀ hp h₀ c hr
  suffices ∀ c c', Reach c c' → Good Inv c → Good Inv c' from
    good_notStuck hstep c (this _ _ hr (hinit argv fs σ₀ hp h₀))
  intro c c' hr
  induction hr with
  | refl => exact id
  | step hs _ ih => exact fun hg => ih (good_step hstep _ _ hg hs)


/-- Events never change the kernel state. -/
theorem evStep_os {o} {σ σ' : PState} {v}
    (h : evStep o σ v σ') : σ'.os = σ.os := by
  revert h
  unfold evStep
  split <;> intro h <;> grind

/-- A step keeps the kernel state, or returns from a syscall to a cycle boundary. -/
theorem step_os {c c' : Expr × PState} (h : Step c c') : c'.2.os = c.2.os ∨ c'.1 = Loop := by
  obtain ⟨e, σ⟩ := c
  obtain ⟨e', σ'⟩ := c'
  obtain ⟨-, -, h⟩ := h
  cases e with
  | exited _ => exact h.elim
  | run m =>
    cases m with
    | pure _ =>
      rcases h with ⟨-, o, -, ho⟩ | ⟨-, -, rfl⟩
      · cases o with
        | exit c => exact .inl (by rw [ho.2])
        | ret r μ os => exact .inr ho.1
      · exact .inl rfl
    | impure call k =>
      cases call with
      | error _ => exact h.elim
      | ok o => obtain ⟨v, -, hs⟩ := h; exact .inl (evStep_os hs)

/-- **Adequacy for output**: if the invariant also bounds the output, so does
every reachable configuration. -/
theorem outputOn_of_inv {P : List (List Byte) → Prop} {ok : List Byte → Prop} {entry : Addr}
    {segs : List Segment}
    (hinit : ∀ argv fs σ₀, P argv → Init entry segs argv fs σ₀ → Inv σ₀)
    (hstep : ∀ σ, Inv σ → StepOK Inv σ) (hok : ∀ σ, Inv σ → ok (stdoutOf σ.os.out)) :
    OutputOn P ok entry segs := by
  intro argv fs σ₀ hp h₀ c hr
  have h₀' := hinit argv fs σ₀ hp h₀
  suffices ∀ c c', Reach c c' → Good Inv c ∧ ok (stdoutOf c.2.os.out) →
      Good Inv c' ∧ ok (stdoutOf c'.2.os.out) from (this _ _ hr ⟨h₀', hok _ h₀'⟩).2
  intro c c' hr
  induction hr with
  | refl => exact id
  | @step c₁ c₂ _ hs _ ih =>
    intro ⟨hg, ho⟩
    have hg' := good_step hstep _ _ hg hs
    refine ih ⟨hg', ?_⟩
    rcases step_os hs with he | he
    · rw [he]; exact ho
    · obtain ⟨e₂, σ₂⟩ := c₂
      dsimp only at he; subst he
      exact hok _ hg'

end

end SafeJIT.Proc
