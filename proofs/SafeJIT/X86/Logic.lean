/-
The top-level safety statement and the step-indexed program logic for the
x86-64 process: ports of `SafeJIT/RV/Proc/Theorem.lean`, `Adequacy.lean` and
`Logic.lean`.

`Safe entry segs`: every configuration reachable from an initial state is not
stuck (it has exited, or can step).  `StepOK Inv σ`: at a cycle boundary the
process can step, and every step lands in `Inv` (or exits).  `SafeN n σ`:
the process runs `n` more cycles or syscalls without getting stuck; code
specs are stated over it in continuation-passing style,

  `∀ n σ, P σ → (∀ σ', Q σ σ' → SafeN n σ') → SafeN n σ`.

`stepOK_cycle` turns a bridge lemma (a `TFin` walk of `cycle`) whose memory
events the current memory serves into `StepOK`.
-/
import SafeJIT.X86.Init
import SafeJIT.X86.Step

namespace SafeJIT.X86

open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanX86
open Iris.ProgramLogic
open SafeJIT.Proc (Addr Mem Byte)

/-! ## The theorem -/

/-- One step of the process, ignoring (empty) observations and forks. -/
def Step (c c' : Expr × PState) : Prop := primStep c [] (c'.1, c'.2, [])

/-- Reachability by `Step`. -/
inductive Reach : Expr × PState → Expr × PState → Prop where
  | refl c : Reach c c
  | step {c c' c''} : Step c c' → Reach c' c'' → Reach c c''

def Safe (entry : Addr) (segs : List Segment) : Prop :=
  ∀ argv fs σ₀, Init entry segs argv fs σ₀ →
    ∀ c, Reach (Loop, σ₀) c → PrimStep.NotStuck c

/-! ## Adequacy -/

/-- At a cycle boundary in `σ`, the process can step and every step lands in
`Inv` (or exits). -/
def StepOK (Inv : PState → Prop) (σ : PState) : Prop :=
  (atSyscall σ ∧ (∃ e' σ', syscallStep σ e' σ') ∧
      ∀ e' σ', syscallStep σ e' σ' → e' = Loop → Inv σ') ∨
  (¬ atSyscall σ ∧ wpS σ cycle fun _ σ' => Inv σ')

theorem syscallStep_cases {σ σ' : PState} {e' : Expr} (h : syscallStep σ e' σ') :
    (∃ c, e' = .exited c) ∨ e' = Loop := by
  obtain ⟨-, o, -, ho⟩ := h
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

end

theorem StepOK.mono {I J : PState → Prop} (hIJ : ∀ σ, I σ → J σ) {σ : PState}
    (h : StepOK I σ) : StepOK J σ := by
  rcases h with ⟨he, hex, hall⟩ | ⟨hne, hw⟩
  · exact .inl ⟨he, hex, fun e' σ' hs hl => hIJ _ (hall e' σ' hs hl)⟩
  · exact .inr ⟨hne, wpS_mono _ _ _ _ (fun _ σ' h => hIJ σ' h) hw⟩

/-! ## The step-indexed logic -/

/-- `wpS` distributes over `∀` (it quantifies demonically over executions). -/
theorem wpS_forall {X ι : Type} [Inhabited ι] (m : SailM X) :
    ∀ (σ : PState) (Q : ι → X → PState → Prop),
      (∀ i, wpS σ m (Q i)) → wpS σ m (fun x σ' => ∀ i, Q i x σ') := by
  induction m with
  | pure x => intro σ Q h; exact h
  | impure call k ih =>
    intro σ Q h
    cases call with
    | error e => exact h default
    | ok o =>
      exact ⟨(h default).1, fun v σ' hs => ih v σ' Q fun i => (h i).2 v σ' hs⟩

/-- `σ` runs safely for `n` more cycles or syscalls. -/
def SafeN : Nat → PState → Prop
  | 0, _ => True
  | n + 1, σ => StepOK (SafeN n) σ

@[simp] theorem safeN_zero (σ : PState) : SafeN 0 σ := trivial

theorem SafeN.mono : ∀ {m n : Nat} {σ : PState}, m ≤ n → SafeN n σ → SafeN m σ
  | 0, _, _, _, _ => trivial
  | m + 1, n + 1, _, h, hs =>
    StepOK.mono (fun _ => SafeN.mono (m := m) (n := n) (by omega)) hs
  | _ + 1, 0, _, h, _ => absurd h (by omega)

theorem SafeN.pred {n : Nat} {σ : PState} (h : SafeN (n + 1) σ) : SafeN n σ :=
  h.mono (by omega)

/-- **The step rule** (the `▷` of Iris): consumes one index, for back edges. -/
theorem safeN_later {n : Nat} {σ : PState} (h : StepOK (SafeN n) σ) : SafeN (n + 1) σ := h

/-- **The step rule, same index**, for straight-line code and loops whose
termination is proved by another measure. -/
theorem safeN_step {n : Nat} {σ : PState} (h : StepOK (SafeN n) σ) : SafeN n σ := by
  cases n with
  | zero => trivial
  | succ n => exact StepOK.mono (fun _ h => SafeN.pred h) h

theorem stepOK_safeAll {σ : PState} (h : ∀ n, SafeN n σ) :
    StepOK (fun σ => ∀ n, SafeN n σ) σ := by
  by_cases he : atSyscall σ
  · have hs : ∀ n, StepOK (SafeN n) σ := fun n => h (n + 1)
    refine .inl ⟨he, ?_, fun e' σ' hst hl n => ?_⟩
    · rcases hs 0 with ⟨-, hex, -⟩ | ⟨hne, -⟩
      · exact hex
      · exact absurd he hne
    · rcases hs n with ⟨-, -, hall⟩ | ⟨hne, -⟩
      · exact hall e' σ' hst hl
      · exact absurd he hne
  · refine .inr ⟨he, wpS_forall _ σ (fun n _ σ' => SafeN n σ') fun n => ?_⟩
    rcases h (n + 1) with ⟨he', -⟩ | ⟨-, hw⟩
    · exact absurd he' he
    · exact hw

/-- **Adequacy of `SafeN`.** -/
theorem safe_of_safeN {entry : Addr} {segs : List Segment}
    (h : ∀ argv fs σ₀, Init entry segs argv fs σ₀ → ∀ n, SafeN n σ₀) : Safe entry segs :=
  safe_of_inv h fun _ hσ => stepOK_safeAll hσ

/-! ## The cycle rule -/

/-- **The cycle rule.** A walk of `cycle` from `σ`'s registers (for every
oracle), whose every outcome the memory serves into a state satisfying `Inv`,
gives `StepOK Inv σ` when RIP is not at a `syscall`. -/
theorem stepOK_cycle {Inv : PState → Prop} {σ : PState} {ans : List Ans}
    {P : Regs → List MemEv → Prop} (hns : ¬ atSyscall σ)
    (h : ∀ orc, TFin (fun _ f' _ evs => P f' evs) orc ans σ.regs cycle)
    (hQ : ∀ f' evs, P f' evs → ∃ μ', Serves σ.mem evs μ' ∧ Inv ⟨f', μ', σ.os⟩) :
    StepOK Inv σ :=
  .inr ⟨hns, wpS_cycle_of_tfin h fun f' evs hp => hQ f' evs hp⟩

/-- RIP is not at a `syscall` when the first fetched byte is not `0F`, or the
second is not `05`. -/
theorem not_atSyscall {σ : PState} {b : BitVec 8} (hb : σ.mem.load (σ.regs .RIP) 1 = some b)
    (hne : b ≠ 0x0f#8) : ¬ atSyscall σ := by
  rintro ⟨-, h2⟩
  simp only [Mem.load, Option.bind_eq_bind, Option.pure_def] at hb h2
  cases hc : σ.mem (σ.regs .RIP) with
  | none => simp [hc] at hb
  | some c =>
    simp only [hc, Option.bind_some, Option.some.injEq] at hb h2
    cases hr : σ.mem.cells (σ.regs .RIP + 1) with
    | none => rw [hr] at h2; simp at h2
    | some c' =>
      rw [hr] at h2
      simp only [Option.bind_some, Option.some.injEq] at h2
      subst hb
      unfold syscallInsn at h2
      generalize c.val = v at *
      generalize c'.val = w at *
      apply hne
      bv_decide

end SafeJIT.X86
