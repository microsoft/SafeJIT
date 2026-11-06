/-
The step-indexed program logic.

`SafeN n σ`: from the cycle boundary `σ`, the process runs for `n` more
instructions/syscalls without getting stuck.  Code specs are stated in
continuation-passing style over `SafeN`:

  `∀ n σ, P σ → (∀ σ', Q σ σ' → SafeN n σ') → SafeN n σ`

which reads "from `P`, the code runs safely until it reaches a state in `Q`,
and then the continuation takes over".  This is the shape of Iris weakest
preconditions with a `▷` per instruction: loops and recursion are proved by
induction on `n`, consuming one index at the back edge (`safeN_later`).
`safe_of_safeN` turns it into `Safe`.
-/
import JuicySteak.Proc.Adequacy

namespace JuicySteak.Proc

open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D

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

theorem StepOK.mono {I J : PState → Prop} (hIJ : ∀ σ, I σ → J σ) {σ : PState}
    (h : StepOK I σ) : StepOK J σ := by
  rcases h with ⟨he, hex, hall⟩ | ⟨hne, hw⟩
  · exact .inl ⟨he, hex, fun e' σ' hs hl => hIJ _ (hall e' σ' hs hl)⟩
  · exact .inr ⟨hne, wpS_mono _ _ _ _ (fun _ σ' h => hIJ σ' h) hw⟩

/-- `σ` runs safely for `n` more cycles or syscalls. -/
def SafeN : Nat → PState → Prop
  | 0, _ => True
  | n + 1, σ => StepOK (SafeN n) σ

@[simp] theorem safeN_zero (σ : PState) : SafeN 0 σ := trivial

theorem safeN_succ (n : Nat) (σ : PState) : SafeN (n + 1) σ ↔ StepOK (SafeN n) σ := Iff.rfl

/-- Running safely for longer implies running safely for less. -/
theorem SafeN.mono : ∀ {m n : Nat} {σ : PState}, m ≤ n → SafeN n σ → SafeN m σ
  | 0, _, _, _, _ => trivial
  | m + 1, n + 1, _, h, hs =>
    StepOK.mono (fun _ => SafeN.mono (m := m) (n := n) (by omega)) hs
  | _ + 1, 0, _, h, _ => absurd h (by omega)

theorem SafeN.pred {n : Nat} {σ : PState} (h : SafeN (n + 1) σ) : SafeN n σ :=
  h.mono (by omega)

/-- **The step rule.** One cycle or syscall whose every outcome is safe for `n`
is safe for `n + 1` (the `▷` of Iris). -/
theorem safeN_later {n : Nat} {σ : PState} (h : StepOK (SafeN n) σ) : SafeN (n + 1) σ := h

/-- **The step rule, same index.** Inside straight-line code, prove the goal for
the next state at the same index; the step index is only needed at back edges. -/
theorem safeN_step {n : Nat} {σ : PState} (h : StepOK (SafeN n) σ) : SafeN n σ := by
  cases n with
  | zero => trivial
  | succ n => exact StepOK.mono (fun _ h => SafeN.pred h) h

theorem stepOK_safeAll {σ : PState} (h : ∀ n, SafeN n σ) : StepOK (fun σ => ∀ n, SafeN n σ) σ := by
  by_cases he : atEcall σ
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

/-- **Adequacy of `SafeN`**: if every initial state runs safely for any number
of steps, the program is `Safe`. -/
theorem safe_of_safeN {entry : Addr} {segs : List Segment}
    (h : ∀ argv fs σ₀, Init entry segs argv fs σ₀ → ∀ n, SafeN n σ₀) : Safe entry segs :=
  safe_of_inv h fun _ hσ => stepOK_safeAll hσ

theorem safeOn_of_safeN {P : List (List Byte) → Prop} {entry : Addr} {segs : List Segment}
    (h : ∀ argv fs σ₀, P argv → Init entry segs argv fs σ₀ → ∀ n, SafeN n σ₀) : SafeOn P entry segs :=
  safeOn_of_inv h fun _ hσ => stepOK_safeAll hσ

/-! ## Memory facts for frame reasoning -/

namespace Mem

/-- A store only writes writable bytes, so a non-writable cell is unchanged. -/
theorem store_of_not_w (μ : Mem) (a : Addr) (n : Nat) (w : BitVec (8 * n)) (x : Addr)
    (hw : μ.writable a n) (c : Cell) (hx : μ x = some c) (hc : c.perm.w = false) :
    μ.store a n w x = some c := by
  unfold store
  split
  · next hr =>
    exfalso
    obtain ⟨-, hall⟩ := hw
    have hi : (x - a).toNat < n := by simpa [inRange] using hr
    obtain ⟨c', hc', hw'⟩ := hall _ hi
    have : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [this, hx] at hc'
    cases hc'; simp_all
  · exact hx

end Mem

/-- Loading a segment without write permission survives any (permitted) store. -/
theorem Segment.loaded_store {s : Segment} (hs : s.perm.w = false) {μ : Mem} (h : s.loaded μ)
    {a : Addr} {n : Nat} (w : BitVec (8 * n)) (hw : μ.writable a n) : s.loaded (μ.store a n w) :=
  fun i hi => μ.store_of_not_w a n w _ hw _ (h i hi) hs

end JuicySteak.Proc
