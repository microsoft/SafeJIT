/-
Reasoning about one Sail computation of the process, without Iris.

* `wpS σ m Q`: every execution of `m` from `σ` under `procStep`'s event
  semantics (`evStep`) can always take its next event and ends in a state
  satisfying `Q`.  The only nondeterminism is `choose` (Sail's undefined
  values), which `wpS` quantifies over.
* `pexec orc σ m`: a functional executor of the same semantics, answering
  `choose` from an oracle; `wpS_of_pexec` reduces `wpS` to one run of the
  executor per oracle.
* `reach_of_wpS`: what `wpS` says about the process language's
  configurations.
-/
import SafeJIT.RV.Proc.Lang
import SafeJIT.RV.MachCSL.ArchReset

namespace SafeJIT.Proc

open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanRV64D
open MachCSL (akIfetch akExcl AK)

/-! ## Decidable memory predicates -/

namespace Mem

/-- Boolean version of `Mem.can`. -/
def canB (μ : Mem) (p : Perm → Bool) (a : Addr) (n : Nat) : Bool :=
  decide (a.toNat + n ≤ 2 ^ 64) &&
    (List.range n).all fun i => match μ (a + BitVec.ofNat 64 i) with
      | some c => p c.perm
      | none => false

theorem canB_iff (μ : Mem) (p : Perm → Bool) (a : Addr) (n : Nat) :
    μ.canB p a n = true ↔ μ.can p a n := by
  unfold canB can
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  apply and_congr Iff.rfl
  apply forall_congr'; intro i; apply imp_congr Iff.rfl
  split <;> simp_all

instance (μ : Mem) (p : Perm → Bool) (a : Addr) (n : Nat) : Decidable (μ.can p a n) :=
  decidable_of_iff _ (canB_iff μ p a n)

instance (μ : Mem) (a : Addr) (n : Nat) : Decidable (μ.readable a n) :=
  inferInstanceAs (Decidable (μ.can _ a n))
instance (μ : Mem) (a : Addr) (n : Nat) : Decidable (μ.writable a n) :=
  inferInstanceAs (Decidable (μ.can _ a n))
instance (μ : Mem) (a : Addr) (n : Nat) : Decidable (μ.executable a n) :=
  inferInstanceAs (Decidable (μ.can _ a n))
instance (μ : Mem) (a : Addr) (n : Nat) : Decidable (μ.clean a n) :=
  inferInstanceAs (Decidable (∀ i < n, _))
instance (μ : Mem) (a : Addr) (n : Nat) : Decidable (μ.fetchable a n) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Mem

/-- The protection an access of kind `ak` needs on its footprint. -/
def accessOk (μ : Mem) (ak : AK) (a : Addr) (n : Nat) : Prop :=
  if akIfetch ak then μ.fetchable a n
  else if akExcl ak then μ.readable a n ∧ μ.writable a n
  else μ.readable a n

instance (μ : Mem) (ak : AK) (a : Addr) (n : Nat) : Decidable (accessOk μ ak a n) := by
  unfold accessOk; split
  · infer_instance
  · split <;> infer_instance

/-! ## The weakest precondition of a Sail computation -/

/-- Every execution of `m` from `σ` keeps stepping and ends in `Q`. -/
def wpS {X : Type} : PState → SailM X → (X → PState → Prop) → Prop
  | σ, .pure x, Q => Q x σ
  | _, .impure (.error _) _, _ => False
  | σ, .impure (.ok o) k, Q =>
      (∃ v σ', evStep o σ v σ') ∧ ∀ v σ', evStep o σ v σ' → wpS σ' (k v) Q

@[simp] theorem wpS_pure {X : Type} (σ : PState) (x : X) (Q : X → PState → Prop) :
    wpS σ (pure x) Q ↔ Q x σ := Iff.rfl

theorem wpS_mono {X : Type} (m : SailM X) :
    ∀ (σ : PState) (Q Q' : X → PState → Prop), (∀ x σ', Q x σ' → Q' x σ') →
      wpS σ m Q → wpS σ m Q' := by
  induction m with
  | pure x => intro σ Q Q' hQ h; exact hQ _ _ h
  | impure call k ih =>
    intro σ Q Q' hQ h
    cases call with
    | error e => exact h
    | ok o => exact ⟨h.1, fun v σ' hs => ih v σ' Q Q' hQ (h.2 v σ' hs)⟩

theorem wpS_bind {X Y : Type} (m : SailM X) (f : X → SailM Y) :
    ∀ (σ : PState) (Q : Y → PState → Prop),
      wpS σ (m >>= f) Q ↔ wpS σ m (fun x σ' => wpS σ' (f x) Q) := by
  induction m with
  | pure x => intro σ Q; exact Iff.rfl
  | impure call k ih =>
    intro σ Q
    cases call with
    | error e => exact Iff.rfl
    | ok o =>
      show (_ ∧ ∀ v σ', evStep o σ v σ' → wpS σ' (k v >>= f) Q) ↔ _
      exact and_congr Iff.rfl (forall_congr' fun v => forall_congr' fun σ' =>
        imp_congr Iff.rfl (ih v σ' Q))

/-! ## The executor -/

/-- Register writes the process may perform: anything but leaving User mode. -/
def regWriteOk (r : Register) (v : RegisterType r) : Bool :=
  if h : r = .cur_privilege then
    match (cast (congrArg RegisterType h) v : Privilege) with
    | .User => true
    | _ => false
  else true

theorem evStep_regWrite (r : Register) (v : RegisterType r) (u : PUnit) (σ σ' : PState) :
    evStep (.regWrite r v) σ u σ' ↔ regWriteOk r v = true ∧ σ' = σ.setReg r v := by
  by_cases hr : r = .cur_privilege
  · subst hr; cases v <;> simp [evStep, regWriteOk]
  · have : regWriteOk r v = true := by unfold regWriteOk; split <;> simp_all
    simp [evStep, hr, this]

/-- Answers to `choose` events, in order. -/
abbrev Orc := Nat → (p : Sail.Primitive) → p.reflect

def Orc.tail (orc : Orc) : Orc := fun i => orc (i + 1)

instance : Inhabited Orc := ⟨fun _ p => match p with
  | .bool => false | .bit => 0 | .int => 0 | .nat => 0 | .string => ""
  | .fin _ => 0 | .bitvector _ => 0⟩

/-- Run `m` from `σ`, answering `choose` from `orc`.  `none` iff the run
gets stuck (exactly when `procStep` has no step). -/
def pexec {X : Type} : Orc → PState → SailM X → Option (X × PState × Orc)
  | orc, σ, .pure x => some (x, σ, orc)
  | _, _, .impure (.error _) _ => none
  | orc, σ, .impure (.ok o) k =>
    match o, k with
    | .regRead r, k => pexec orc σ (k (σ.regs r))
    | .regWrite r v, k => if regWriteOk r v then pexec orc (σ.setReg r v) (k ()) else none
    | .memRead n _ req, k =>
        match σ.mem.load req.pa n with
        | some w => if accessOk σ.mem req.access_kind req.pa n then pexec orc σ (k (.Ok (w, none)))
                    else none
        | none => none
    | .memWrite n _ req, k =>
        match req.value with
        | some w =>
            if σ.mem.readable req.pa n ∧ σ.mem.writable req.pa n then
              pexec orc { σ with mem := σ.mem.store req.pa n w } (k (.Ok (some true)))
            else none
        | none => none
    | .readRam .., _ => none
    | .writeRam .., _ => none
    | .barrier _, k => pexec orc σ (k ())
    | .cacheOp _, k => pexec orc σ (k ())
    | .tlbi _, k => pexec orc σ (k ())
    | .translationStart _, k => pexec orc σ (k ())
    | .translationEnd _, k => pexec orc σ (k ())
    | .takeException _, k => pexec orc σ (k ())
    | .returnException _, k => pexec orc σ (k ())
    | .cycleCount, k => pexec orc σ (k ())
    | .getCycleCount, k => pexec orc σ (k (0 : Nat))
    | .message _, k => pexec orc σ (k ())
    | .choose p, k => pexec orc.tail σ (k (orc 0 p))

theorem pexec_bind {X Y : Type} (m : SailM X) (f : X → SailM Y) :
    ∀ (orc : Orc) (σ : PState), pexec orc σ (m >>= f) =
      (pexec orc σ m).bind (fun r => pexec r.2.2 r.2.1 (f r.1)) := by
  induction m with
  | pure x => intro orc σ; rfl
  | impure call k ih =>
    intro orc σ
    cases call with
    | error e => rfl
    | ok o =>
      show pexec orc σ (FreeM.impure (.ok o) (fun v => k v >>= f)) = _
      cases o <;> simp only [pexec] <;> (repeat' split) <;> simp_all [Option.bind]

/-- An oracle answering `v` first, then `orc`. -/
noncomputable def Orc.cons {p : Sail.Primitive} (v : p.reflect) (orc : Orc) : Orc :=
  open Classical in
  fun i p' => match i with
    | 0 => if h : p = p' then h ▸ v else (default : Orc) 0 p'
    | i + 1 => orc i p'

@[simp] theorem Orc.cons_zero {p : Sail.Primitive} (v : p.reflect) (orc : Orc) :
    Orc.cons v orc 0 p = v := by simp [Orc.cons]

@[simp] theorem Orc.cons_tail {p : Sail.Primitive} (v : p.reflect) (orc : Orc) :
    (Orc.cons v orc).tail = orc := rfl

/-- **Executor soundness**: if every oracle's run succeeds into `Q`, every
execution does. -/
theorem wpS_of_pexec {X : Type} (m : SailM X) :
    ∀ (σ : PState) (Q : X → PState → Prop),
      (∀ orc, ∃ x σ' orc', pexec orc σ m = some (x, σ', orc') ∧ Q x σ') → wpS σ m Q := by
  induction m with
  | pure x =>
    intro σ Q h
    obtain ⟨x', σ', orc', he, hq⟩ := h default
    simp only [pexec, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he; exact hq
  | impure call k ih =>
    intro σ Q h
    cases call with
    | error e => obtain ⟨_, _, _, he, _⟩ := h default; simp [pexec] at he
    | ok o =>
      have h0 := h default
      cases o
      case regRead r =>
        refine ⟨⟨_, _, rfl, rfl⟩, ?_⟩
        rintro v σ' ⟨rfl, rfl⟩
        exact ih _ _ _ fun orc => by simpa [pexec] using h orc
      case regWrite r v =>
        by_cases hr : regWriteOk r v = true
        · refine ⟨⟨(), σ.setReg r v, (evStep_regWrite ..).2 ⟨hr, rfl⟩⟩, ?_⟩
          rintro ⟨⟩ σ' hs
          obtain ⟨-, rfl⟩ := (evStep_regWrite ..).1 hs
          exact ih _ _ _ fun orc => by simpa [pexec, hr] using h orc
        · simp [pexec, hr] at h0
      case memRead n vasize req =>
        simp only [pexec] at h h0
        split at h0
        · rename_i w hw
          split at h0
          · rename_i hok
            refine ⟨⟨_, σ, rfl, w, hw, rfl, ?_⟩, ?_⟩
            · simpa [accessOk] using hok
            rintro v σ' ⟨rfl, w', hw', rfl, -⟩
            rw [hw] at hw'; cases hw'
            exact ih _ _ _ fun orc => by simpa [hw, hok] using h orc
          · simp at h0
        · simp at h0
      case memWrite n vasize req =>
        simp only [pexec] at h h0
        split at h0
        · rename_i w hw
          split at h0
          · rename_i hok
            refine ⟨⟨_, _, w, hw, hok.1, hok.2, rfl, rfl⟩, ?_⟩
            rintro v σ' ⟨w', hw', -, -, rfl, rfl⟩
            rw [hw] at hw'; cases hw'
            exact ih _ _ _ fun orc => by simpa [hw, hok] using h orc
          · simp at h0
        · simp at h0
      case readRam => simp [pexec] at h0
      case writeRam => simp [pexec] at h0
      case getCycleCount =>
        refine ⟨⟨_, _, rfl, rfl⟩, ?_⟩
        rintro v σ' ⟨rfl, rfl⟩
        exact ih _ _ _ fun orc => by simpa [pexec] using h orc
      case choose p =>
        refine ⟨⟨(default : Orc) 0 p, σ, rfl⟩, ?_⟩
        rintro v σ' rfl
        refine ih _ _ _ fun orc => ?_
        simpa [pexec] using h (Orc.cons v orc)
      all_goals
        refine ⟨⟨(), σ, rfl⟩, ?_⟩
        rintro ⟨⟩ σ' rfl
        exact ih _ _ _ fun orc => by simpa [pexec] using h orc

end SafeJIT.Proc
