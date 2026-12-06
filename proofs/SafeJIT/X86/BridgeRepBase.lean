/-
`rep` string instructions: their `while RCX != 0` loop is a `fuelLoop` with fuel
`2^64` in `SailME Unit`.  `tfin_fuelLoop` walks it by induction on the
iterations, from a lemma for one iteration of the body.
-/
import SafeJIT.X86.TFinCtx
import SafeJIT.X86.BridgeMemBase

namespace SafeJIT.X86

open Sail Sail.ArchSem
open Sail.ArchSem (FreeM)
open LeanX86

/-- `ExceptT.run` for `SailME`: run a program, returning its early exit as an
`Except.error`.  (`PreSailME.run` only applies when the result and the exit
have the same type.) -/
def runE {ε X : Type} : SailME ε X → SailM (Except ε X)
  | .pure v => .pure (.ok v)
  | .impure (.error e) _ => .pure (.error e)
  | .impure (.ok eff) k => .impure eff (fun v => runE (k v))

/-- The continuation of `runE` across a `bind`. -/
def bindContE {ε X Y : Type} (k : X → SailME ε Y) : Except ε X → SailM (Except ε Y)
  | .ok x => runE (k x)
  | .error e => .pure (.error e)

theorem runE_bind {ε X Y : Type} (m : SailME ε X) (k : X → SailME ε Y) :
    runE (FreeM.bind m k) = FreeM.bind (runE m) (bindContE k) := by
  induction m with
  | pure x => rfl
  | impure c k' ih =>
    rcases c with e | eff
    · rfl
    · exact congrArg (FreeM.impure eff) (funext ih)

/-- Split `PreSailME.run` at its first `bind`. -/
theorem run_bind {ε X : Type} (m : SailME ε X) (k : X → SailME ε ε) :
    PreSail.PreSailME.run (m >>= k) = FreeM.bind (runE m) (fun
      | .ok x => PreSail.PreSailME.run (k x)
      | .error e => .pure e) := by
  show PreSail.PreSailME.run (FreeM.bind m k) = _
  induction m with
  | pure x => rfl
  | impure c k' ih =>
    rcases c with e | eff
    · rfl
    · exact congrArg (FreeM.impure eff) (funext ih)

/-- A `fuelLoop` in `SailME ε` that runs `N` iterations from an invariant
`I k` (iteration `k`, loop state, registers, oracle, answers left, events so far):
each of the first `N` iterations yields and re-establishes the invariant, and the
next one finishes into `Q`. -/
theorem tfin_fuelLoop {ε β : Type} (E : SailME ε β)
    (B : Unit → β → SailME ε (ForInStep β)) (N : Nat)
    (I : Nat → β → Regs → Orc → List Ans → List MemEv → Prop)
    (Q : Except ε β → Regs → Orc → List MemEv → Prop)
    (hstep : ∀ k b f orc ans evs0, k < N → I k b f orc ans evs0 →
      TFin (fun r f' orc' evs => ∃ b', r = .ok (.yield b') ∧
        I (k + 1) b' f' orc' (ans.drop (nreads evs)) (evs0 ++ evs)) orc ans f (runE (B () b)))
    (hdone : ∀ b f orc ans evs0, I N b f orc ans evs0 →
      TFin (fun r f' orc' evs => ∃ b', r = .ok (.done b') ∧ Q (.ok b') f' orc' (evs0 ++ evs))
        orc ans f (runE (B () b))) :
    ∀ n k b f orc ans evs0, k ≤ N → N - k < n → I k b f orc ans evs0 →
      TFin (fun r f' orc' evs => Q r f' orc' (evs0 ++ evs)) orc ans f
        (runE (Loop.fuelLoop E B n b)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro k b f orc ans evs0 hk hn hI
    rw [TWalk.fuelLoop_succ]
    show TFin _ orc ans f (runE (FreeM.bind (B () b) (TWalk.fuelStep E B n)))
    rw [runE_bind]
    refine tfin_ctx (fun p => FreeM.bind p (bindContE (TWalk.fuelStep E B n)))
      (IsCtx.bind _) _ ?_
    rcases Nat.lt_or_eq_of_le hk with hk | rfl
    · refine (hstep k b f orc ans evs0 hk hI).mono ?_
      rintro r f' orc' evs ⟨b', rfl, hI'⟩
      refine (ih (k + 1) b' f' orc' _ _ hk (by omega) hI').mono ?_
      intro y f'' o'' evs' hq
      simpa [List.append_assoc] using hq
    · refine (hdone b f orc ans evs0 hI).mono ?_
      rintro r f' orc' evs ⟨b', rfl, hq⟩
      exact tfin_pure _ (by simpa using hq)

/-- `tfin_fuelLoop` from the first iteration. -/
theorem tfin_fuelLoop0 {ε β : Type} (E : SailME ε β)
    (B : Unit → β → SailME ε (ForInStep β)) (N : Nat)
    (I : Nat → β → Regs → Orc → List Ans → List MemEv → Prop)
    (Q : Except ε β → Regs → Orc → List MemEv → Prop)
    (hstep : ∀ k b f orc ans evs0, k < N → I k b f orc ans evs0 →
      TFin (fun r f' orc' evs => ∃ b', r = .ok (.yield b') ∧
        I (k + 1) b' f' orc' (ans.drop (nreads evs)) (evs0 ++ evs)) orc ans f (runE (B () b)))
    (hdone : ∀ b f orc ans evs0, I N b f orc ans evs0 →
      TFin (fun r f' orc' evs => ∃ b', r = .ok (.done b') ∧ Q (.ok b') f' orc' (evs0 ++ evs))
        orc ans f (runE (B () b)))
    (n : Nat) (b : β) (f : Regs) (orc : Orc) (ans : List Ans) (hn : N < n)
    (hI : I 0 b f orc ans []) :
    TFin Q orc ans f (runE (Loop.fuelLoop E B n b)) :=
  (tfin_fuelLoop E B N I Q hstep hdone n 0 b f orc ans [] (Nat.zero_le _) (by omega) hI).mono
    fun _ _ _ _ h => by simpa using h

/-! ## Register-file and vector algebra -/

theorem Regs.set_set (f : Regs) (r : Register) (v w : RegisterType r) :
    (f.set r v).set r w = f.set r w := by
  funext r'; simp only [Regs.set]; split <;> rfl

theorem vu_get_same {α} [Inhabited α] {n} (W : Vector α n) (i : Nat) (hi : i < n) (a : α) :
    (vectorUpdate W i a)[i]! = a := by
  simp [vectorUpdate, hi]

theorem vu_get_other {α} [Inhabited α] {n} (W : Vector α n) (i j : Nat) (h : j ≠ i) (a : α) :
    (vectorUpdate W i a)[j]! = W[j]! := by
  simp [vectorUpdate]
  by_cases hj : j < n
  · simp only [getElem!_pos, hj, Vector.getElem_set!]
    rw [if_neg (Ne.symm h)]
  · simp [getElem!_neg, hj]

theorem vu_vu_same {α} {n} (W : Vector α n) (i : Nat) (a b : α) :
    vectorUpdate (vectorUpdate W i a) i b = vectorUpdate W i b := by
  simp [vectorUpdate]
  ext k hk; simp only [Vector.getElem_set!]; split <;> simp_all

theorem vu_comm {α} {n} (W : Vector α n) (i j : Nat) (h : i ≠ j) (a b : α) :
    vectorUpdate (vectorUpdate W i a) j b = vectorUpdate (vectorUpdate W j b) i a := by
  simp [vectorUpdate]
  ext k hk; simp only [Vector.getElem_set!]; split <;> split <;> simp_all

theorem Regs.set_self (f : Regs) (r : Register) : f.set r (f r) = f := by
  funext r'; simp only [Regs.set]; split
  · subst_vars; rfl
  · rfl

theorem vu_self {α} [Inhabited α] {n} (W : Vector α n) (i : Nat) (hi : i < n) :
    vectorUpdate W i W[i]! = W := by
  ext k hk; simp only [vectorUpdate, Vector.getElem_set!]; split
  · subst_vars; simp [getElem!_pos, hi]
  · rfl

theorem Cfg.set_gpr {g : Regs} (h : Cfg g) (v : RegisterType .GPR) : Cfg (g.set .GPR v) := by
  cases h; constructor <;> simp only [Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, *]

end SafeJIT.X86
