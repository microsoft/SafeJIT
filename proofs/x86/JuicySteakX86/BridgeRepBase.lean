/-
`rep` string instructions: their `while RCX != 0` loop is a `fuelLoop` with fuel
`2^64` in `ExceptT Unit SailM`.  `tfin_fuelLoop` walks it by induction on the
iterations, from a lemma for one iteration of the body.
-/
import JuicySteakX86.TFinCtx
import JuicySteakX86.BridgeMemBase

namespace JuicySteak.X86

open Sail Sail.ConcurrencyInterfaceV1
open Sail.ArchSem (FreeM)
open LeanX86

/-- A `fuelLoop` in `ExceptT ε SailM` that runs `N` iterations from an invariant
`I k` (iteration `k`, loop state, registers, oracle, answers left, events so far):
each of the first `N` iterations yields and re-establishes the invariant, and the
next one finishes into `Q`. -/
theorem tfin_fuelLoop {ε β : Type} (E : ExceptT ε SailM β)
    (B : Unit → β → ExceptT ε SailM (ForInStep β)) (N : Nat)
    (I : Nat → β → Regs → Orc → List Ans → List MemEv → Prop)
    (Q : Except ε β → Regs → Orc → List MemEv → Prop)
    (hstep : ∀ k b f orc ans evs0, k < N → I k b f orc ans evs0 →
      TFin (fun r f' orc' evs => ∃ b', r = .ok (.yield b') ∧
        I (k + 1) b' f' orc' (ans.drop (nreads evs)) (evs0 ++ evs)) orc ans f (B () b).run)
    (hdone : ∀ b f orc ans evs0, I N b f orc ans evs0 →
      TFin (fun r f' orc' evs => ∃ b', r = .ok (.done b') ∧ Q (.ok b') f' orc' (evs0 ++ evs))
        orc ans f (B () b).run) :
    ∀ n k b f orc ans evs0, k ≤ N → N - k < n → I k b f orc ans evs0 →
      TFin (fun r f' orc' evs => Q r f' orc' (evs0 ++ evs)) orc ans f
        (Loop.fuelLoop E B n b).run := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro k b f orc ans evs0 hk hn hI
    show TFin _ orc ans f (FreeM.bind (B () b).run (ExceptT.bindCont (TWalk.fuelStep E B n)))
    refine tfin_ctx (fun p => FreeM.bind p (ExceptT.bindCont (TWalk.fuelStep E B n)))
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
theorem tfin_fuelLoop0 {ε β : Type} (E : ExceptT ε SailM β)
    (B : Unit → β → ExceptT ε SailM (ForInStep β)) (N : Nat)
    (I : Nat → β → Regs → Orc → List Ans → List MemEv → Prop)
    (Q : Except ε β → Regs → Orc → List MemEv → Prop)
    (hstep : ∀ k b f orc ans evs0, k < N → I k b f orc ans evs0 →
      TFin (fun r f' orc' evs => ∃ b', r = .ok (.yield b') ∧
        I (k + 1) b' f' orc' (ans.drop (nreads evs)) (evs0 ++ evs)) orc ans f (B () b).run)
    (hdone : ∀ b f orc ans evs0, I N b f orc ans evs0 →
      TFin (fun r f' orc' evs => ∃ b', r = .ok (.done b') ∧ Q (.ok b') f' orc' (evs0 ++ evs))
        orc ans f (B () b).run)
    (n : Nat) (b : β) (f : Regs) (orc : Orc) (ans : List Ans) (hn : N < n)
    (hI : I 0 b f orc ans []) :
    TFin Q orc ans f (Loop.fuelLoop E B n b).run :=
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

end JuicySteak.X86
