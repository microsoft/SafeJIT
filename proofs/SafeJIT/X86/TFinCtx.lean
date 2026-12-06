/-
Walking a subprogram on its own.

A *context* `C` (a nest of `bind`s and `sailTryCatch`es around a hole) passes every
event of the program in the hole through unchanged:
`C (impure o k) = impure o (fun r => C (k r))` for an ISA event or a choice `o`.  So if `p` runs to `x`,
`C p` runs as `p` followed by `C (pure x)` (`texec_ctx`), and a walk of `C p` can be
split into a walk of `p` and a walk of `C (pure x)` (`tfin_ctx`).  This lets a lemma
proved once for a subprogram (e.g. a `rep` string loop, by induction) be used in
the middle of a `cycle` walk.
-/
import SafeJIT.X86.TWalkTac

namespace SafeJIT.X86

open Sail Sail.ArchSem
open LeanX86

/-- The number of reads in a trace: the memory answers it consumed. -/
def nreads : List MemEv → Nat
  | [] => 0
  | .read .. :: evs => nreads evs + 1
  | .write .. :: evs => nreads evs

@[simp] theorem nreads_nil : nreads [] = 0 := rfl
@[simp] theorem nreads_read (ak pa n w evs) : nreads (.read ak pa n w :: evs) = nreads evs + 1 := rfl
@[simp] theorem nreads_write (pa n w evs) : nreads (.write pa n w :: evs) = nreads evs := rfl

theorem nreads_append (a b : List MemEv) : nreads (a ++ b) = nreads a + nreads b := by
  induction a with
  | nil => simp
  | cons e a ih => cases e <;> simp [ih] <;> omega

/-- `C` is a context: it passes the events of its argument through. -/
def IsCtx {X Y : Type} (C : SailM X → SailM Y) : Prop :=
  (∀ (o : InstructionEffect) (k : Effect.ret (.inl (.ok o) : Eff) → SailM X),
    C (FreeM.impure (.inl (.ok o)) k) = FreeM.impure (.inl (.ok o)) (fun r => C (k r))) ∧
  ∀ (n : FinChoice) (k : Effect.ret (.inr n : Eff) → SailM X),
    C (FreeM.impure (.inr n) k) = FreeM.impure (.inr n) (fun r => C (k r))

theorem IsCtx.bind {X Y : Type} (g : X → SailM Y) : IsCtx (fun p : SailM X => FreeM.bind p g) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsCtx.tryCatch {X : Type} (h : exception → SailM X) :
    IsCtx (fun p : SailM X => PreSail.sailTryCatch p h) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem map_pre {X : Type} (evs : List MemEv) (r : Option (X × Regs × Orc × List MemEv))
    (ev : MemEv) :
    (r.map fun r => (r.1, r.2.1, r.2.2.1, evs ++ r.2.2.2)).map
        (fun r => (r.1, r.2.1, r.2.2.1, ev :: r.2.2.2)) =
      r.map fun r => (r.1, r.2.1, r.2.2.1, (ev :: evs) ++ r.2.2.2) := by
  cases r <;> rfl

theorem texec_ctx {X Y : Type} (C : SailM X → SailM Y) (hC : IsCtx C) (p : SailM X) :
    ∀ (orc : Orc) (ans : List Ans) (f : Regs) x f' orc' evs,
      texec orc ans f p = some (x, f', orc', evs) →
      texec orc ans f (C p) =
        (texec orc' (ans.drop (nreads evs)) f' (C (FreeM.pure x))).map
          fun r => (r.1, r.2.1, r.2.2.1, evs ++ r.2.2.2) := by
  induction p with
  | pure x =>
    intro orc ans f x' f' orc' evs h
    simp only [texec, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    show _ = Option.map _ (texec orc ans f (C (FreeM.pure x)))
    cases texec orc ans f (C (FreeM.pure x)) <;> rfl
  | impure call k ih =>
    intro orc ans f x' f' orc' evs h
    rcases call with (e | o) | n
    · simp [texec] at h
    · rw [hC.1]
      cases o
      case regRead r a => exact ih _ _ _ _ _ _ _ _ h
      case regWrite r a v =>
        simp only [texec] at h ⊢
        split at h
        · rename_i hr
          simp only [hr, if_true]
          exact ih _ _ _ _ _ _ _ _ h
        · simp at h
      case memRead req =>
        rw [texec_memRead] at h
        rw [texec_memRead]
        split at h
        · rename_i m' w ans'
          split at h
          · rename_i hm
            subst hm
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨x₁, f₁, orc₁, evs₁⟩, h1, he⟩ := h
            simp only [Prod.mk.injEq] at he
            obtain ⟨rfl, rfl, rfl, rfl⟩ := he
            simp only [dite_true]
            rw [ih _ _ _ _ _ _ _ _ h1, map_pre]
            rfl
          · simp at h
        · simp at h
      case memWrite req w t =>
        rw [texec_memWrite] at h
        rw [texec_memWrite]
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨x₁, f₁, orc₁, evs₁⟩, h1, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        rw [ih _ _ _ _ _ _ _ _ h1, map_pre]
        rfl
      all_goals exact ih _ _ _ _ _ _ _ _ h
    · rw [hC.2]
      rcases (show ∃ m : Nat, (show Nat from n) = m from ⟨_, rfl⟩) with ⟨m, hm⟩
      cases m with
      | zero => simp [texec, hm] at h
      | succ m =>
        change Nat at n; subst hm
        rw [texec_choose] at h
        rw [texec_choose]
        exact ih _ _ _ _ _ _ _ _ h

/-- Walk the subprogram `p` of `C p` on its own: every outcome of `p` must let
`C (pure x)` finish into `Q`, after `p`'s trace and with `p`'s answers used up. -/
theorem tfin_ctx {X Y : Type} {Q : Y → Regs → Orc → List MemEv → Prop} {orc : Orc}
    {ans : List Ans} {f : Regs} (C : SailM X → SailM Y) (hC : IsCtx C) (p : SailM X)
    (h : TFin (fun x f' orc' evs =>
        TFin (fun y f'' orc'' evs' => Q y f'' orc'' (evs ++ evs')) orc'
          (ans.drop (nreads evs)) f' (C (FreeM.pure x))) orc ans f p) :
    TFin Q orc ans f (C p) := by
  obtain ⟨x, f', orc', evs, h1, ⟨y, f'', orc'', evs', h2, hq⟩⟩ := h
  exact ⟨y, f'', orc'', evs ++ evs', by rw [texec_ctx C hC p _ _ _ _ _ _ _ h1, h2]; rfl, hq⟩

open Lean Meta Elab Tactic in
/-- On a goal `TFin Q orc ans f (C[p])` whose program contains a call `p` to a
`twalk.stop` constant: apply `tfin_ctx` with the context `C` abstracted from it. -/
elab "tfin_ctx_stop" : tactic => withMainContext do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let stops ← TWalk.stopConsts
  let prog := tgt.appArg!
  let some p := prog.find? fun e => match e.getAppFn with
      | .const n _ => stops.contains n && !e.hasLooseBVars
      | _ => false
    | throwError "tfin_ctx_stop: no `twalk.stop` call in the program"
  let body ← kabstract prog p
  let pty ← inferType p
  let X ← mkFreshExprMVar (mkSort (mkLevelSucc levelZero))
  unless ← isDefEq (← mkAppM ``SailM #[X]) pty do
    throwError "tfin_ctx_stop: not a `SailM` program{indentExpr p}"
  let X ← instantiateMVars X
  let C := Lean.mkLambda `p .default (← mkAppM ``SailM #[X]) body
  let hC ← mkFreshExprMVar (← mkAppM ``IsCtx #[C])
  let hCg := hC.mvarId!
  let g1 ← hCg.replaceTargetDefEq (← whnfD (← hCg.getType))
  for g2 in ← g1.constructor do
    let (_, g3) ← g2.intros
    try g3.refl catch ex =>
      throwError "tfin_ctx_stop: the context is not an `IsCtx` by `rfl`: {ex.toMessageData}"
  let a := tgt.getAppArgs
  let pf ← mkAppOptM ``tfin_ctx #[X, a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, C, hC, p]
  let gs ← g.apply pf
  replaceMainGoal gs

end SafeJIT.X86
