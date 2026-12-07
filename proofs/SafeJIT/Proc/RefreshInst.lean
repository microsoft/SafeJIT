import Lean

/-! # `refresh_inst`

Since Lean 4.36, `simp`/`dsimp` no longer rewrite instance arguments: after
unfolding a constant in an `if` condition, the `Decidable` instance still
mentions the constant, and `rw [if_pos h]` fails.  `refresh_inst` replaces
the `Decidable` instances of `ite`/`dite`/`decide` by freshly synthesized
ones (a definitional change). -/

namespace SafeJIT.Proc
open Lean Meta Elab Tactic

def refreshInsts (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let (ci, ii) ←
      if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then pure (1, 2)
      else if e.isAppOfArity ``Decidable.decide 2 then pure (0, 1)
      else return .continue
    let c := e.getArg! ci
    if c.hasLooseBVars then return .continue
    let some inst ← (synthInstance? (mkApp (mkConst ``Decidable) c) : MetaM _) | return .continue
    if inst == e.getArg! ii then return .continue
    unless ← withDefault (isDefEq inst (e.getArg! ii)) do return .continue
    return .done (mkAppN e.getAppFn (e.getAppArgs.set! ii inst)))

elab "refresh_inst" loc:(Parser.Tactic.location)? : tactic => do
  let go (g : MVarId) (fv? : Option FVarId) : MetaM MVarId := g.withContext do
    match fv? with
    | none =>
      let t ← instantiateMVars (← g.getType)
      let t' ← refreshInsts t
      if t' == t then return g
      g.replaceTargetDefEq t'
    | some fv =>
      let t ← instantiateMVars (← fv.getType)
      let t' ← refreshInsts t
      if t' == t then return g
      g.replaceLocalDeclDefEq fv t'
  match loc with
  | none => liftMetaTactic1 fun g => go g none
  | some loc =>
    withLocation (expandLocation loc)
      (fun fv => liftMetaTactic1 fun g => go g (some fv))
      (liftMetaTactic1 fun g => go g none)
      (fun _ => pure ())

end SafeJIT.Proc
