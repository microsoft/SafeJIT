/-
`twalk`: a proof-producing symbolic walker for `TFin` goals.

It steps through the Sail program one event at a time, applying the `TFin`
lemmas:

* the program's head is put in head normal form by definitional unfolding
  (functions, instances, matchers on constructors, `if` on a closed
  condition decided by evaluation);
* a register read is resolved through the write tower `f.set r v …` and, at
  the base file, through a hypothesis `f r = v` from the context;
* a memory read takes the next supplied answer;
* an `if`/`dite` whose condition is not closed, or a matcher stuck on a
  `Bool` discriminant, is decided by the DISCHARGER (a tactic, default
  `twalk_disch`) and rewritten;
* it stops at `pure`, leaving `Q x f orc []` (with `Q` accumulated from the
  memory events).
-/
import SafeJIT.RV.Proc.Fpr
import SafeJIT.RV.Proc.WalkSimp
import SafeJIT.RV.Proc.Push

/-- Evaluate closed `Bool`/`Nat`/`Int`/`BitVec` subterms of the goal and hypotheses. -/
syntax "twalk_fold" : tactic
/-- Normalise Sail idioms (the `twalk_simp` set plus Boolean logic). -/
syntax "twalk_norm" : tactic

register_option twalk.split : Bool := {
  defValue := true
  descr := "case split on conditions the discharger cannot decide" }

register_option twalk.kcheck : Bool := {
  defValue := false
  descr := "debugging: kernel-check each twalk step and log slow ones to the twalk log" }

register_option twalk.trace : Bool := {
  defValue := false
  descr := "print each twalk step (and decided condition) to stderr while walking" }

namespace SafeJIT.Proc.TWalk

/-- Append a line to `$TWALK_LOG` (default `/tmp/twalk.log`); stderr is
captured during elaboration, so live progress goes to a file. -/
def traceLine (s : String) : IO Unit := do
  let p := (← IO.getEnv "TWALK_LOG").getD "/tmp/twalk.log"
  let h ← IO.FS.Handle.mk p .append
  h.putStrLn s; h.flush

open Lean Meta Elab Tactic
open Sail Sail.ArchSem
open LeanRV64D

def isApp (e : Lean.Expr) (n : Name) : Bool := e.getAppFn.isConstOf n

/-- Decide a closed proposition by kernel evaluation. -/
def decideClosed (c inst : Lean.Expr) : MetaM (Option Bool) := do
  if c.hasFVar || c.hasMVar then return none
  let d := mkApp2 (mkConst ``Decidable.decide) c inst
  match Lean.Kernel.whnf (← getEnv) (← getLCtx) d with
  | .ok r =>
    if r.isConstOf ``Bool.true then return some true
    if r.isConstOf ``Bool.false then return some false
    return none
  | .error _ => return none

/-- What stopped head normalisation. -/
inductive Stop where
  /-- an `ite`/`dite` on an undecided condition (the whole `ite` term) -/
  | cond (ite : Lean.Expr)
  /-- a matcher or recursor stuck on an undecided discriminant -/
  | disc (d : Lean.Expr)
  /-- a register access at a symbolic index under an exception-monad fold -/
  | prim (e : Lean.Expr)

/-- A register access at a symbolic index, which `twalk` steps over in one go
(at the head of the program) instead of unfolding it. -/
def isPrim (e : Lean.Expr) : Bool :=
  (e.isAppOfArity ``LeanRV64D.Functions.rX_bits 1 && e.appArg!.hasFVar) ||
  (e.isAppOfArity ``LeanRV64D.Functions.wX_bits 2 && e.appFn!.appArg!.hasFVar) ||
  (e.isAppOfArity ``LeanRV64D.Functions.rF_bits 1 && e.appArg!.hasFVar) ||
  (e.isAppOfArity ``LeanRV64D.Functions.wF_bits 2 && e.appFn!.appArg!.hasFVar)

/-- Defined by structural recursion (`PreSailME.run`, the `MonadLift` and
`tryCatch` instances, …), other than `FreeM.bind`. -/
def isStructRec (env : Environment) (n : Name) : Bool :=
  n != ``FreeM.bind && (Elab.Structural.eqnInfoExt.find? env n).isSome

/-- `p : e = e'` and `q : e' = e''` (`none`: definitional) give `e = e''`. -/
def ptrans (e e'' : Lean.Expr) (p q : Option Lean.Expr) : MetaM (Option Lean.Expr) := do
  match p, q with
  | none, none => return none
  | some p, some q => return some (← mkExpectedTypeHint (← mkEqTrans p q) (← mkEq e e''))
  | some h, none | none, some h => return some (← mkExpectedTypeHint h (← mkEq e e''))

/-- From `p : x = x'`, a proof of `f x = f x'` (`none` if `p` is). -/
def pcongr (f : Lean.Expr → Lean.Expr) (x : Lean.Expr) (p : Option Lean.Expr) :
    MetaM (Option Lean.Expr) := do
  let some p := p | return none
  let lam ← withLocalDeclD `z (← inferType x) fun z => mkLambdaFVars #[z] (f z)
  return some (← mkCongrArg lam p)

/-- Prove a side condition of a match equation (`d = pat → False`, …). -/
def proveMatchHyp (ty : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let ctx ← Simp.mkContext (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp ty ctx
  unless r.expr.isConstOf ``True do return none
  return some (← mkOfEqTrue (← r.getProof))

/-- Reduce a matcher application on constructors by its equation theorem:
`(rhs, proof of e = rhs)`.  (Reducing it definitionally can make the kernel
evaluate unrelated undecided conditions: the result's head comes from an
alternative, not from the matcher.) -/
def matchEqProof? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let .const n _ := e.getAppFn | return none
  let some info ← getMatcherInfo? n | return none
  let args := e.getAppArgs
  if args.size < info.arity then return none
  let lhs0 := mkAppN e.getAppFn args[:info.arity]
  let eqns ← Match.getEquationsFor n
  for eqn in eqns.eqnNames do
    let s ← saveState
    let c ← mkConstWithFreshMVarLevels eqn
    let (ms, _, ty) ← forallMetaTelescopeReducing (← inferType c)
    let some (_, l, r) := ty.eq? | s.restore; continue
    if ← withReducible (isDefEq l lhs0) then
      let mut ok := true
      for m in ms do
        if ← m.mvarId!.isAssigned then continue
        let ty ← instantiateMVars (← inferType m)
        if ty.hasExprMVar || !(← isProp ty) then ok := false; break
        match ← proveMatchHyp ty with
        | some h => m.mvarId!.assign h
        | none => ok := false; break
      if ok then
        let mut pf ← instantiateMVars (mkAppN c ms)
        let mut rhs ← instantiateMVars r
        for x in args[info.arity:] do
          pf ← mkCongrFun pf x; rhs := mkApp rhs x
        return some (rhs, pf)
    s.restore
  return none

/-- Unfold an application of a structurally recursive `n` (on a constructor)
by one of its equation theorems: `(rhs, proof of e = rhs)`. -/
def structEqProof? (n : Name) (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let some eqns ← getEqnsFor? n | return none
  let args := e.getAppArgs
  for eqn in eqns do
    let s ← saveState
    let c ← mkConstWithFreshMVarLevels eqn
    let (ms, _, ty) ← forallMetaTelescopeReducing (← inferType c)
    let some (_, l, r) := ty.eq? | s.restore; continue
    let k := l.getAppNumArgs
    if k > args.size then s.restore; continue
    if ← withReducible (isDefEq l (mkAppN e.getAppFn args[:k])) then
      if ← ms.allM (fun m => m.mvarId!.isAssigned) then
        let mut pf ← instantiateMVars (mkAppN c ms)
        let mut rhs ← instantiateMVars r
        for x in args[k:] do
          pf ← mkCongrFun pf x; rhs := mkApp rhs x
        return some (rhs, pf)
    s.restore
  return none

mutual
/-- Normalise a program to a constructor (`pure`/`impure`), pushing `bind`s
of a constructor; the point where it got stuck otherwise.  Also returns a
proof that `e` equals the result (`none`: definitionally). -/
partial def hnfCtor (e : Lean.Expr) (fuel : Nat) :
    MetaM (Lean.Expr × Option Stop × Option Lean.Expr) := do
  if fuel = 0 then throwError "twalk: hnfCtor out of fuel{indentExpr e}"
  let e0 := (← instantiateMVars e).headBeta
  if isPrim e0 then return (e0, some (.prim e0), none)
  let (e1, stop, p1) ← hnfHead e fuel
  if stop.isSome || !e1.getAppFn.isConstOf ``FreeM.bind then return (e1, stop, p1)
  let a := e1.getAppArgs
  let x := a[a.size - 2]!; let k := a[a.size - 1]!
  let mkB (z : Lean.Expr) := mkAppN e1.getAppFn (a.set! (a.size - 2) z)
  let (x', stop, px) ← hnfCtor x (fuel - 1)
  let e2 := mkB x'
  let p2 ← ptrans e e2 p1 (← pcongr mkB x px)
  if stop.isSome then return (e2, stop, p2)
  if x'.getAppFn.isConstOf ``FreeM.pure then
    let v := x'.appArg!
    let e3 := k.beta #[v]
    let q ← mkExpectedTypeHint (← mkAppOptM ``freeM_bind_pure_left #[none, none, none, none, some v, some k])
      (← mkEq e2 e3)
    let p3 ← ptrans e e3 p2 (some q)
    let (e4, stop, p4) ← hnfCtor e3 (fuel - 1)
    return (e4, stop, ← ptrans e e4 p3 p4)
  unless x'.getAppFn.isConstOf ``FreeM.impure do throwError "twalk: hnfCtor{indentExpr x'}"
  let xa := x'.getAppArgs
  let op := xa[xa.size - 2]!; let k1 := xa[xa.size - 1]!
  let m' ← withLocalDeclD `r (← inferType k1).bindingDomain! fun rv => do
    mkLambdaFVars #[rv] (← mkAppM ``FreeM.bind #[k1.beta #[rv], k])
  let e3 ← mkAppOptM ``FreeM.impure #[none, none, none, some op, some m']
  let q ← mkExpectedTypeHint (← mkAppOptM ``freeM_bind_impure #[none, none, none, none, some op, some k1, some k])
    (← mkEq e2 e3)
  return (e3, none, ← ptrans e e3 p2 (some q))

/-- Head-normalise a program to `pure`/`impure`/`bind`.  Returns the
normalised program, or the point where it got stuck, and a proof that `e`
equals it (`none`: definitionally). -/
partial def hnfHead (e : Lean.Expr) (fuel : Nat := 100000) :
    MetaM (Lean.Expr × Option Stop × Option Lean.Expr) := do
  if fuel = 0 then throwError "twalk: hnfHead out of fuel{indentExpr e}"
  -- `e ⟶ e'` by `q` (`none`: definitionally), then continue from `e'`
  let next (e' : Lean.Expr) (q : Option Lean.Expr) := do
    let (e'', s, p) ← hnfHead e' (fuel - 1)
    return (e'', s, ← ptrans e e'' q p)
  let e ← withConfig (fun c => { c with iota := false }) <| whnfCore e.headBeta
  let fn := e.getAppFn
  if fn.isConstOf ``FreeM.pure || fn.isConstOf ``FreeM.impure || fn.isConstOf ``FreeM.bind then
    return (e, none, none)
  if let .const n _ := fn then
    if n == ``ite && e.getAppNumArgs == 5 then
      let a := e.getAppArgs
      match ← decideClosed a[1]! a[2]! with
      | some true =>
        let h ← mkDecideProof a[1]!
        return ← next a[3]! (some (← mkAppOptM ``if_pos #[a[1]!, a[2]!, h, a[0]!, a[3]!, a[4]!]))
      | some false =>
        let h ← mkDecideProof (mkNot a[1]!)
        return ← next a[4]! (some (← mkAppOptM ``if_neg #[a[1]!, a[2]!, h, a[0]!, a[3]!, a[4]!]))
      | none => return (e, some (.cond e), none)
    if n == ``dite && e.getAppNumArgs == 5 then
      let a := e.getAppArgs
      match ← decideClosed a[1]! a[2]! with
      | some true =>
        let h ← mkDecideProof a[1]!
        return ← next (mkApp a[3]! h) (some (← mkAppOptM ``dif_pos #[a[1]!, a[2]!, h, a[0]!, a[3]!, a[4]!]))
      | some false =>
        let h ← mkDecideProof (mkNot a[1]!)
        return ← next (mkApp a[4]! h) (some (← mkAppOptM ``dif_neg #[a[1]!, a[2]!, h, a[0]!, a[3]!, a[4]!]))
      | none => return (e, some (.cond e), none)
    if let some mi ← Meta.getMatcherInfo? n then
      -- reduce the discriminants; a stuck Bool one is reported
      let args := e.getAppArgs
      let mut changed := false
      let mut args' := args
      for i in [0:mi.numDiscrs] do
        let j := mi.getFirstDiscrPos + i
        let d := args[j]!
        let isBool := (← whnfR (← inferType d)).isConstOf ``Bool
        -- full evaluation of a symbolic bit-vector term can diverge (`2^w`, …)
        let d' ← if d.hasFVar && !isBool then whnfR d else
          match Lean.Kernel.whnf (← getEnv) (← getLCtx) d with
          | .ok r => pure r | .error _ => whnf d
        if d'.isConstOf ``Bool.true || d'.isConstOf ``Bool.false then
          if d' != d then changed := true; args' := args'.set! j d'
        else if isBool then
          return (e, some (.disc d), none)
        else if d' != d && (d'.getAppFn.isConst &&
            ((← getEnv).find? d'.getAppFn.constName!).any (·.isCtor)) then
          changed := true; args' := args'.set! j d'
      let e2 := mkAppN fn args'
      -- a symbolic bit-vector discriminant against literal patterns: deciding
      -- `x = lit` by evaluation diverges, so it is normalised instead
      for i in [0:mi.numDiscrs] do
        let d := args'[mi.getFirstDiscrPos + i]!
        if d.hasFVar && (← whnfR (← inferType d)).isAppOfArity ``BitVec 1 then
          -- an atom: expose the matcher's `x = lit` chain, which is then split
          if d.isFVar then
            let some ci := (← getEnv).find? n | return (e2, some (.disc d), none)
            let body := (← instantiateValueLevelParams ci fn.constLevels!).beta args'
            return ← next body none
          return (e2, some (.disc d), none)
      match ← withTransparency .all <| Meta.reduceMatcher? e2 with
      | ReduceMatcherResult.reduced e' =>
        -- closed discriminants (e.g. the string-literal CSR name maps, whose
        -- equation theorems are huge): definitional reduction is safe
        if (args'[mi.getFirstDiscrPos:mi.getFirstDiscrPos + mi.numDiscrs]).all
            (fun d => !d.hasFVar && !d.hasMVar) then
          return ← next e' none
        if let some (rhs, pf) ← matchEqProof? e2 then
          return ← next rhs (some (← mkExpectedTypeHint pf (← mkEq e rhs)))
        if twalk.trace.get (← getOptions) then
          traceLine s!"[twalk match] no equation for {n}"
        return ← next e' none
      | _ =>
        if changed then return ← next e2 none
    if isStructRec (← getEnv) n then
      -- bring the program arguments to a constructor, so that the
      -- recursor in the unfolding reduces
      let mut args := e.getAppArgs
      let mut p : Option Lean.Expr := none
      for i in [0:args.size] do
        let ty ← whnfR (← inferType args[i]!)
        unless ty.isAppOf ``FreeM do continue
        let old := args[i]!
        let (x, stop, px) ← hnfCtor old (fuel - 1)
        let args0 := args
        let mk (z : Lean.Expr) := mkAppN fn (args0.set! i z)
        args := args.set! i x
        p ← ptrans e (mkAppN fn args) p (← pcongr mk old px)
        if stop.isSome then return (mkAppN fn args, stop, p)
      let e2 := mkAppN fn args
      -- unfold by an equation theorem: checking the definitional unfolding can
      -- make the kernel evaluate the continuation (very slow since Lean 4.36)
      if let some (rhs, pf) ← structEqProof? n e2 then
        let (e'', s, p') ← hnfHead rhs (fuel - 1)
        let pf ← mkExpectedTypeHint pf (← mkEq e2 rhs)
        return (e'', s, ← ptrans e e'' (← ptrans e rhs p (some pf)) p')
      let e' ← withTransparency .all <| whnf e2
      if e' != e2 then
        let (e'', s, p') ← hnfHead e' (fuel - 1)
        return (e'', s, ← ptrans e e'' p p')
      throwError "twalk: stuck at recursive{indentExpr e2}"
    if let some e' ← withTransparency .all <| unfoldDefinition? e then
      return ← next e' none
    if let some e' ← withTransparency .all <| delta? e then
      return ← next e' none
  if fn.isProj || fn.isConstOf ``Bind.bind || fn.isConstOf ``Pure.pure then
    let e' ← withTransparency .instances <| whnf e
    if e' != e then return ← next e' none
  let e' ← withTransparency .all <| whnf e
  if e' != e then return ← next e' none
  -- a recursor stuck on its major premise
  if let .const n _ := fn then
    if let some (.recInfo rv) := (← getEnv).find? n then
      if let some d := e.getAppArgs[rv.getMajorIdx]? then
        return (e, some (.disc d), none)
  throwError "twalk: stuck at{indentExpr e}"
end

/-! ## Register reads -/

/-- A proof of `NotGpr r` for a closed register `r`, if it holds. -/
def notGprProof (r : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if r.hasFVar || r.hasMVar then return none
  let p := mkApp (mkConst ``NotGpr) r
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  match ← decideClosed p inst with
  | some true => return some (← mkDecideProof p)
  | _ => return none

/-- A proof of `NotFpr r` for a closed register `r`, if it holds. -/
def notFprProof (r : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if r.hasFVar || r.hasMVar then return none
  let p := mkApp (mkConst ``NotFpr) r
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  match ← decideClosed p inst with
  | some true => return some (← mkDecideProof p)
  | _ => return none

/-- Resolve `f r` through the write tower (`BootRegs.set`, and `setGpr` for a
register other than `x1`…`x31`) and, at the base file, through a hypothesis
`f r = v`.  Returns the value and a proof of `f r = v`. -/
partial def resolve (f r : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let r ← whnfR r
  let rec go (cur : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    let cur := cur.headBeta
    if isApp cur ``MachCSL.BootRegs.set && cur.getAppNumArgs == 3 then
      let a := cur.getAppArgs
      let r1 ← whnfR a[1]!
      if r1 == r then
        return (a[2]!, ← mkExpectedTypeHint (← mkEqRefl a[2]!) (← mkEq (mkApp cur r) a[2]!))
      if r1.isConst && r.isConst then
        let (v, p) ← go a[0]!
        let hne ← mkDecideProof (mkNot (← mkEq r r1))
        let h1 ← mkAppM ``MachCSL.BootRegs.set_other #[a[0]!, a[1]!, r, a[2]!, hne]
        return (v, ← mkExpectedTypeHint (← mkEqTrans h1 p) (← mkEq (mkApp cur r) v))
      throwError "twalk: register not a constant{indentExpr r1}"
    if isApp cur ``setGpr && cur.getAppNumArgs == 3 then
      if let some h ← notGprProof r then
        let a := cur.getAppArgs
        let h1 ← mkAppM ``setGpr_apply_notGpr #[a[0]!, a[1]!, a[2]!, r, h]
        let (v, p) ← go a[0]!
        return (v, ← mkEqTrans h1 p)
    if isApp cur ``setFpr && cur.getAppNumArgs == 3 then
      if let some h ← notFprProof r then
        let a := cur.getAppArgs
        let h1 ← mkAppM ``setFpr_apply_notFpr #[a[0]!, a[1]!, a[2]!, r, h]
        let (v, p) ← go a[0]!
        return (v, ← mkEqTrans h1 p)
    -- the base file: a hypothesis `cur r = v`
    let v := mkApp cur r
    for ld in (← getLCtx) do
      if ld.isImplementationDetail then continue
      let t ← instantiateMVars ld.type
      if let some (_, l, rhs) := t.eq? then
        if l == v then return (rhs, ld.toExpr)
    return (v, ← mkEqRefl v)
  go f

/-- Resolve `gpr f i` past writes to other registers and, at the base file,
through a hypothesis `gpr f i = v`.  Returns the value and a proof. -/
partial def resolveGpr (f i : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let cur := f.headBeta
  if isApp cur ``MachCSL.BootRegs.set && cur.getAppNumArgs == 3 then
    let a := cur.getAppArgs
    if let some h ← notGprProof (← whnfR a[1]!) then
      let h1 ← mkAppM ``gpr_set_notGpr #[a[0]!, a[1]!, a[2]!, h, i]
      let (v, p) ← resolveGpr a[0]! i
      return (v, ← mkEqTrans h1 p)
  if isApp cur ``setFpr && cur.getAppNumArgs == 3 then
    let a := cur.getAppArgs
    let h1 ← mkAppM ``gpr_setFpr #[a[0]!, a[1]!, a[2]!, i]
    let (v, p) ← resolveGpr a[0]! i
    return (v, ← mkEqTrans h1 p)
  let v ← mkAppM ``gpr #[cur, i]
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let t ← instantiateMVars ld.type
    if let some (_, l, rhs) := t.eq? then
      if l == v then return (rhs, ld.toExpr)
  return (v, ← mkEqRefl v)

/-- Resolve `fpr f i` past writes to other registers (including `setGpr`) and, at
the base file, through a hypothesis `fpr f i = v`.  Returns the value and a proof. -/
partial def resolveFpr (f i : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let cur := f.headBeta
  if isApp cur ``MachCSL.BootRegs.set && cur.getAppNumArgs == 3 then
    let a := cur.getAppArgs
    if let some h ← notFprProof (← whnfR a[1]!) then
      let h1 ← mkAppM ``fpr_set_notFpr #[a[0]!, a[1]!, a[2]!, h, i]
      let (v, p) ← resolveFpr a[0]! i
      return (v, ← mkEqTrans h1 p)
  if isApp cur ``setGpr && cur.getAppNumArgs == 3 then
    let a := cur.getAppArgs
    let h1 ← mkAppM ``fpr_setGpr #[a[0]!, a[1]!, a[2]!, i]
    let (v, p) ← resolveFpr a[0]! i
    return (v, ← mkEqTrans h1 p)
  let v ← mkAppM ``fpr #[cur, i]
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let t ← instantiateMVars ld.type
    if let some (_, l, rhs) := t.eq? then
      if l == v then return (rhs, ld.toExpr)
  return (v, ← mkEqRefl v)

/-! ## The discharger -/

/-- Clear the propositional hypotheses irrelevant to `p`.  The discharger's
tactics (`simp … at *`, `bv_decide`, `simp_all`) work on every hypothesis, and
most of the context (the `Cfg` facts) is irrelevant to a given condition.
A hypothesis is relevant if it shares a free variable with `p`, except that a
register fact `f r = v` (`f` a variable, `r` closed) is relevant only if `f r`
itself occurs in `p`: otherwise every `Cfg` fact would be kept as soon as `p`
mentions the register file. -/
def focusOn (g : MVarId) (p : Lean.Expr) : MetaM MVarId := g.withContext do
  let p ← instantiateMVars p
  let vs := (collectFVars {} p).fvarSet
  let mut drop := #[]
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    unless ← isProp ld.type do continue
    let t ← instantiateMVars ld.type
    let keep := match t.eq? with
      | some (_, l, _) =>
        if l.getAppFn.isFVar && l.getAppNumArgs > 0 && l.getAppArgs.all (!·.hasFVar) then
          (p.find? (· == l)).isSome
        else t.hasAnyFVar (vs.contains ·)
      | none => t.hasAnyFVar (vs.contains ·)
    unless keep do drop := drop.push ld.fvarId
  g.tryClearMany drop

/-- A simp discharger running `disch`; unlike `tacticToDischarge` it fails (rather
than admitting the goal) when `disch` does not close it, and drops any messages. -/
def strictDischarge (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (focus : Bool) :
    TacticM Simp.Discharge := do
  let ctx ← readThe Term.Context
  let st ← getThe Term.State
  return fun e => do
    let mvar ← mkFreshExprSyntheticOpaqueMVar e `simp.discharger
    let msgs ← Core.getMessageLog
    let t0 ← IO.monoMsNow
    let runTac? : TermElabM (Option Lean.Expr) :=
      try
        Term.withoutModifyingElabMetaStateWithInfo <| Term.withoutErrToSorry do
          let g ← if focus then focusOn mvar.mvarId! e else pure mvar.mvarId!
          let gs ← Tactic.run g (Tactic.withoutRecover (evalTactic disch))
          let pf ← instantiateMVars mvar
          if gs.isEmpty && !pf.hasSorry && !pf.hasExprMVar then return some pf
          return none
      catch _ => return none
    let (r, _) ← liftM (m := MetaM) <| Term.TermElabM.run runTac? ctx st
    Core.setMessageLog msgs
    if twalk.trace.get (← getOptions) then
      traceLine s!"[twalk side] {r.isSome} {(← IO.monoMsNow) - t0}ms: {← ppExpr e}"
    return r

/-- Rewrite `e` with the conditional `twalk_rw` lemmas, side conditions by the
discharger: first with the relevant hypotheses only (`focusOn`), then, if no
lemma applied, with all of them. -/
def simpRw (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (g : MVarId) (e : Lean.Expr) :
    TacticM Simp.Result := do
  let saved ← getGoals
  setGoals [g]
  try
    let stx ← `(tactic| simp only [twalk_rw])
    let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
    let r := (← simp e ctx simprocs (some (← strictDischarge disch true))).1
    if r.expr != e then return r
    return (← simp e ctx simprocs (some (← strictDischarge disch false))).1
  finally
    setGoals saved

/-- Prove `p` with the discharger, or fail.  With `focus`, only the hypotheses
that share a variable with `p` are visible. -/
def discharge (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (p : Lean.Expr) (focus := false) :
    TacticM (Option Lean.Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let s ← saveState
  try
    let g ← if focus then focusOn m.mvarId! p else pure m.mvarId!
    let gs ← Tactic.run g (Tactic.withoutRecover (evalTactic disch))
    let pf ← instantiateMVars m
    -- `done`-like tactics admit goals and abort; never accept such a proof
    if gs.isEmpty && !pf.hasSorry && !pf.hasMVar then return some pf
    s.restore; return none
  catch _ => s.restore; return none

/-- Replace closed `Bool`, `Nat`, `Int` and `BitVec` subterms by their values,
computed by the kernel. The result is definitionally equal to the input. -/
def foldClosed (e : Lean.Expr) : MetaM Lean.Expr := do
  let env ← getEnv
  let lctx ← getLCtx
  let kwhnf (t : Lean.Expr) : Option Lean.Expr :=
    match Lean.Kernel.whnf env lctx t with | .ok r => some r | .error _ => none
  let natVal (t : Lean.Expr) : Option Nat := match kwhnf t with
    | some (.lit (.natVal n)) => some n
    | some r => if r.isConstOf ``Nat.zero then some 0 else none
    | none => none
  Meta.transform e (pre := fun t => do
    if t.isAppOfArity ``Sail.BitVec.length 2 then return .visit t.appFn!.appArg!
    -- a model predicate may decide without looking at its symbolic arguments
    if t.hasFVar && !t.hasMVar && !t.hasLooseBVars && t.isApp then
      if let .const n _ := t.getAppFn then
        if (`LeanRV64D).isPrefixOf n then
          if (← try whnfR (← inferType t) catch _ => pure t).isConstOf ``Bool then
            if let some r := kwhnf t then
              if r.isConstOf ``Bool.true || r.isConstOf ``Bool.false then return .done r
      return .continue
    if t.hasFVar || t.hasMVar || t.hasLooseBVars || !t.isApp then return .continue
    if t.isAppOf ``OfNat.ofNat || t.isAppOf ``BitVec.ofNat then return .done t
    let ty ← try whnfR (← inferType t) catch _ => return .continue
    if ty.isConstOf ``Bool then
      match kwhnf t with
      | some r => if r.isConstOf ``Bool.true || r.isConstOf ``Bool.false then
          return .done r else return .continue
      | none => return .continue
    if ty.isConstOf ``Nat then
      match natVal t with
      | some n => return .done (mkNatLit n)
      | none => return .continue
    if ty.isConstOf ``Int then
      match kwhnf t with
      | some r =>
        if r.isAppOfArity ``Int.ofNat 1 then
          if let some n := natVal r.appArg! then return .done (toExpr (n : Int))
        if r.isAppOfArity ``Int.negSucc 1 then
          if let some n := natVal r.appArg! then return .done (toExpr (Int.negSucc n))
        return .continue
      | none => return .continue
    if ty.isAppOfArity ``BitVec 1 then
      let some w := natVal ty.appArg! | return .continue
      let some n := natVal (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) t) | return .continue
      return .done (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n))
    return .continue)

/-- Per-walk state: the `twalk_norm` simp context, elaborated once, and a memo
of `simpNorm` results.  Field subterms recur at every step of a walk, so
without the memo each step re-simplified the same already-normal terms. -/
structure WCache where
  ctx : Simp.Context
  simprocs : Simp.SimprocsArray
  memo : IO.Ref (Std.HashMap Lean.Expr Simp.Result)

def WCache.mk' (g : MVarId) : TacticM WCache := do
  let saved ← getGoals
  setGoals [g]
  try
    let stx ← liftMacroM <| expandMacros (← `(tactic| twalk_norm))
    let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
    return { ctx, simprocs, memo := ← IO.mkRef {} }
  finally
    setGoals saved

/-- Debugging (`twalk.kcheck`): kernel-check proof `v` in the current context. -/
def kcheckProof (tag : String) (v : Lean.Expr) : MetaM Unit := do
  unless twalk.kcheck.get (← getOptions) do return
  try
    let v ← instantiateMVars v
    let ty ← instantiateMVars (← inferType v)
    let fvs := (← getLCtx).getFVars
    let v ← mkLambdaFVars fvs v
    let ty ← mkForallFVars fvs ty
    let t0 ← IO.monoMsNow
    let nm := ((← getEnv).asyncPrefix?.getD `x) ++ Name.mkSimple s!"_twalk_kc_{← IO.monoNanosNow}"
    match (← getEnv).addDeclCore 0 (← MonadRecDepth.getMaxRecDepth).toUSize (.thmDecl { name := nm, levelParams := [], type := ty, value := v }) none with
    | .ok _ => pure ()
    | .error e => traceLine s!"[kc {tag}] ERROR {(← (e.toMessageData {}).toString).take 500}"
    traceLine s!"[kc {tag}] {(← IO.monoMsNow) - t0}ms"
  catch e => traceLine s!"[kc {tag}] EXC {(← e.toMessageData.toString).take 300}"

/-- Normalise `e` with the `twalk_norm` simp set and fold closed subterms,
alternately, to a fixpoint (folding exposes new rewrites).  Memoised: the
result depends on `e` alone (no hypotheses are used). -/
def simpNorm (wc : WCache) (e : Lean.Expr) (rounds : Nat := 4) : TacticM Simp.Result := do
  if let some r := (← wc.memo.get)[e]? then return r
  let mut cur := e
  let mut pf : Option Lean.Expr := none
  for _ in [0:rounds] do
    let r := (← simp cur wc.ctx wc.simprocs).1
    let e' ← foldClosed r.expr
    if e' == cur then break
    -- `foldClosed` is definitional, so `r`'s proof also proves `cur = e'`
    let step ← match r.proof? with
      | some p => mkExpectedTypeHint p (← mkEq cur e')
      | none => mkExpectedTypeHint (← mkEqRefl cur) (← mkEq cur e')
    pf ← match pf with
      | none => pure (some step)
      | some p => pure (some (← mkEqTrans p step))
    cur := e'
  let r : Simp.Result := { expr := cur, proof? := pf }
  wc.memo.modify (·.insert e r)
  return r

/-- Decide `c` from the condition alone: normalise it with the walk's cached
`twalk_norm` context (`simpNorm`) and, if that leaves a closed proposition,
evaluate it.  One pass serves both polarities, and neither the simp set nor
the hypotheses are re-processed. -/
def decideFast (wc : WCache) (c : Lean.Expr) : TacticM (Option (Bool × Lean.Expr)) := do
  let r ← simpNorm wc c
  let e := r.expr
  let eqPf ← match r.proof? with
    | some p => pure p
    | none => mkEqRefl c
  if e.isConstOf ``True then return some (true, ← mkAppM ``of_eq_true #[eqPf])
  if e.isConstOf ``False then return some (false, ← mkAppM ``of_eq_false #[eqPf])
  if e.hasFVar || e.hasMVar then return none
  let inst ← try synthInstance (mkApp (mkConst ``Decidable) e) catch _ => return none
  match ← decideClosed e inst with
  | some true =>
    return some (true, ← mkAppM ``Eq.mpr #[eqPf, ← mkDecideProof e])
  | some false =>
    let hn ← mkDecideProof (mkNot e)
    return some (false, ← mkAppM ``mt #[← mkAppM ``Eq.mp #[eqPf], hn])
  | none => return none

/-- Decide condition `c` with the discharger: `(true, h : c)` or `(false, h : ¬c)`.
With `diagnose`, failure is an error explaining both attempts. -/
def decideCond (wc : WCache) (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (c : Lean.Expr) (diagnose := true) :
    TacticM (Option (Bool × Lean.Expr)) := do
  let c' ← foldClosed c
  if twalk.trace.get (← getOptions) then
    traceLine s!"[twalk cond] {← ppExpr c'}"
  let tr (s : String) : TacticM Unit := do
    if twalk.trace.get (← getOptions) then traceLine s!"[twalk cond] => {s}"
  if let some (b, h) ← decideFast wc c' then
    tr s!"{b} (fast)"
    return some (b, ← mkExpectedTypeHint h (if b then c else mkNot c))
  -- cheap normalisation, on both polarities, with the hypotheses in scope
  let cheap ← `(tacticSeq| (try twalk_fold) <;> twalk_norm <;> (try twalk_fold) <;> (try decide) <;> fail)
  -- first with the relevant hypotheses only, then with all of them
  for focus in [true, false] do
    let tag := if focus then " (focused)" else ""
    for (tac, name) in [(cheap, "cheap"), (disch, "disch")] do
      for b in [true, false] do
        let p := if b then c' else mkNot c'
        let t0 ← IO.monoMsNow
        let r ← discharge tac p focus
        tr s!"  {name} {b}{tag}: {r.isSome} {(← IO.monoMsNow) - t0}ms"
        if let some h := r then
          tr s!"{b}{tag}"
          return some (b, ← mkExpectedTypeHint h (if b then c else mkNot c))
  tr "undecided"
  unless diagnose do return none
  let diag (p : Lean.Expr) : TacticM MessageData := do
    let m ← mkFreshExprSyntheticOpaqueMVar p
    let s ← saveState
    let err ← try
        let gs ← Tactic.run m.mvarId! (Tactic.withoutRecover (evalTactic disch))
        let fs ← gs.mapM fun g => do return MessageData.ofFormat (← Meta.ppGoal g)
        pure m!"goals remain:{indentD (MessageData.joinSep fs "\n")}"
      catch ex => pure ex.toMessageData
    s.restore
    return err
  let e1 ← diag c'
  let e2 ← diag (mkNot c')
  throwError "twalk: cannot decide{indentExpr c'}\nproving it failed with:{indentD e1}\nproving the negation failed with:{indentD e2}"

/-! ## One step -/

def tfinArgs (t : Lean.Expr) : MetaM (Array Lean.Expr) := do
  unless t.isAppOfArity ``TFin 6 do throwError "twalk: not a TFin goal{indentExpr t}"
  return t.getAppArgs

def mkTFin (a : Array Lean.Expr) (m : Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst ``TFin) #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, m]

/-- Rewrite the goal with `h : lhs = rhs`.  The goal is a whole Sail program,
so `MVarId.rewrite` (`kabstract` by `isDefEq` at every subterm, then a motive
type check) cost ~0.2 s a call; `lhs` always occurs syntactically here, so it
is abstracted by a cached `Expr.replace` and the motive is left to the kernel.
Falls back to `rewrite` when `lhs` does not occur verbatim. -/
def rewriteGoal (g : MVarId) (h : Lean.Expr) : MetaM MVarId := do
  let tgt ← instantiateMVars (← g.getType)
  if let some (α, l, r) := (← instantiateMVars (← inferType h)).eq? then
    let u ← getLevel α
    let m? ← withLocalDeclD `x α fun x => do
      let body := tgt.replace fun t => if t == l then some x else none
      if body == tgt then return none
      return some (← mkLambdaFVars #[x] body)
    if let some m := m? then
      do
        let eNew := m.bindingBody!.instantiate1 r
        let pf := mkApp6 (mkConst ``congrArg [u, levelOne]) α (mkSort levelZero) l r m h
        kcheckProof "rw" pf
        return ← g.replaceTargetEq eNew pf
  let r ← g.rewrite tgt h
  g.replaceTargetEq r.eNew r.eqProof

/-- Heads of instruction-field expressions produced by the decoder (by last name
component: the Sail model and lean-sail define several variants). -/
def fieldHeads : List String :=
  ["extractLsb", "extractLsb'", "setWidth", "signExtend", "zeroExtend", "sign_extend",
   "zero_extend", "encdec_freg_backwards"]

/-- Normalise the instruction-field subterms of the goal (maximal closed terms with
free variables headed by a field operation), so that the decoded fields do not
stay as large expressions over the instruction word. -/
def normFields (wc : WCache) (g : MVarId) : TacticM MVarId := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let cands : IO.Ref (Array Lean.Expr) ← IO.mkRef #[]
  let seen : IO.Ref (Std.HashSet Lean.Expr) ← IO.mkRef {}
  let rec visit (e : Lean.Expr) : MetaM Unit := do
    if !e.hasFVar then return
    if (← seen.get).contains e then return
    seen.modify (·.insert e)
    if !e.hasLooseBVars then
      if let .const n _ := e.getAppFn then
        if n.isStr && fieldHeads.contains n.getString! then
          cands.modify (·.push e); return
    match e with
    | .app f a => visit f; visit a
    | .lam _ t b _ | .forallE _ t b _ => visit t; visit b
    | .letE _ t v b _ => visit t; visit v; visit b
    | .mdata _ b => visit b
    | .proj _ _ b => visit b
    | _ => return
  visit tgt
  let mut g := g
  let tr := twalk.trace.get (← getOptions)
  let t0 ← IO.monoMsNow
  let mut nrw := 0
  for c in (← cands.get) do
    let r ← simpNorm wc c
    if r.expr == c then continue
    let some h := r.proof? | continue
    if tr then traceLine s!"[twalk fields] {(toString (← ppExpr c)).take 300} ~> {(toString (← ppExpr r.expr)).take 300}"
    kcheckProof "field" h
    try g ← rewriteGoal g h; nrw := nrw + 1
    catch ex =>
      if tr then traceLine s!"[twalk fields] rewrite failed: {← ex.toMessageData.toString}"
  if tr then
    traceLine s!"[twalk fields] {(← cands.get).size} candidates, {nrw} rewritten, {(← IO.monoMsNow) - t0}ms"
  return g

/-- Normalise a split hypothesis; `none` if it turned out to be `False`. -/
def normHyp (wc : WCache) (g : MVarId) (h : FVarId) : TacticM (Option MVarId) := g.withContext do
  let t ← instantiateMVars (← h.getType)
  let r ← simpNorm wc t
  if r.expr == t then return some g
  match ← applySimpResultToLocalDecl g h r (mayCloseGoal := true) with
  | none => return none
  | some (_, g') => return some g'

/-- After rewriting with a new hypothesis `h`: if it is `x = lit` for a
variable `x`, substitute and re-normalise earlier splits (pruning contradictions);
otherwise normalise `h`.  `none` if the branch is infeasible. -/
def substNorm (wc : WCache) (g : MVarId) (h : FVarId) : TacticM (Option MVarId) := do
  let substed ← try
      let g' ← Lean.Meta.subst g h
      pure (some g')
    catch _ => pure none
  match substed with
  | some g' =>
    let mut cur := some g'
    for ld in (← g'.getDecl).lctx do
      if ld.isImplementationDetail || !(`hsplit).isPrefixOf ld.userName then continue
      let some c' := cur | break
      cur ← normHyp wc c' ld.fvarId
    return cur
  | none => normHyp wc g h

/-- Split `g` on `c`; `pos`/`neg` rewrite the goal with the new hypothesis. -/
def splitOn (wc : WCache) (g : MVarId) (c : Lean.Expr) (pos neg : MVarId → Lean.Expr → MetaM MVarId) :
    TacticM (List MVarId) := do
  let s ← g.byCases c `hsplit
  let mut out := []
  for (sg, f) in [(s.1, pos), (s.2, neg)] do
    let g' ← sg.mvarId.withContext do f sg.mvarId (mkFVar sg.fvarId)
    if let some g'' ← substNorm wc g' sg.fvarId then out := out ++ [g'']
  return out

/-- Use a decided condition `h : c`; a variable equation is substituted. -/
def useDecided (wc : WCache) (g : MVarId) (c h : Lean.Expr) (mk : MVarId → Lean.Expr → MetaM MVarId) :
    TacticM (List MVarId) := do
  let isVarEq := match c.eq? with
    | some (_, l, r) => l.isFVar || r.isFVar
    | none => false
  unless isVarEq do return [← mk g h]
  let (fv, g1) ← g.note `hsplit h
  let g2 ← g1.withContext do mk g1 (mkFVar fv)
  match ← substNorm wc g2 fv with
  | some g3 => return [g3]
  | none => return []

/-- The program argument of an exception-monad fold. -/
def foldArgPos (n : Name) : Option Nat :=
  if n == ``Sail.ArchSem.PreSail.PreSailME.run then some 3
  else if n == ``Sail.ArchSem.PreSail.instMonadLiftPreSailMPreSailME.lift then some 4
  else if n == ``Sail.ArchSem.instMonadExceptErrorPreSailME.tryCatch then some 4
  else if n == ``Sail.ArchSem.PreSail.instMonadExceptOfErrorPreSailM.tryCatch then some 3
  else if n == ``Sail.ArchSem.PreSail.sailTryCatch then some 3
  else none

/-- `NoThrow p` for a register access `p`. -/
def noThrowPrim (p : Lean.Expr) : MetaM Lean.Expr := do
  if p.isAppOf ``LeanRV64D.Functions.rX_bits then return ← mkAppM ``noThrow_rX_bits p.getAppArgs
  if p.isAppOf ``LeanRV64D.Functions.wX_bits then return ← mkAppM ``noThrow_wX_bits p.getAppArgs
  if p.isAppOf ``LeanRV64D.Functions.rF_bits then return ← mkAppM ``noThrow_rF_bits p.getAppArgs
  throwError "twalk: no NoThrow lemma for{indentExpr p}"

/-- An equation `l = r` moving the first register access of the program `e`
out of one exception-monad fold (or reassociating a `bind` under one). -/
partial def pushPrim (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e := e.headBeta
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``FreeM.bind then return ← pushPrim args[args.size - 2]!
  let .const n _ := fn | return none
  let some pos := foldArgPos n | return none
  let some m := args[pos]? | return none
  let m := m.headBeta
  let isLiftPrim (y : Lean.Expr) : Bool :=
    isPrim y || (y.isAppOf ``Sail.ArchSem.PreSail.instMonadLiftPreSailMPreSailME.lift &&
      isPrim y.appArg!.headBeta)
  let hint (pf : Lean.Expr) : MetaM Lean.Expr := do
    let some (_, _, r) := (← instantiateMVars (← inferType pf)).eq? | throwError "twalk: push"
    mkExpectedTypeHint pf (← mkEq e r)
  if isLiftPrim m then
    -- `T p` ↦ `T (bind p pure)`
    let pf ← mkEqSymm (← mkAppM ``freeM_bind_pure_right #[m])
    let lam ← withLocalDeclD `z (← inferType m) fun z => mkLambdaFVars #[z] (mkAppN fn (args.set! pos z))
    return some (← mkCongrArg lam pf)
  unless m.getAppFn.isConstOf ``FreeM.bind do return ← pushPrim m
  let ma := m.getAppArgs
  let y := ma[ma.size - 2]!.headBeta; let k := ma[ma.size - 1]!
  if y.getAppFn.isConstOf ``FreeM.bind then
    let ya := y.getAppArgs
    return some (← mkAppM ``freeM_bind_assoc #[ya[ya.size - 2]!, ya[ya.size - 1]!, k])
  unless isLiftPrim y do return ← pushPrim m
  if n == ``Sail.ArchSem.PreSail.instMonadLiftPreSailMPreSailME.lift then
    return some (← hint (← mkAppOptM ``lift_bind #[none, none, args[2]!, none, none, y, k]))
  let p := if isPrim y then y else y.appArg!.headBeta
  if n == ``Sail.ArchSem.PreSail.PreSailME.run then
    return some (← hint (← mkAppM ``run_bind_lift #[p, k]))
  let hp ← noThrowPrim p
  if n == ``Sail.ArchSem.instMonadExceptErrorPreSailME.tryCatch then
    return some (← hint (← mkAppM ``tryCatchE_bind_lift #[hp, k, args[5]!]))
  if n == ``Sail.ArchSem.PreSail.instMonadExceptOfErrorPreSailM.tryCatch then
    return some (← hint (← mkAppM ``tryCatchM_bind #[hp, k, args[4]!]))
  if n == ``Sail.ArchSem.PreSail.sailTryCatch then
    return some (← hint (← mkAppM ``sailTryCatch_bind #[hp, k, args[4]!]))
  return none

/-- Resolve a stop: decide it with the discharger and rewrite the goal; if
neither polarity is provable and `twalk.split` is on, case split. -/
def resolveStop (wc : WCache) (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (g : MVarId) (s : Stop) :
    TacticM (List MVarId) := g.withContext do
  let split := twalk.split.get (← getOptions)
  match s with
  | .prim p =>
    let a ← tfinArgs (← instantiateMVars (← g.getType))
    if twalk.trace.get (← getOptions) then traceLine s!"[twalk prim] {← ppExpr p}"
    let some h ← pushPrim a[5]! | throwError "twalk: cannot bring to the head{indentExpr p}"
    return [← rewriteGoal g h]
  | .cond e =>
    let a := e.getAppArgs
    let c := a[1]!
    let mk (b : Bool) (g : MVarId) (h : Lean.Expr) : MetaM MVarId := do
      let lem := if e.isAppOf ``ite then (if b then ``if_pos else ``if_neg)
        else (if b then ``dif_pos else ``dif_neg)
      rewriteGoal g (← mkAppOptM lem #[c, a[2]!, h, a[0]!, a[3]!, a[4]!])
    match ← decideCond wc disch c (diagnose := !split) with
    | some (true, h) => useDecided wc g c h (mk true)
    | some (false, h) => return [← mk false g h]
    | none => splitOn wc g c (mk true) (mk false)
  | .disc d =>
    if isApp d ``Decidable.decide && d.getAppNumArgs == 2 then
      let c := d.getArg! 0
      let mk (b : Bool) (g : MVarId) (h : Lean.Expr) : MetaM MVarId := do
        rewriteGoal g (← if b then mkAppOptM ``decide_eq_true #[c, d.getArg! 1, h]
          else mkAppOptM ``decide_eq_false #[c, d.getArg! 1, h])
      match ← decideCond wc disch c (diagnose := !split) with
      | some (b, h) => return [← mk b g h]
      | none => splitOn wc g c (mk true) (mk false)
    else if !(← whnfR (← inferType d)).isConstOf ``Bool then
      if twalk.trace.get (← getOptions) then traceLine s!"[twalk disc] {← ppExpr d}"
      let rn ← simpNorm wc d
      if rn.expr != d then
        if let some h := rn.proof? then return [← rewriteGoal g h]
      let r ← simpRw disch g d
      if r.expr == d then throwError "twalk: no twalk_rw lemma applies to{indentExpr d}"
      match r.proof? with
      | some h => return [← rewriteGoal g h]
      | none => return [← rewriteGoal g (← mkEqRefl r.expr)]  -- unreachable in practice
    else
      -- the operands of `<&&>`/`<||>` are `toBool b`: expose `b`
      if d.isAppOfArity ``ToBool.toBool 3 then
        let b := d.appArg!
        return [← rewriteGoal g (← mkExpectedTypeHint (← mkEqRefl b) (← mkEq d b))]
      let tt ← mkEq d (mkConst ``Bool.true)
      if twalk.trace.get (← getOptions) then traceLine s!"[twalk bool] {← ppExpr d}"
      match ← decideFast wc tt with
      | some (true, h) => return [← rewriteGoal g h]
      | some (false, h) => return [← rewriteGoal g (← mkAppM ``eq_false_of_ne_true #[h])]
      | none => pure ()
      let ff ← mkEq d (mkConst ``Bool.false)
      for focus in [true, false] do
        if let some h ← discharge disch tt focus then return [← rewriteGoal g h]
        if let some h ← discharge disch ff focus then return [← rewriteGoal g h]
      unless split do throwError "twalk: cannot decide Bool{indentExpr d}"
      splitOn wc g tt (fun g h => rewriteGoal g h)
        (fun g h => do rewriteGoal g (← mkAppM ``eq_false_of_ne_true #[h]))

/-- One step on the main goal: `.inl g'` to continue, `.inr g'` at the `pure`
leaf (`g'` is then `Q x f orc []`). -/
def step (wc : WCache) (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (g : MVarId) : TacticM (List (MVarId ⊕ MVarId)) := g.withContext do
  let tgt ← instantiateMVars (← g.getType)
  let a ← tfinArgs tgt
  let X := a[0]!; let Q := a[1]!; let orc := a[2]!; let ans := a[3]!; let f := a[4]!
  let replace (m' : Lean.Expr) : MetaM MVarId := g.replaceTargetDefEq (mkTFin a m')
  -- rewrite by a proof `a[5] = m'`
  let replaceEq (m' pf : Lean.Expr) : MetaM MVarId := do
    let tf := mkAppN (mkConst ``TFin) #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!]
    g.replaceTargetEq (mkTFin a m') (← mkCongrArg tf (← mkExpectedTypeHint pf (← mkEq a[5]! m')))
  let (m, stop, pm) ← hnfHead a[5]!
  if let some pm := pm then return [.inl (← replaceEq m pm)]
  if let some s := stop then
    let g' ← replace m
    let g2 ← normFields wc g'
    if g2 != g' then return [.inl g2]
    return (← resolveStop wc disch g' s).map .inl
  let fn := m.getAppFn
  if fn.isConstOf ``FreeM.pure then
    let x := m.appArg!
    let g' ← mkFreshExprSyntheticOpaqueMVar (mkAppN Q #[x, f, orc, ← mkAppOptM ``List.nil #[mkConst ``MemEv]])
    g.assign (← mkAppOptM ``tfin_pure #[X, Q, orc, ans, f, x, g'])
    return [.inr g'.mvarId!]
  if fn.isConstOf ``FreeM.impure then
    let ma := m.getAppArgs
    let call ← whnf ma[ma.size - 2]!
    let k := ma[ma.size - 1]!
    if call.isAppOfArity ``Sum.inr 3 then
      -- a finite choice among `n` alternatives (an undefined value)
      let n ← whnf call.appArg!
      let some n := n.rawNatLit? <|> (← (evalNat n).run) | throwError "twalk: choice of unknown size{indentExpr n}"
      if n == 0 then throwError "twalk: empty choice"
      let pf ← mkAppOptM ``tfin_choose #[X, Q, orc, ans, f, mkNatLit (n - 1), k]
      let [g'] ← g.apply pf | throwError "twalk: choose apply"
      return [.inl g']
    let call ← whnf call.appArg!
    unless call.isAppOfArity ``Except.ok 3 do
      -- only an infeasible branch may fail: refute its hypotheses
      if let some h ← discharge disch (mkConst ``False) then
        g.assign (← mkFalseElim (← g.getType) h)
        return []
      throwError "twalk: failure reached in{indentD (MessageData.ofGoal g)}"
    let o ← whnf call.appArg!
    let oa := o.getAppArgs
    let some (.const cn _) := some o.getAppFn | throwError "twalk: event{indentExpr o}"
    match cn with
    | ``Sail.ArchSem.InstructionEffect.regRead =>
      let r := oa[oa.size - 2]!; let acc := oa[oa.size - 1]!
      let (v, hv) ← resolve f r
      let g' ← mkFreshExprSyntheticOpaqueMVar (mkTFin a (k.beta #[v]))
      g.assign (← mkAppOptM ``tfin_regRead #[X, Q, orc, ans, f, r, acc, k, v, hv, g'])
      return [.inl g'.mvarId!]
    | ``Sail.ArchSem.InstructionEffect.regWrite =>
      let r := oa[oa.size - 3]!; let acc := oa[oa.size - 2]!; let v := oa[oa.size - 1]!
      let f' := mkAppN (mkConst ``MachCSL.BootRegs.set) #[f, r, v]
      let hok ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
        (← mkEq (← mkAppM ``regWriteOk #[r, v]) (mkConst ``Bool.true))
      let g' ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``TFin) #[X, Q, orc, ans, f', k.beta #[mkConst ``Unit.unit]])
      g.assign (← mkAppOptM ``tfin_regWrite #[X, Q, orc, ans, f, r, acc, v, k, hok, g'])
      return [.inl g'.mvarId!]
    | ``Sail.ArchSem.InstructionEffect.memRead =>
      let ans' ← whnf ans
      unless ans'.isAppOfArity ``List.cons 3 do
        throwError "twalk: memory read with no answer left{indentExpr o}"
      let hd ← whnf (ans'.getArg! 1)
      let w := hd.getArg! 3
      let req := oa[oa.size - 1]!
      let rest := ans'.getArg! 2
      let pf ← mkAppOptM ``tfin_memRead #[X, Q, orc, rest, f, req, k, w]
      let gs ← g.apply pf
      let [g'] := gs | throwError "twalk: memRead apply"
      return [.inl g']
    | ``Sail.ArchSem.InstructionEffect.memWrite =>
      let req := oa[oa.size - 3]!; let w := oa[oa.size - 2]!; let t := oa[oa.size - 1]!
      let pf ← mkAppOptM ``tfin_memWrite #[X, Q, orc, ans, f, req, w, t, k]
      let [g'] ← g.apply pf | throwError "twalk: memWrite apply"
      return [.inl g']
    | ``Sail.ArchSem.InstructionEffect.memWriteAnnounce
    | ``Sail.ArchSem.InstructionEffect.barrier | ``Sail.ArchSem.InstructionEffect.cacheOp
    | ``Sail.ArchSem.InstructionEffect.tlbOp
    | ``Sail.ArchSem.InstructionEffect.translationStart
    | ``Sail.ArchSem.InstructionEffect.translationEnd
    | ``Sail.ArchSem.InstructionEffect.archException
    | ``Sail.ArchSem.InstructionEffect.returnException
    | ``Sail.ArchSem.InstructionEffect.clockCycle
    | ``Sail.ArchSem.InstructionEffect.getCycleCount
    | ``Sail.ArchSem.InstructionEffect.printMessage =>
      let dom := (← whnf (← inferType k)).bindingDomain!
      let u := if cn == ``Sail.ArchSem.InstructionEffect.getCycleCount then
          toExpr (0 : Nat) else mkConst ``Unit.unit
      let u ← mkExpectedTypeHint u dom
      let pf0 ← mkAppOptM ``tfin_silent #[X, Q, orc, ans, f, o, k, u]
      let hTy := (← whnf (← inferType pf0)).bindingDomain!
      -- `texec` steps over these definitionally; the kernel checks it
      let hpf ← forallTelescope hTy fun ms body => do
        let some (lhs, _) := body.iff? | throwError "twalk: silent step shape"
        mkLambdaFVars ms (← mkExpectedTypeHint (mkApp (mkConst ``Iff.refl) lhs) body)
      let g' ← mkFreshExprSyntheticOpaqueMVar (mkTFin a (k.beta #[u]))
      g.assign (mkApp2 pf0 hpf g')
      return [.inl g'.mvarId!]
    | _ => throwError "twalk: unsupported event {cn}"
  if fn.isConstOf ``FreeM.bind then
    let ma := m.getAppArgs
    let x := ma[ma.size - 2]!; let k := ma[ma.size - 1]!
    -- general-purpose registers at a symbolic index: one macro step
    let x0 := (← instantiateMVars x).headBeta
    if x0.isAppOfArity ``LeanRV64D.Functions.rX_bits 1 && x0.appArg!.hasFVar then
      let r := x0.appArg!
      let (v, hv) ← resolveGpr f (← mkAppM ``ridx #[r])
      let g' ← mkFreshExprSyntheticOpaqueMVar (mkTFin a (k.beta #[v]))
      g.assign (← mkAppOptM ``tfin_rX_bits #[X, Q, orc, ans, f, r, k, v, hv, g'])
      return [.inl g'.mvarId!]
    if x0.isAppOfArity ``LeanRV64D.Functions.wX_bits 2 && x0.appFn!.appArg!.hasFVar then
      let r := x0.appFn!.appArg!; let v := x0.appArg!
      let f' ← mkAppM ``setGpr #[f, ← mkAppM ``ridx #[r], v]
      let g' ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``TFin) #[X, Q, orc, ans, f', k.beta #[mkConst ``Unit.unit]])
      g.assign (← mkAppOptM ``tfin_wX_bits #[X, Q, orc, ans, f, r, v, k, g'])
      return [.inl g'.mvarId!]
    -- floating-point registers at a symbolic index
    if x0.isAppOfArity ``LeanRV64D.Functions.rF_bits 1 && x0.appArg!.hasFVar then
      let r := x0.appArg!
      let (v, hv) ← resolveFpr f (← mkAppM ``fidx #[r])
      let g' ← mkFreshExprSyntheticOpaqueMVar (mkTFin a (k.beta #[v]))
      g.assign (← mkAppOptM ``tfin_rF_bits #[X, Q, orc, ans, f, r, k, v, hv, g'])
      return [.inl g'.mvarId!]
    if x0.isAppOfArity ``LeanRV64D.Functions.wF_bits 2 && x0.appFn!.appArg!.hasFVar then
      let r := x0.appFn!.appArg!; let v := x0.appArg!
      let f' ← mkAppM ``setFpr #[f, ← mkAppM ``fidx #[r], v]
      let k' ← mkAppM ``FreeM.bind #[← mkAppM ``LeanRV64D.Functions.dirty_fd_context #[mkConst ``Unit.unit], k]
      let g' ← mkFreshExprSyntheticOpaqueMVar (mkAppN (mkConst ``TFin) #[X, Q, orc, ans, f', k'])
      g.assign (← mkAppOptM ``tfin_wF_bits #[X, Q, orc, ans, f, r, v, k, g'])
      return [.inl g'.mvarId!]
    let xOld := x
    let (x, stop, px) ← hnfHead x
    let mkB (z : Lean.Expr) := mkAppN m.getAppFn (ma.set! (ma.size - 2) z)
    let m1 := mkB x
    if let some px ← pcongr mkB xOld px then return [.inl (← replaceEq m1 px)]
    if let some s := stop then
      let g' ← replace m1
      let g2 ← normFields wc g'
      if g2 != g' then return [.inl g2]
      return (← resolveStop wc disch g' s).map .inl
    let xf := x.getAppFn
    if xf.isConstOf ``FreeM.pure then
      let v := x.appArg!
      let m' := k.beta #[v]
      let q ← mkAppOptM ``freeM_bind_pure_left #[none, none, none, none, some v, some k]
      return [.inl (← replaceEq m' q)]
    if xf.isConstOf ``FreeM.impure then
      let xa := x.getAppArgs
      let op := xa[xa.size - 2]!; let k1 := xa[xa.size - 1]!
      let kty ← inferType k1
      let m' ← withLocalDeclD `r kty.bindingDomain! fun rv => do
        mkLambdaFVars #[rv] (← mkAppM ``FreeM.bind #[k1.beta #[rv], k])
      let m'' ← mkAppOptM ``FreeM.impure #[none, none, none, some op, some m']
      let q ← mkAppOptM ``freeM_bind_impure #[none, none, none, none, some op, some k1, some k]
      return [.inl (← replaceEq m'' q)]
    if xf.isConstOf ``FreeM.bind then
      let xa := x.getAppArgs
      let y := xa[xa.size - 2]!; let g1 := xa[xa.size - 1]!
      let Y := (← whnf (← inferType g1)).bindingDomain!
      let Z := (← whnf (← inferType k)).bindingDomain!
      let g2 ← withLocalDeclD `z Y fun z => do
        mkLambdaFVars #[z] (← mkAppM ``FreeM.bind #[g1.beta #[z], k])
      let m' ← mkAppM ``FreeM.bind #[y, g2]
      let g' ← mkFreshExprSyntheticOpaqueMVar (mkTFin a m')
      let pf ← mkAppOptM ``tfin_assoc #[Y, Z, orc, ans, f, X, Q, y, g1, k, g']
      g.assign (← mkExpectedTypeHint pf (mkTFin a m1))
      return [.inl g'.mvarId!]
    throwError "twalk: unexpected head{indentExpr x}"
  throwError "twalk: unexpected program{indentExpr m}"

end SafeJIT.Proc.TWalk

open Lean Elab Tactic in
elab_rules : tactic | `(tactic| twalk_fold) => do
  let mut g ← getMainGoal
  for ld in (← g.getDecl).lctx do
    if ld.isImplementationDetail then continue
    let t ← g.withContext <| instantiateMVars ld.type
    unless (← g.withContext <| Meta.isProp t) do continue
    let t' ← g.withContext <| SafeJIT.Proc.TWalk.foldClosed t
    if t' != t then g ← g.replaceLocalDeclDefEq ld.fvarId t'
  let t ← g.withContext <| instantiateMVars (← g.getType)
  let t' ← g.withContext <| SafeJIT.Proc.TWalk.foldClosed t
  if t' != t then g ← g.replaceTargetDefEq t'
  replaceMainGoal [g]

macro_rules
  | `(tactic| twalk_norm) =>
    `(tactic| simp only [twalk_simp, Int.toNat_natCast, bne_iff_ne, ne_eq, ↓decide_eq_true_eq,
        ↓decide_not, ↓Bool.not_eq_true', ↓decide_eq_false_iff_not, Sail.BitVec.addInt,
        Sail.BitVec.extractLsb, Bool.false_and, Bool.and_false, Bool.true_and,
        Bool.and_true, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
        ↓Bool.or_eq_true, ↓Bool.and_eq_true, ↓Bool.and_eq_false_iff, ↓Bool.or_eq_false_iff,
        ↓Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.not_false, not_or, not_and, ite_true, ite_false, beq_self_eq_true,
        beq_iff_eq, Classical.not_not, Bool.false_eq_true, ↓reduceIte] at *)

/-- The default discharger. -/
macro "twalk_disch" : tactic =>
  `(tactic| first
    | decide
    | ((try twalk_fold) <;> (try twalk_norm) <;> (try twalk_fold) <;> bv_decide)
    | ((try twalk_fold) <;> (try twalk_norm) <;>
        (try simp only [SafeJIT.Proc.bv_umod_eq_zero, SafeJIT.Proc.bv_umod_eq_zero'] at *) <;> (try twalk_fold) <;>
        first | bv_omega | omega)
    | (simp_all <;> fail))

syntax (name := twalkTac) "twalk" (" (" &"disch" " := " tacticSeq ")")? (num)? : tactic

open Lean Elab Tactic in
@[tactic twalkTac] def evalTWalk : Tactic := fun stx => do
  let disch : TSyntax ``Lean.Parser.Tactic.tacticSeq ← if stx[1].getNumArgs == 0 then `(tacticSeq| twalk_disch)
    else pure ⟨stx[1][3]⟩
  let limit := if stx[2].getNumArgs == 0 then 1000000 else stx[2][0].isNatLit?.getD 1000000
  let mut work := [← getMainGoal]
  let wc ← SafeJIT.Proc.TWalk.WCache.mk' (← getMainGoal)
  let mut leaves : Array MVarId := #[]
  let mut n := 0
  let tr := twalk.trace.get (← getOptions)
  while n < limit do
    let g :: rest := work | break
    let t0 ← IO.monoMsNow
    if tr then
      let m ← g.withContext do
        let t ← instantiateMVars (← g.getType)
        let p := t.getAppArgs.back!
        pure s!"{p.getAppFn.constName?.getD `_}"
      SafeJIT.Proc.TWalk.traceLine s!"[twalk {n}] {m}"
    let gty ← g.withContext do instantiateMVars (← g.getType)
    let r ← SafeJIT.Proc.TWalk.step wc disch g
    if twalk.kcheck.get (← getOptions) then try g.withContext do
      let tA ← IO.monoMsNow
      let pf ← instantiateMVars (.mvar g)
      SafeJIT.Proc.TWalk.traceLine s!"[twalk kcheck {n}] inst {(← IO.monoMsNow) - tA}ms size {pf.approxDepth}"
      let mut sorries : Std.HashMap MVarId Lean.Expr := {}
      for m in (pf.collectMVars {}).result do
        let ty ← instantiateMVars (← m.getType)
        sorries := sorries.insert m (mkApp2 (mkConst ``sorryAx [← Meta.getLevel ty]) ty (mkConst ``Bool.false))
      let pf := pf.replace fun e => match e with
        | .mvar m => sorries[m]?
        | _ => none
      let fvs := (← getLCtx).getFVars
      let v ← Meta.mkLambdaFVars fvs pf
      let ty ← Meta.mkForallFVars fvs gty
      let t0 ← IO.monoMsNow
      let nm := ((← Term.getDeclName?).getD `x) ++ Name.mkSimple s!"_twalk_kcheck_{n}"
      match (← getEnv).addDeclCore 0 (← MonadRecDepth.getMaxRecDepth).toUSize (.thmDecl { name := nm, levelParams := [], type := ty, value := v }) none with
      | .ok _ => pure ()
      | .error e =>
        SafeJIT.Proc.TWalk.traceLine s!"[twalk kcheck {n}] ERROR {(← (e.toMessageData {}).toString).take 500}"
      let dt := (← IO.monoMsNow) - t0
      SafeJIT.Proc.TWalk.traceLine s!"[twalk kcheck {n}] {dt}ms"
      catch e => SafeJIT.Proc.TWalk.traceLine s!"[twalk kcheck {n}] EXC {(← e.toMessageData.toString).take 300}"
    if tr then SafeJIT.Proc.TWalk.traceLine s!"[twalk {n}] {(← IO.monoMsNow) - t0}ms"
    let mut next := []
    for x in r do
      match x with
      | .inr g' => leaves := leaves.push g'
      | .inl g' => next := next ++ [g']
    work := next ++ rest
    n := n + 1
  replaceMainGoal (leaves.toList ++ work)
  if work.isEmpty then logInfo m!"twalk: {n} steps, {leaves.size} leaves"
  else logInfo m!"twalk: stopped after {n} steps"
