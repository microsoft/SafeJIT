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

Port of `SafeJIT/RV/Proc/TWalkTac.lean` to the x86 model, without the RISC-V
macro steps for `rX_bits`/`wX_bits`/`rF_bits`/`wF_bits`.
-/
import SafeJIT.X86.TFin
import SafeJIT.X86.WalkSimp

/-- Evaluate closed `Bool`/`Nat`/`Int`/`BitVec` subterms of the goal and hypotheses. -/
syntax "twalk_fold" : tactic
/-- Normalise Sail idioms (the `twalk_simp` set plus Boolean logic). -/
syntax "twalk_norm" : tactic

register_option twalk.split : Bool := {
  defValue := true
  descr := "case split on conditions the discharger cannot decide" }

register_option twalk.stop : String := {
  defValue := ""
  descr := "comma-separated constants twalk leaves unexpanded: a program headed by one \
    ends the walk there, as a leaf goal (see `tfin_ctx`)" }

register_option twalk.trace : Bool := {
  defValue := false
  descr := "print each twalk step (and decided condition) to stderr while walking" }

namespace SafeJIT.X86.TWalk

/-- Append a line to `$TWALK_LOG` (default `/tmp/twalk.log`); stderr is
captured during elaboration, so live progress goes to a file. -/
def traceLine (s : String) : IO Unit := do
  let p := (← IO.getEnv "TWALK_LOG").getD "/tmp/twalk.log"
  let h ← IO.FS.Handle.mk p .append
  h.putStrLn s; h.flush

open Lean Meta Elab Tactic
open Sail Sail.ArchSem
open LeanX86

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

/-- The continuation of one fuel-loop iteration. -/
def fuelStep {m : Type → Type} [Monad m] {β : Type} (e : m β)
    (f : Unit → β → m (ForInStep β)) (n : Nat) : ForInStep β → m β
  | .done b => pure b
  | .yield b => LeanX86.Loop.fuelLoop e f n b

/-- One iteration of a fuel loop, as a rewrite: twalk steps loops with this rather
than by unfolding `fuelLoop`, keeping the fuel a literal. -/
theorem fuelLoop_succ {m : Type → Type} [Monad m] {β : Type} (e : m β)
    (f : Unit → β → m (ForInStep β)) (n : Nat) (b : β) :
    LeanX86.Loop.fuelLoop e f (n + 1) b = f () b >>= fuelStep e f n := by
  show (do match ← f () b with
      | .done b => pure b
      | .yield b => LeanX86.Loop.fuelLoop e f n b) = _
  congr

def isFuelLoop (e : Lean.Expr) : Bool :=
  e.getAppFn.isConstOf ``LeanX86.Loop.fuelLoop && e.getAppNumArgs == 7

theorem eq_rec_constant.{u, v} {α : Sort u} {a a' : α} {β : Sort v} (h : a = a') (y : β) :
    @Eq.rec α a (fun _ _ => β) y a' h = y := by subst h; rfl

/-- What stopped head normalisation. -/
inductive Stop where
  /-- an `ite`/`dite` on an undecided condition (the whole `ite` term) -/
  | cond (ite : Lean.Expr)
  /-- a matcher or recursor stuck on an undecided discriminant -/
  | disc (d : Lean.Expr)
  /-- an `Eq.rec` with a constant motive, stuck on a proof that is not `rfl`
  (the residue of a `match` on a literal after its `x = lit` test) -/
  | eqrec (e : Lean.Expr)
  /-- a subprogram twalk does not enter (`twalk.stop`, or a loop with symbolic
  fuel): the goal is left as a leaf -/
  | opaque (e : Lean.Expr)

/-- Defined by structural recursion (`PreSailME.run`, the `MonadLift` and
`tryCatch` instances, …), other than `FreeM.bind`. -/
def isStructRec (env : Environment) (n : Name) : Bool :=
  n != ``FreeM.bind && (Elab.Structural.eqnInfoExt.find? env n).isSome

/-- The constants of `twalk.stop`. -/
def stopConsts : CoreM (List Name) := do
  let s := twalk.stop.get (← getOptions)
  return (s.splitOn ",").filterMap fun t =>
    let t := t.trimAscii.toString
    if t.isEmpty then none else some t.toName

/-- Head-normalise a program to `pure`/`impure`/`bind`, definitionally.
Returns the normalised program, or the point where it got stuck. -/
partial def hnfHead (e : Lean.Expr) (fuel : Nat := 100000) :
    MetaM (Lean.Expr × Option Stop) := do
  if fuel = 0 then throwError "twalk: hnfHead out of fuel{indentExpr e}"
  let e ← whnfCore e.headBeta
  let fn := e.getAppFn
  if fn.isConstOf ``FreeM.pure || fn.isConstOf ``FreeM.impure || fn.isConstOf ``FreeM.bind then
    return (e, none)
  -- `try … catch` is walked by `progHead`: unfolding it would unfold `bind` inside
  if fn.isConstOf ``Sail.ArchSem.PreSail.sailTryCatch && e.getAppNumArgs ≥ 2 then
    return (e, none)
  if isFuelLoop e then return (e, none)
  if let .const n _ := fn then
    if (← stopConsts).contains n then return (e, some (.opaque e))
    -- walked by `progHead`, which first brings the program argument to a
    -- constructor (unfolding exposes the recursor otherwise)
    if isStructRec (← getEnv) n then return (e, none)
    if n == ``ite && e.getAppNumArgs == 5 then
      let a := e.getAppArgs
      match ← decideClosed a[1]! a[2]! with
      | some true => return ← hnfHead a[3]! (fuel - 1)
      | some false => return ← hnfHead a[4]! (fuel - 1)
      | none => return (e, some (.cond e))
    if n == ``dite && e.getAppNumArgs == 5 then
      let a := e.getAppArgs
      match ← decideClosed a[1]! a[2]! with
      | some true =>
        return ← hnfHead (mkApp a[3]! (← mkDecideProof a[1]!)) (fuel - 1)
      | some false =>
        return ← hnfHead (mkApp a[4]! (← mkDecideProof (mkNot a[1]!))) (fuel - 1)
      | none => return (e, some (.cond e))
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
          return (e, some (.disc d))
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
            let some ci := (← getEnv).find? n | return (e2, some (.disc d))
            let body := (← instantiateValueLevelParams ci fn.constLevels!).beta args'
            return ← hnfHead body (fuel - 1)
          return (e2, some (.disc d))
      match ← withTransparency .all <| Meta.reduceMatcher? e2 with
      | ReduceMatcherResult.reduced e' => return ← hnfHead e' (fuel - 1)
      | _ =>
        if changed then return ← hnfHead e2 (fuel - 1)
    if let some e' ← withTransparency .all <| unfoldDefinition? e then
      return ← hnfHead e' (fuel - 1)
    if let some e' ← withTransparency .all <| delta? e then
      return ← hnfHead e' (fuel - 1)
  if fn.isProj || fn.isConstOf ``Bind.bind || fn.isConstOf ``Pure.pure then
    let e' ← withTransparency .instances <| whnf e
    if e' != e then return ← hnfHead e' (fuel - 1)
  let e' ← withTransparency .all <| whnf e
  if e' != e then return ← hnfHead e' (fuel - 1)
  -- a recursor stuck on its major premise
  if let .const n _ := fn then
    if n == ``Eq.rec && e.getAppNumArgs ≥ 6 then
      let constMotive ← lambdaTelescope e.getAppArgs[2]! fun xs b => do
        let b ← Core.betaReduce (← instantiateMVars b)
        return xs.size == 2 && !xs.any (b.containsFVar ·.fvarId!)
      if constMotive then return (e, some (.eqrec (e.getBoundedAppFn (e.getAppNumArgs - 6))))
    if let some (.recInfo rv) := (← getEnv).find? n then
      if let some d := e.getAppArgs[rv.getMajorIdx]? then
        return (e, some (.disc d))
  throwError "twalk: stuck at{indentExpr e}"

/-- Compose optional equality proofs (`none` is `rfl` up to defeq). -/
def transOpt (p q : Option Lean.Expr) : MetaM (Option Lean.Expr) :=
  match p, q with
  | none, q => pure q
  | p, none => pure p
  | some p, some q => some <$> mkEqTrans p q

/-- `m` with its argument `i` replaced by `x`, and the proof of
`m[a] = m[a']` from `a = a'`. -/
def congrAt (m : Lean.Expr) (i : Nat) (a' : Lean.Expr) (p : Option Lean.Expr) :
    MetaM (Lean.Expr × Option Lean.Expr) := do
  let fn := m.getAppFn; let args := m.getAppArgs
  let m' := mkAppN fn (args.set! i a')
  match p with
  | none => return (m', none)
  | some p =>
    let ctx ← withLocalDeclD `x (← inferType args[i]!) fun x =>
      mkLambdaFVars #[x] (mkAppN fn (args.set! i x))
    return (m', some (← mkCongrArg ctx p))

/-- Head-normalise a program to `pure`/`impure` (or a stop), looking through
`bind` and `sailTryCatch`; returns the program and a proof that the input
equals it (`none`: definitionally). -/
partial def progHead (e : Lean.Expr) : MetaM (Lean.Expr × Option Lean.Expr × Option Stop) := do
  let (e1, st) ← hnfHead e
  if st.isSome then return (e1, none, st)
  if isFuelLoop e1 then
    let a := e1.getAppArgs
    let some k := (← whnf a[5]!).rawNatLit? | return (e1, none, some (.opaque e1))
    if k == 0 then throwError "twalk: loop fuel exhausted"
    let pf ← mkAppOptM ``fuelLoop_succ #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, mkRawNatLit (k - 1), a[6]!]
    let some (_, _, rhs) := (← inferType pf).eq? | throwError "twalk: fuelLoop_succ"
    let pf ← mkExpectedTypeHint pf (← mkEq e1 rhs)
    let (e2, p2, st2) ← progHead rhs
    return (e2, ← transOpt (some pf) p2, st2)
  let fn := e1.getAppFn
  let args := e1.getAppArgs
  let n := args.size
  if let .const c _ := fn then
    if isStructRec (← getEnv) c then
      let mut e2 := e1
      let mut p2 : Option Lean.Expr := none
      for i in [0:n] do
        unless (← whnfR (← inferType args[i]!)).isAppOf ``FreeM do continue
        let (x', px, st) ← progHead args[i]!
        let (e3, p3) ← congrAt e2 i x' px
        e2 := e3; p2 ← transOpt p2 p3
        if st.isSome then return (e2, p2, st)
      let e3 ← withTransparency .all <| whnf e2
      if e3 == e2 then throwError "twalk: stuck at recursive{indentExpr e2}"
      let (e4, p4, st4) ← progHead e3
      return (e4, ← transOpt p2 p4, st4)
  let isTC := fn.isConstOf ``Sail.ArchSem.PreSail.sailTryCatch
  if isTC || fn.isConstOf ``FreeM.bind then
    let (x', px, st) ← progHead args[n - 2]!
    let (e2, p2) ← congrAt e1 (n - 2) x' px
    if st.isSome then return (e2, p2, st)
    let xf := x'.getAppFn
    if xf.isConstOf ``FreeM.pure then
      if isTC then return (x', p2, none)
      let (e3, p3, st3) ← progHead (args[n - 1]!.beta #[x'.appArg!])
      return (e3, ← transOpt p2 p3, st3)
    if xf.isConstOf ``FreeM.impure then
      let xa := x'.getAppArgs
      let call ← whnf xa[xa.size - 2]!
      let k1 := xa[xa.size - 1]!
      if isTC && call.isAppOfArity ``Sum.inl 3 && !(← whnf call.appArg!).isAppOfArity ``Except.ok 3 then
        -- a thrown error: `sailTryCatch` reduces to the handler or a failure
        let (e3, p3, st3) ← progHead (← whnf e2)
        return (e3, ← transOpt p2 p3, st3)
      let k' ← withLocalDeclD `r (← inferType k1).bindingDomain! fun r => do
        mkLambdaFVars #[r] (mkAppN fn (args.set! (n - 2) (k1.beta #[r])))
      return (← mkAppOptM ``FreeM.impure #[none, none, none, some xa[xa.size - 2]!, some k'], p2, none)
    throwError "twalk: progHead: unexpected head{indentExpr x'}"
  return (e1, none, none)

/-! ## Register reads -/

/-- Resolve `f r` through the write tower (`Regs.set`) and, at the base file,
through a hypothesis `f r = v`.  Returns the value and a proof of `f r = v`. -/
partial def resolve (f r : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let r ← whnfR r
  let rec go (cur : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
    let cur := cur.headBeta
    if isApp cur ``Regs.set && cur.getAppNumArgs == 3 then
      let a := cur.getAppArgs
      let r1 ← whnfR a[1]!
      if r1 == r then
        return (a[2]!, ← mkExpectedTypeHint (← mkEqRefl a[2]!) (← mkEq (mkApp cur r) a[2]!))
      if r1.isConst && r.isConst then
        let (v, p) ← go a[0]!
        return (v, ← mkExpectedTypeHint p (← mkEq (mkApp cur r) v))
      throwError "twalk: register not a constant{indentExpr r1}"
    -- the base file: a hypothesis `cur r = v`
    let v := mkApp cur r
    for ld in (← getLCtx) do
      if ld.isImplementationDetail then continue
      let t ← instantiateMVars ld.type
      if let some (_, l, rhs) := t.eq? then
        if l == v then return (rhs, ld.toExpr)
    return (v, ← mkEqRefl v)
  go f

/-! ## The discharger -/

/-- A simp discharger running `disch`; unlike `tacticToDischarge` it fails (rather
than admitting the goal) when `disch` does not close it, and drops any messages. -/
def strictDischarge (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) : TacticM Simp.Discharge := do
  let ctx ← readThe Term.Context
  let st ← getThe Term.State
  return fun e => do
    let mvar ← mkFreshExprSyntheticOpaqueMVar e `simp.discharger
    let msgs ← Core.getMessageLog
    let runTac? : TermElabM (Option Lean.Expr) :=
      try
        Term.withoutModifyingElabMetaStateWithInfo <| Term.withoutErrToSorry do
          let gs ← Tactic.run mvar.mvarId! (Tactic.withoutRecover (evalTactic disch))
          let pf ← instantiateMVars mvar
          if gs.isEmpty && !pf.hasSorry && !pf.hasExprMVar then return some pf
          return none
      catch _ => return none
    let (r, _) ← liftM (m := MetaM) <| Term.TermElabM.run runTac? ctx st
    Core.setMessageLog msgs
    return r

/-- Rewrite `e` with the conditional `twalk_rw` lemmas, side conditions by the
discharger. -/
def simpRw (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (g : MVarId) (e : Lean.Expr) :
    TacticM Simp.Result := do
  let saved ← getGoals
  setGoals [g]
  try
    let stx ← `(tactic| simp only [twalk_rw])
    let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
    let d ← strictDischarge disch
    return (← simp e ctx simprocs (some d)).1
  finally
    setGoals saved

/-- Prove `p` with the discharger, or fail. -/
def discharge (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (p : Lean.Expr) : TacticM (Option Lean.Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let s ← saveState
  try
    let gs ← Tactic.run m.mvarId! (Tactic.withoutRecover (evalTactic disch))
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
        if (`LeanX86).isPrefixOf n then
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

/-- The access kind, address and size of a memory request `req`
(`Mem_request.toArchSem {…}`), as they appear in a `MemEv`: the access kind
as `akFetch` or `akData` when it is one of them, the size as a literal. -/
def memReqFields (req : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let r ← whnf req
  unless r.isAppOf ``Sail.ArchSem.MemRequest.mk && r.getAppNumArgs ≥ 5 do
    throwError "twalk: memory request{indentExpr req}"
  let a := r.getAppArgs
  let a := a.extract (a.size - 5) a.size
  -- `Mem_request.access_kind {…}` and the like: reduce the projection only
  let proj (e : Lean.Expr) : MetaM Lean.Expr := do
    match ← unfoldDefinition? e with
    | some e' => whnfCore e'
    | none => pure e
  let ak ← proj a[0]!
  let ak ← if ← isDefEq ak (mkConst ``SafeJIT.X86.akFetch) then pure (mkConst ``SafeJIT.X86.akFetch)
    else if ← isDefEq ak (mkConst ``SafeJIT.X86.akData) then pure (mkConst ``SafeJIT.X86.akData)
    else foldClosed ak
  return (ak, ← proj a[1]!, ← foldClosed a[3]!)

/-- Replace `req.accessKind`, `req.pa` and `req.size` in `g`'s target by
`memReqFields req`. -/
def normMemEv (g : MVarId) (req : Lean.Expr) : MetaM MVarId := g.withContext do
  let (ak, pa, sz) ← memReqFields req
  let t ← instantiateMVars (← g.getType)
  let t' := t.replace fun e =>
    if e.isAppOf ``Sail.ArchSem.MemRequest.accessKind && e.appArg! == req then some ak
    else if e.isAppOf ``Sail.ArchSem.MemRequest.pa && e.appArg! == req then some pa
    else if e.isAppOf ``Sail.ArchSem.MemRequest.size && e.appArg! == req then some sz
    else none
  if t' == t then return g
  g.replaceTargetDefEq t'

/-- At a leaf, fold closed subterms and write loaded and stored values as
`sail_mask`, the form the bridge lemmas use (`from_bytes_le_mask_*`). -/
def normLeaf (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let isBytes (e : Lean.Expr) := e.isAppOf ``LeanX86.Functions.from_bytes_le ||
    e.isAppOf ``Sail.vecbytes_to_bitvec
  unless (t.find? isBytes).isSome do return g
  let t' ← Meta.transform t (pre := fun e => do
    if isBytes e || (e.isAppOfArity ``BitVec.setWidth 3 && isBytes e.appArg!) then
      return .done (← foldClosed e)
    return .continue)
  let g ← if t' != t then g.replaceTargetDefEq t' else pure g
  let lemmas := [``SafeJIT.X86.from_bytes_le_mask_1, ``SafeJIT.X86.from_bytes_le_mask_2,
      ``SafeJIT.X86.from_bytes_le_mask_4, ``SafeJIT.X86.from_bytes_le_mask_8,
      ``SafeJIT.X86.from_bytes_le_mask_16, ``SafeJIT.X86.to_bytes_le_mask_1,
      ``SafeJIT.X86.to_bytes_le_mask_2, ``SafeJIT.X86.to_bytes_le_mask_4,
      ``SafeJIT.X86.to_bytes_le_mask_8, ``SafeJIT.X86.to_bytes_le_mask_16,
      ``SafeJIT.X86.setWidth_sail_mask]
  let mut thms : SimpTheorems := {}
  for n in lemmas do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext
    { beta := false, eta := false, etaStruct := .none, proj := false, zeta := false,
      iota := false, decide := false, arith := false, dsimp := false, autoUnfold := false }
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simpTarget g ctx (simprocs := #[]) (mayCloseGoal := false)
  let mut g := r.getD g
  -- simp cannot rewrite a value that also occurs in a type (a width computed
  -- from a loaded prefix byte); `rw` abstracts all its occurrences at once
  for n in lemmas do
    for _ in [0:64] do
      let some g' ← g.withContext <| observing? do
          let res ← g.rewrite (← g.getType) (← mkConstWithFreshMVarLevels n)
          unless res.mvarIds.isEmpty do throwError "normLeaf: side goals"
          g.replaceTargetEq res.eNew res.eqProof
        | break
      g := g'
  return g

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

/-- Decide condition `c` with the discharger: `(true, h : c)` or `(false, h : ¬c)`.
With `diagnose`, failure is an error explaining both attempts. -/
def decideCond (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (c : Lean.Expr) (diagnose := true) :
    TacticM (Option (Bool × Lean.Expr)) := do
  let c' ← foldClosed c
  if twalk.trace.get (← getOptions) then
    traceLine s!"[twalk cond] {← ppExpr c'}"
  -- cheap normalisation first, on both polarities: most decoder conditions
  -- reduce to `True`/`False` without a decision procedure
  let cheap ← `(tacticSeq| (try twalk_fold) <;> twalk_norm <;> (try twalk_fold) <;> (try decide) <;> fail)
  let tr (s : String) : TacticM Unit := do
    if twalk.trace.get (← getOptions) then traceLine s!"[twalk cond] => {s}"
  -- `b = true` whose `b` reduces to a literal: `rfl` is a far smaller kernel
  -- check than the simp proofs below (which can make the kernel recurse deeply
  -- through records of symbolic fields)
  if let some (_, b, rhs) := c.eq? then
    if rhs.isConstOf ``Bool.true then
      -- bounded: `whnf` can diverge on e.g. `BitVec.toInt` of wide symbolic values
      let v ← tryCatchRuntimeEx
          (withCurrHeartbeats <| withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 20000 * 1000 }) <|
            withTransparency .default <| whnf b)
          fun _ => pure b
      if v.isConstOf ``Bool.true then
        tr "true (whnf)"; return some (true, ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)) c)
      if v.isConstOf ``Bool.false then
        tr "false (whnf)"; return some (false, ← mkExpectedTypeHint (mkConst ``Bool.false_ne_true) (mkNot c))
  if let some h ← discharge cheap c' then tr "true (cheap)"; return some (true, ← mkExpectedTypeHint h c)
  if let some h ← discharge cheap (mkNot c') then tr "false (cheap)"; return some (false, ← mkExpectedTypeHint h (mkNot c))
  if let some h ← discharge disch c' then tr "true"; return some (true, ← mkExpectedTypeHint h c)
  if let some h ← discharge disch (mkNot c') then tr "false"; return some (false, ← mkExpectedTypeHint h (mkNot c))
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
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  if let some (α, l, r) := (← instantiateMVars (← inferType h)).eq? then
    let u ← getLevel α
    let m? ← withLocalDeclD `x α fun x => do
      let body := tgt.replace fun t => if t == l then some x else none
      if body == tgt then return none
      -- abstracting a decidable condition but not its instance is ill-typed
      let badDec := (body.find? fun t =>
        let n := t.getAppFn.constName?.getD .anonymous
        ((n == ``ite || n == ``dite) && t.getAppNumArgs ≥ 3 && (t.getArg! 1).containsFVar x.fvarId!)
        || (n == ``Decidable.decide && t.getAppNumArgs == 2 && (t.getArg! 0).containsFVar x.fvarId!)).isSome
      if badDec then return none
      return some (← mkLambdaFVars #[x] body)
    if let some m := m? then
      let eNew := m.bindingBody!.instantiate1 r
      let pf := mkApp6 (mkConst ``congrArg [u, levelOne]) α (mkSort levelZero) l r m h
      return ← g.replaceTargetEq eNew pf
  try
    let r ← g.rewrite tgt h
    g.replaceTargetEq r.eNew r.eqProof
  catch _ =>
    -- motive not type correct (a rewritten decidable condition): simp's
    -- congruence closure re-synthesises the instances
    let thms ← ({} : SimpTheorems).add (.other `twalk_rw) #[] h
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    match ← simpTarget g ctx with
    | (some g', _) => return g'
    | (none, _) => throwError "rewriteGoal: goal closed unexpectedly"

/-- Heads of instruction-field expressions produced by the decoder (by last name
component: the Sail model and lean-sail define several variants). -/
def fieldHeads : List String :=
  ["extractLsb", "extractLsb'", "setWidth", "signExtend", "zeroExtend", "sign_extend",
   "zero_extend"]

/-- Normalise the instruction-field subterms of the goal (maximal closed terms with
free variables headed by a field operation), so that the decoded fields do not
stay as large expressions over the instruction word. -/
def normFields (wc : WCache) (g : MVarId) : TacticM MVarId := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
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
  for c in (← cands.get) do
    let r ← simpNorm wc c
    if r.expr == c then continue
    let some h := r.proof? | continue
    try g ← rewriteGoal g h
    catch ex =>
      if tr then traceLine s!"[twalk fields] rewrite failed: {← ex.toMessageData.toString}"
  if tr then traceLine s!"[twalk fields] {(← cands.get).size} candidates"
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

/-- Resolve a stop: decide it with the discharger and rewrite the goal; if
neither polarity is provable and `twalk.split` is on, case split. -/
def resolveStop (wc : WCache) (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (g : MVarId) (s : Stop) :
    TacticM (List MVarId) := g.withContext do
  let split := twalk.split.get (← getOptions)
  match s with
  | .cond e =>
    let a := e.getAppArgs
    let c := a[1]!
    let mk (b : Bool) (g : MVarId) (h : Lean.Expr) : MetaM MVarId := do
      let lem := if e.isAppOf ``ite then (if b then ``if_pos else ``if_neg)
        else (if b then ``dif_pos else ``dif_neg)
      rewriteGoal g (← mkAppOptM lem #[c, a[2]!, h, a[0]!, a[3]!, a[4]!])
    match ← decideCond disch c (diagnose := !split) with
    | some (true, h) => useDecided wc g c h (mk true)
    | some (false, h) => return [← mk false g h]
    | none =>
      let r ← simpRw disch g c
      if r.expr != c then
        if let some h := r.proof? then return [← rewriteGoal g h]
      splitOn wc g c (mk true) (mk false)
  | .opaque _ => return [g]
  | .eqrec e =>
    let a := e.getAppArgs
    let β ← lambdaTelescope a[2]! fun _ b => do Core.betaReduce (← instantiateMVars b)
    let pf ← mkAppOptM ``SafeJIT.X86.TWalk.eq_rec_constant #[a[0]!, a[1]!, a[4]!, β, a[5]!, a[3]!]
    return [← rewriteGoal g (← mkExpectedTypeHint pf (← mkEq e a[3]!))]
  | .disc d =>
    if isApp d ``Decidable.decide && d.getAppNumArgs == 2 then
      let c := d.getArg! 0
      let mk (b : Bool) (g : MVarId) (h : Lean.Expr) : MetaM MVarId := do
        rewriteGoal g (← if b then mkAppOptM ``decide_eq_true #[c, d.getArg! 1, h]
          else mkAppOptM ``decide_eq_false #[c, d.getArg! 1, h])
      match ← decideCond disch c (diagnose := !split) with
      | some (b, h) => return [← mk b g h]
      | none => splitOn wc g c (mk true) (mk false)
    else if !(← whnfR (← inferType d)).isConstOf ``Bool then
      let rn ← simpNorm wc d
      if rn.expr != d then
        if let some h := rn.proof? then return [← rewriteGoal g h]
      let r ← simpRw disch g d
      if r.expr == d then throwError "twalk: no twalk_rw lemma applies to{indentExpr d}"
      match r.proof? with
      | some h => return [← rewriteGoal g h]
      | none => return [← rewriteGoal g (← mkEqRefl r.expr)]  -- unreachable in practice
    else
      let tt ← mkEq d (mkConst ``Bool.true)
      -- e.g. the operands of `<&&>`/`<||>` (`toBool b`): decide them like `if` conditions
      let d' := if d.isAppOfArity ``ToBool.toBool 3 then d.appArg! else d
      match ← decideCond disch (← mkEq d' (mkConst ``Bool.true)) (diagnose := false) with
      | some (true, h) => return [← rewriteGoal g (← mkExpectedTypeHint h tt)]
      | some (false, h) =>
        return [← rewriteGoal g (← mkAppM ``eq_false_of_ne_true #[← mkExpectedTypeHint h (mkNot tt)])]
      | none => pure ()
      let ff ← mkEq d (mkConst ``Bool.false)
      if let some h ← discharge disch ff then return [← rewriteGoal g h]
      let r ← simpRw disch g d
      if r.expr != d then
        if let some h := r.proof? then return [← rewriteGoal g h]
      unless split do throwError "twalk: cannot decide Bool{indentExpr d}"
      splitOn wc g tt (fun g h => rewriteGoal g h)
        (fun g h => do rewriteGoal g (← mkAppM ``eq_false_of_ne_true #[h]))

/-- `resolveStop`, or a leaf at an opaque subprogram. -/
def resolveOrLeaf (wc : WCache) (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (g : MVarId) (s : Stop) :
    TacticM (List (MVarId ⊕ MVarId)) :=
  match s with
  | .opaque _ => return [.inr g]
  | s => return (← resolveStop wc disch g s).map .inl

/-- One step on the main goal: `.inl g'` to continue, `.inr g'` at the `pure`
leaf (`g'` is then `Q x f orc []`, or the `TFin` goal at an opaque subprogram). -/
def step (wc : WCache) (disch : TSyntax ``Lean.Parser.Tactic.tacticSeq) (g : MVarId) : TacticM (List (MVarId ⊕ MVarId)) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let a ← tfinArgs tgt
  let X := a[0]!; let Q := a[1]!; let orc := a[2]!; let ans := a[3]!; let f := a[4]!
  let replace (m' : Lean.Expr) : MetaM MVarId := g.replaceTargetDefEq (mkTFin a m')
  let (m, stop) ← hnfHead a[5]!
  if let some s := stop then
    let g' ← replace m
    let g2 ← normFields wc g'
    if g2 != g' then return [.inl g2]
    return ← resolveOrLeaf wc disch g' s
  -- `try … catch`, at the top or under a `bind`: normalise through it
  let walkTC (m : Lean.Expr) (lvl : Nat) : TacticM (List (MVarId ⊕ MVarId)) := do
    let (m', pm, st) ← if lvl == 0 then progHead m else do
      let i := m.getAppNumArgs - 2
      let (x', px, st) ← progHead m.getAppArgs[i]!
      let (m', pm) ← congrAt m i x' px
      pure (m', pm, st)
    let g' ← match pm with
      | none => replace m'
      | some pm => do
        let g' ← mkFreshExprSyntheticOpaqueMVar (mkTFin a m')
        g.assign (← mkAppM ``tfin_congr #[pm, g'])
        pure g'.mvarId!
    match st with
    | some s => return ← resolveOrLeaf wc disch g' s
    | none => return [.inl g']
  let env ← getEnv
  let viaProgHead (m : Lean.Expr) : Bool :=
    m.getAppFn.isConstOf ``Sail.ArchSem.PreSail.sailTryCatch || isFuelLoop m ||
      m.getAppFn.constName?.any (isStructRec env)
  if viaProgHead m then
    return ← walkTC m 0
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
      let f' := mkAppN (mkConst ``Regs.set) #[f, r, v]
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
      return [.inl (← normMemEv g' req)]
    | ``Sail.ArchSem.InstructionEffect.memWrite =>
      let req := oa[oa.size - 3]!; let w := oa[oa.size - 2]!; let t := oa[oa.size - 1]!
      let pf ← mkAppOptM ``tfin_memWrite #[X, Q, orc, ans, f, req, w, t, k]
      let [g'] ← g.apply pf | throwError "twalk: memWrite apply"
      return [.inl (← normMemEv g' req)]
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
    let (x, stop) ← hnfHead x
    let m1 ← mkAppM ``FreeM.bind #[x, k]
    if stop.isNone && viaProgHead x then
      return ← walkTC m1 1
    if let some s := stop then
      let g' ← replace m1
      let g2 ← normFields wc g'
      if g2 != g' then return [.inl g2]
      return ← resolveOrLeaf wc disch g' s
    let xf := x.getAppFn
    if xf.isConstOf ``FreeM.pure then return [.inl (← replace (k.beta #[x.appArg!]))]
    if xf.isConstOf ``FreeM.impure then
      let xa := x.getAppArgs
      let op := xa[xa.size - 2]!; let k1 := xa[xa.size - 1]!
      let kty ← inferType k1
      let m' ← withLocalDeclD `r kty.bindingDomain! fun rv => do
        mkLambdaFVars #[rv] (← mkAppM ``FreeM.bind #[k1.beta #[rv], k])
      return [.inl (← replace (← mkAppOptM ``FreeM.impure #[none, none, none, some op, some m']))]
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

end SafeJIT.X86.TWalk

open Lean Elab Tactic in
elab_rules : tactic | `(tactic| twalk_fold) => do
  let mut g ← getMainGoal
  for ld in (← g.getDecl).lctx do
    if ld.isImplementationDetail then continue
    let t ← g.withContext <| instantiateMVars ld.type
    unless (← g.withContext <| Meta.isProp t) do continue
    let t' ← g.withContext <| SafeJIT.X86.TWalk.foldClosed t
    if t' != t then g ← g.replaceLocalDeclDefEq ld.fvarId t'
  let t ← g.withContext <| instantiateMVars (← g.getType)
  let t' ← g.withContext <| SafeJIT.X86.TWalk.foldClosed t
  if t' != t then g ← g.replaceTargetDefEq t'
  replaceMainGoal [g]

macro_rules
  | `(tactic| twalk_norm) =>
    `(tactic| simp only [twalk_simp, Int.toNat_natCast, bne_iff_ne, ne_eq, ↓decide_eq_true_eq,
        ↓decide_not, ↓Bool.not_eq_true', ↓decide_eq_false_iff_not, Sail.BitVec.addInt,
        Sail.BitVec.extractLsb, BitVec.toNat_eq_nat, LeanX86.Functions.sail_mask,
        Sail.BitVec.truncate, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend, Bool.false_and, Bool.and_false, Bool.true_and,
        Bool.and_true, Bool.or_false, Bool.false_or, Bool.or_true, Bool.true_or,
        ↓Bool.or_eq_true, ↓Bool.and_eq_true, ↓Bool.not_eq_eq_eq_not, Bool.not_true,
        Bool.not_false, not_or, not_and, ite_true, ite_false, ite_self, beq_self_eq_true,
        beq_iff_eq, Classical.not_not, Bool.false_eq_true, ↓reduceIte] at *)

/-- `bv_decide` after putting sums and products into AC normal form (`ac_nf`).
Effective addresses are sums whose order differs between the model
(`base + disp + (index <<< s) + 0`) and the specifications
(`base + (index <<< s) + disp`). Without the normalisation, `bv_decide` proves
the 64-bit adders commutative and associative by SAT, and stores certificates of
megabytes for each such goal in the `.olean` and the generated C file. Often
`ac_nf` closes the goal itself. -/
macro "bv_decide_ac" : tactic => `(tactic| ((try ac_nf at *) <;> bv_decide))

/-- The default discharger. -/
macro "twalk_disch" : tactic =>
  `(tactic| first
    | decide
    | ((try twalk_fold) <;> (try twalk_norm) <;> (try twalk_fold) <;> bv_decide_ac)
    | ((try twalk_fold) <;> (try twalk_norm) <;>
        (try simp only [SafeJIT.X86.bv_umod_eq_zero, SafeJIT.X86.bv_umod_eq_zero'] at *) <;> (try twalk_fold) <;>
        first | bv_omega | omega)
    | (simp_all <;> fail))

syntax (name := twalkTac) "twalk" (" (" &"disch" " := " tacticSeq ")")? (num)? : tactic

open Lean Elab Tactic in
@[tactic twalkTac] def evalTWalk : Tactic := fun stx => do
  let disch : TSyntax ``Lean.Parser.Tactic.tacticSeq ← if stx[1].getNumArgs == 0 then `(tacticSeq| twalk_disch)
    else pure ⟨stx[1][3]⟩
  let limit := if stx[2].getNumArgs == 0 then 1000000 else stx[2][0].isNatLit?.getD 1000000
  let mut work := [← getMainGoal]
  let wc ← SafeJIT.X86.TWalk.WCache.mk' (← getMainGoal)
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
      SafeJIT.X86.TWalk.traceLine s!"[twalk {n}] {m}"
    let r ← SafeJIT.X86.TWalk.step wc disch g
    if tr then SafeJIT.X86.TWalk.traceLine s!"[twalk {n}] {(← IO.monoMsNow) - t0}ms"
    let mut next := []
    for x in r do
      match x with
      | .inr g' => leaves := leaves.push (← SafeJIT.X86.TWalk.normLeaf g')
      | .inl g' => next := next ++ [g']
    work := next ++ rest
    n := n + 1
  replaceMainGoal (leaves.toList ++ work)
  if work.isEmpty then logInfo m!"twalk: {n} steps, {leaves.size} leaves"
  else logInfo m!"twalk: stopped after {n} steps"
