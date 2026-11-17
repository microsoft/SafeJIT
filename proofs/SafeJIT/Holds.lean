import Lean

/-!
# Specifications as assumptions

A function's proof should depend only on the *specifications* of its callees, not on
their proofs, so that the proofs can be checked in parallel. An interface module states
a specification like a theorem, without the proof:

```
spec_theorem foo_spec (x : …) (h : …) : ⊢ … -∗ WP (AExpr.run ⟨&foo#64, x, f⟩) {{ Φ }}
spec_theorem bar_spec := ∀ x, …    -- the statement as a proposition
```

This defines the statement `foo_spec.Stmt` (closed over the section variables it uses,
except `@[spec_param]` instance arguments such as `EngineGS`) and a theorem `foo_spec`
with the original signature plus an instance argument `[Holds foo_spec.Stmt]`. Callers
use `foo_spec` as usual and assume its statement as a section variable
`[Holds foo_spec.Stmt]`.

The proof module gives the proof, as for a theorem with the same signature:

```
spec_holds foo_spec := by …
```

This declares the theorem `foo_spec_pf` (the name recursive proofs use) and an instance
of `Holds foo_spec.Stmt` that is parametric in the `Holds` assumptions of the callees.
The top-level module (`Sep/Safe.lean`) imports every proof module and closes the
specifications one by one, callees first, with `spec_link` (`SafeJIT.HoldsLink`), so that
instance resolution assembles a closed proof. No axioms are involved: an unproven
specification simply leaves an unresolvable instance.
-/

namespace SafeJIT

/-- The proposition `P` (a specification) holds. -/
class Holds (P : Prop) : Prop where
  out : P

open Lean Elab Command Term Meta

/-- Instance classes tagged `@[spec_param]` (such as `EngineGS`) are parameters of a
specification statement `foo_spec.Stmt`; all other section variables are quantified
inside it. -/
initialize specParamExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun as => as.foldl (fun s a => a.foldl NameSet.insert s) {} }

/-- Unlike a tag attribute, `@[spec_param]` may also be added to an imported class (as
the x86 development does for `JitModel`). -/
initialize registerBuiltinAttribute {
    name := `spec_param
    descr := "class of specification parameters"
    add := fun decl _ kind => do
      unless kind == .global do throwError "`spec_param` must be global"
      modifyEnv (specParamExt.addEntry · decl) }

/-- The number of leading binders of each statement `foo_spec.Stmt` that its proof
`spec_holds` takes as parameters: the section variables and the signature's binders. -/
initialize specArityExt : MapDeclarationExtension Nat ← mkMapDeclarationExtension

/-- Whether a binder of type `ty` is a specification parameter. -/
def isSpecParam (env : Environment) (ty : Expr) : Bool :=
  match ty.getAppFn.constName? with
  | some c => (specParamExt.getState env).contains c
  | none => false

/-- Whether a binder of type `ty` is a (possibly quantified) `Holds` assumption. -/
def isHoldsAssumption (ty : Expr) : Bool :=
  ty.getForallBody.isAppOfArity ``Holds 1

/-- `spec_theorem foo_spec sig` declares the specification `foo_spec.Stmt` and the
theorem `foo_spec : sig` that assumes it (see the module docstring). -/
syntax (name := specTheorem) (docComment)? "spec_theorem " ident declSig : command

/-- `spec_theorem foo_spec := P` declares the specification `foo_spec.Stmt` with
statement `P` and the theorem `foo_spec : P` that assumes it. -/
syntax (name := specTheoremDef) (docComment)? "spec_theorem " ident " := " term : command

/-- Declares the specification of `id` with signature `binders : type` (as for
`spec_theorem`). -/
def elabSpecCore (stx : Syntax) (doc? : Option Syntax) (id : Syntax) (binders : Array Syntax)
    (type : Syntax) : CommandElabM Unit := do
  let name := (← getCurrNamespace) ++ id.getId
  let stmtName := name ++ `Stmt
  let sc ← getScope
  runTermElabM fun vars => do
    let (t, nx) ← elabBinders binders fun xs => do
      let t ← elabType type
      synthesizeSyntheticMVarsNoPostponing
      return (← mkForallFVars xs (← instantiateMVars t), xs.size)
    let t ← instantiateMVars t
    if t.hasMVar then throwErrorAt type "spec_theorem: statement contains metavariables"
    -- the section variables the theorem would include (as in `withHeaderSecVars`)
    let mut uids : Std.HashMap FVarId Name := {}
    for (uid, var) in (← read).sectionFVars do
      uids := uids.insert var.fvarId! uid
    let mut st : CollectFVars.State := collectFVars {} t
    for v in vars do
      if let some uid := uids[v.fvarId!]? then
        if sc.includedVars.contains uid then st := st.add v.fvarId!
    st ← st.addDependencies
    for v in vars do
      if let some uid := uids[v.fvarId!]? then
        if sc.omittedVars.contains uid then continue
      let d ← v.fvarId!.getDecl
      if d.binderInfo.isInstImplicit &&
          (collectFVars {} d.type).fvarIds.all st.fvarSet.contains then
        st := st.add v.fvarId!
    let needed := st.fvarSet
    let incl := vars.filter (needed.contains ·.fvarId!)
    let env ← getEnv
    let mut keep := #[]
    let mut others := #[]
    for v in incl do
      if isSpecParam env (← v.fvarId!.getType) then keep := keep.push v
      else others := others.push v
    let stmtVal ← instantiateMVars (← mkLambdaFVars keep (← mkForallFVars others t))
    let stmtTy ← instantiateMVars (← mkForallFVars keep (mkSort .zero))
    let dv : DefinitionVal :=
      { name := stmtName, levelParams := [], type := stmtTy, value := stmtVal,
        hints := .regular 0, safety := .safe }
    addDecl (.defnDecl dv)
    modifyEnv (specArityExt.insert · stmtName (others.size + nx))
    let stmt := mkAppN (mkConst stmtName) keep
    let thm ← withLocalDecl `h .instImplicit (mkApp (mkConst ``Holds) stmt) fun h => do
      let pf := mkAppN (mkApp2 (mkConst ``Holds.out) stmt h) others
      return (← instantiateMVars (← mkForallFVars (incl.push h) t),
        ← instantiateMVars (← mkLambdaFVars (incl.push h) pf))
    let tv : TheoremVal := { name := name, levelParams := [], type := thm.1, value := thm.2 }
    addDecl (.thmDecl tv)
    if let some doc := doc? then
      addDocStringCore name (← getDocStringText ⟨doc⟩)
    addDeclarationRangesFromSyntax name stx id
    addDeclarationRangesFromSyntax stmtName stx id

@[command_elab specTheorem] def elabSpecTheorem : CommandElab := fun stx => do
  let (binders, type) := expandDeclSig stx[3]
  elabSpecCore stx stx[0].getOptional? stx[2] binders.getArgs type

@[command_elab specTheoremDef] def elabSpecTheoremDef : CommandElab := fun stx => do
  elabSpecCore stx stx[0].getOptional? stx[2] #[] stx[4]

/-- The binders of a `spec_theorem` are part of its statement, not unused variables. -/
@[unused_variables_ignore_fn]
def ignoreSpecTheorem : Linter.IgnoreFunction := fun _ stack _ =>
  stack.any fun (s, _) => s.isOfKind ``specTheorem || s.isOfKind ``specTheoremDef

/-- The statement `foo_spec.Stmt`, with its specification parameters found by instance
resolution and its first binders instantiated with `xs`. -/
def specStmtAfter (stmt : Ident) (xs : Array Ident) : TermElabM Expr := do
  let stmtName ← realizeGlobalConstNoOverload stmt
  let mut e := (← getConstInfoDefn stmtName).value
  while e.isLambda do
    e := e.bindingBody!.instantiate1 (← synthInstance e.bindingDomain!)
  for x in xs do
    let .forallE _ _ b _ := e | throwErrorAt x "spec_holds: too many binders"
    let some d := (← getLCtx).findFromUserName? x.getId
      | throwErrorAt x "spec_holds: unknown binder {x}"
    e := b.instantiate1 d.toExpr
  return e

/-- `spec_dom% foo_spec.Stmt x₁ … xₙ`: the type of the binder after `xₙ` of the
statement (used by `spec_holds`). -/
elab "spec_dom% " stmt:ident xs:ident* : term => do
  let .forallE _ d _ _ ← specStmtAfter stmt xs | throwError "spec_holds: too few binders"
  return d

/-- `spec_body% foo_spec.Stmt x₁ … xₙ`: the statement after the binders `x₁ … xₙ` (used
by `spec_holds`). -/
elab "spec_body% " stmt:ident xs:ident* : term => specStmtAfter stmt xs

/-- Names the binders of a `∀` telescope `_p0`, `_p1`, …. -/
def renameBinders (i : Nat) : Expr → Expr
  | .forallE _ t b bi => .forallE (Name.mkSimple s!"_p{i}") t (renameBinders (i + 1) b) bi
  | e => e

/-- Makes `pf` (a proof of `foo_spec.Stmt`, curried over its binders) an instance
`foo_spec.holds`, parametric in the specification parameters and the `Holds` assumptions
of `pf`. -/
def declareSpecHolds (id : Ident) (stmt : Ident) (pfName : Name) : CommandElabM Unit := do
  let stmtName ← liftCoreM <| realizeGlobalConstNoOverload stmt
  let env ← getEnv
  -- rename the binders of `pf` so they can be referred to
  let pfTy := renameBinders 0 (← getConstInfo pfName).type
  let binders ← liftTermElabM <| forallTelescope pfTy fun xs _ => do
    let mut bs : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let isHolds := isHoldsAssumption d.type &&
        d.type.getForallBody.appArg!.getAppFn.constName? != some stmtName
      if isSpecParam env d.type || isHolds then
        let ty ← PrettyPrinter.delab d.type
        bs := bs.push (← `(bracketedBinder| [$(mkIdent d.userName):ident : $ty]))
    return bs
  let pf := mkCIdent pfName
  -- the instance's arguments are exactly `binders`, not the section variables
  let noVars (sc : Scope) : Scope :=
    { sc with varDecls := #[], varUIds := #[], includedVars := [], omittedVars := [] }
  withScope noVars <| elabCommand <| ←
    `(instance $(mkIdent (id.getId ++ `holds)):ident $binders* : Holds $stmt :=
        ⟨by unfold $stmt:ident; first | exact $pf | (intros; apply $pf <;> assumption)⟩)

/-- `spec_holds foo_spec := proof` proves the specification `foo_spec`, as the theorem
`foo_spec_pf` with the signature of `foo_spec` (minus the assumption) would; `proof` may be
any theorem body, with `termination_by`, `where`, or equations. It then makes the proof an
instance of `Holds foo_spec.Stmt` (see the module docstring). Recursive proofs refer to
themselves as `foo_spec_pf`. -/
syntax (name := specHolds) "spec_holds " ident Parser.Command.declVal : command

@[command_elab specHolds] def elabSpecHolds : CommandElab := fun stx => do
  let id : Ident := ⟨stx[1]⟩
  let val : TSyntax ``Parser.Command.declVal := ⟨stx[2]⟩
  let stmt := mkIdent (id.getId ++ `Stmt)
  let stmtName ← liftCoreM <| realizeGlobalConstNoOverload stmt
  let some arity := specArityExt.find? (← getEnv) stmtName
    | throwErrorAt id "spec_holds: {stmtName} is not a specification"
  -- the binders of the statement: its section variables and its signature's binders
  let (names, omitted) ← runTermElabM fun _ => do
    let mut omitted := #[]
    for (uid, var) in (← read).sectionFVars do
      let ty ← var.fvarId!.getType
      unless isSpecParam (← getEnv) ty || isHoldsAssumption ty do omitted := omitted.push uid
    let names ← lambdaTelescope (← getConstInfoDefn stmtName).value fun _ body =>
      forallBoundedTelescope body arity fun xs _ =>
        xs.mapM fun x => return (← x.fvarId!.getUserName, ← x.fvarId!.getBinderInfo)
    return (names, omitted)
  let cstmt := mkCIdent stmtName
  let mut bs : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  let mut prev : Array Ident := #[]
  for (n, bi) in names do
    let x := mkIdent n
    let ty ← `(spec_dom% $cstmt $prev*)
    bs := bs.push <| ← match bi with
      | .implicit => `(bracketedBinder| {$x : $ty})
      | .strictImplicit => `(bracketedBinder| ⦃$x : $ty⦄)
      | .instImplicit => `(bracketedBinder| [$x : $ty])
      | .default => `(bracketedBinder| ($x : $ty))
    prev := prev.push x
  let flat := (id.getId.toString (escape := false)).replace "." "_"
  let pfId := mkIdentFrom id (Name.mkSimple (flat ++ "_pf"))
  -- the section variables other than the specification parameters and the `Holds`
  -- assumptions are binders of the statement
  let omitVars (sc : Scope) : Scope :=
    { sc with omittedVars := sc.omittedVars ++ omitted.toList,
              includedVars := sc.includedVars.filter (!omitted.contains ·) }
  withScope omitVars <| elabCommand <| ←
    `(theorem $pfId:ident $bs* : spec_body% $cstmt $prev* $val:declVal)
  let pfName := (← getCurrNamespace) ++ pfId.getId
  declareSpecHolds id stmt pfName

end SafeJIT
