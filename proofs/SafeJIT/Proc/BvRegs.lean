import Lean
import Std.Tactic.BVDecide

/-! `bv_decide` (since Lean 4.36) only accepts an atom whose type is syntactically
`BitVec w` or `Bool`. Sail register reads `f r : RegisterType r` only reduce to
`BitVec w` or `Bool`, so they and every operation on them become opaque. This
elaborator extends `bv_decide`: it first generalises such terms, in the goal and
in the hypotheses, to variables of their reduced type. -/

namespace SafeJIT.BvRegs
open Lean Meta Elab Tactic

/-- Whether `ty` is a type that `bv_decide` accepts as is. -/
def isBvType (ty : Expr) : Bool := ty.isAppOfArity ``BitVec 1 || ty.isConstOf ``Bool

/-- Collect the closed applications of a local (such as a register read `f r`) whose type
only reduces to `BitVec w` or `Bool`. -/
partial def collect (e : Expr) : StateRefT (Std.HashSet Expr × Array (Expr × Expr)) MetaM Unit := do
  if (← get).1.contains e then return
  modify fun (s, a) => (s.insert e, a)
  match e with
  | .app f a =>
    if e.getAppFn.isFVar && !e.hasLooseBVars && !e.hasMVar then
      let ty ← instantiateMVars (← inferType e)
      if !isBvType ty && !ty.isSort then
        let ty' ← whnfR ty
        if isBvType ty' then
          modify fun (s, as) => (s, as.push (e, ty'))
          return
    collect f; collect a
  | .lam _ t b _ | .forallE _ t b _ => collect t; collect b
  | .letE _ t v b _ => collect t; collect v; collect b
  | .mdata _ b | .proj _ _ b => collect b
  | _ => pure ()

/-- Generalise the register-typed atoms of `g` (see `collect`). -/
def bvRegs (g : MVarId) : MetaM MVarId := g.withContext do
  let mut st : Std.HashSet Expr × Array (Expr × Expr) := ({}, #[])
  (_, st) ← (collect (← instantiateMVars (← g.getType))).run st
  let mut hyps : Array (FVarId × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.isLet then continue
    let t ← instantiateMVars d.type
    if ← isProp t then
      hyps := hyps.push (d.fvarId, t)
      (_, st) ← (collect t).run st
  let atoms := st.2
  if atoms.isEmpty then return g
  let mentions (t : Expr) := (t.find? fun s => atoms.any (·.1 == s)).isSome
  let rev := hyps.filter (mentions ·.2) |>.map (·.1)
  let (_, g) ← g.revert rev (preserveOrder := true)
  let (fvars, g) ← g.generalize (atoms.map fun (e, _) => { expr := e })
  let mut g' := g
  for fv in fvars, (_, ty) in atoms do
    g' ← g'.replaceLocalDeclDefEq fv ty
  return (← g'.introNP rev.size).2

@[no_fallback, tactic Lean.Parser.Tactic.bvDecide]
def evalBvDecideRegs : Tactic := fun stx => do
  let g ← getMainGoal
  let g' ← try bvRegs g catch _ => pure g
  replaceMainGoal [g']
  Lean.Elab.Tactic.BVDecide.evalBvDecide stx

end SafeJIT.BvRegs
