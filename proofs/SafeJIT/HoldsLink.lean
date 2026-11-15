import SafeJIT.Holds

/-! Linking the specifications of `SafeJIT.Holds` in the top-level module. -/

namespace SafeJIT

open Lean Elab Command Term Meta

/-- `spec_link foo_spec` closes the specification `foo_spec.Stmt`: it declares a
high-priority instance `foo_spec.linked` (parametric only in the specification parameters)
from the instances `spec_holds` declared. Linking the specifications callees first keeps
each instance search shallow. -/
elab "spec_link " id:ident : command => do
  let stmtName ← liftCoreM <| realizeGlobalConstNoOverload (mkIdent (id.getId ++ `Stmt))
  let name := stmtName.getPrefix ++ `linked
  liftTermElabM do
    let stmtTy := (← getConstInfo stmtName).type
    let (ty, val) ← forallTelescope stmtTy fun ps _ => do
      let goal := mkApp (mkConst ``Holds) (mkAppN (mkConst stmtName) ps)
      let v ← synthInstance goal
      return (← mkForallFVars ps goal, ← mkLambdaFVars ps v)
    addDecl (.thmDecl { name, levelParams := [], type := ty, value := val })
    addInstance name .global (prio := 10000)

end SafeJIT
