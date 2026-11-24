/-
Symbolic execution in the separation logic: `xstep`.

On an Iris goal `… ⊢ WP (AExpr.run f) {{ Φ }}`, with pure hypotheses
`hcfg : Cfg f` and `hrip : f .RIP = pc` (`pc` a literal), and the code
`Hc : codeAt a bs` covering `pc`:

* `xstep Hc` executes an instruction that accesses no data (`wp_step`);
* `xstep Hc with Hd` one that reads the bytes `Hd : bytesQ d dq p ds`
  (`wp_step_r`), returning `Hd`;
* `xstep Hc with Hd writes ds'` one that writes inside the owned bytes
  `Hd : bytesAt d p ds`, leaving `ds'` there (`wp_step_w`).

The instruction is run with `x86_step`'s machinery: named arguments are passed
to the bridge lemma (`xstep Hc with Hd (v := x)`).  Side conditions and data
accesses are left as goals, with `hdat : Holds μ d p ds` and
`hfit : d.toNat + ds.length < 2 ^ 64` and `huser` (the bytes are at user, hence
canonical, addresses: `UserAddr.canonical`) about the memory `μ` (`Holds.load`,
`Holds.can`, `Holds.store1`, `writes_store1`), followed by the continuation, in
which `f`, `hcfg`, `hrip`, `hgpr`, … describe the state after the instruction.
-/
import SafeJIT.X86.StepTac
import SafeJIT.X86.Sep.Rules
import SafeJIT.X86.BridgeMemBase

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Byte Mem OS)
open SafeJIT.X86

/-- **The instruction rule** for `StepS`: a bridge lemma for `f`, whose memory
events `μ` serves into a memory satisfying `Q`. -/
theorem stepS_cycle {f : Regs} {μ : Mem} {os : OS} {ans : List Ans} {P : Regs → List MemEv → Prop}
    {Q : Regs → Mem → Prop} (hns : ¬ atSyscall ⟨f, μ, os⟩)
    (h : ∀ orc, TFin (fun _ f' _ evs => P f' evs) orc ans f cycle)
    (hQ : ∀ f' evs, P f' evs → ∃ μ', Serves μ evs μ' ∧ Q f' μ') : StepS f μ os Q :=
  ⟨hns, wpS_cycle_of_tfin (σ := ⟨f, μ, os⟩) h fun f' evs hp =>
    let ⟨μ', hs, hq⟩ := hQ f' evs hp; ⟨μ', hs, rfl, hq⟩⟩

/-- Owned bytes are at canonical addresses. -/
theorem UserAddr.canonical {a : Addr} (h : UserAddr a) : Canonical a := by
  simp only [UserAddr, SafeJIT.Proc.Sys.userTop] at h
  refine .inl (BitVec.eq_of_toNat_eq ?_)
  simp [Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt (by omega)]

namespace StepTac
open Lean Meta Elab Tactic
open SafeJIT.X86.StepTac

/-- The name of the register file of the WP in the conclusion of an Iris goal. -/
def goalRegsName (g : MVarId) : MetaM Name := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some run := t.find? (·.isAppOfArity ``AExpr.run 1) | throwError "xstep: no WP in the goal"
  let f := run.appArg!
  if f.isFVar then f.fvarId!.getUserName else return `f

syntax (name := xstepStx) "xstep " ident (" with " ident (" writes " term:max)?)?
  (ppSpace colGt Lean.Parser.Term.namedArgument)* : tactic

@[tactic xstepStx] def evalXStep : Tactic := fun stx => do
  let hc : Ident := ⟨stx[1]⟩
  let w := stx[2]
  let hd? : Option Ident := if w.getNumArgs > 0 then some ⟨w[1]⟩ else none
  let ds'? : Option Term :=
    if w.getNumArgs > 0 && w[2].getNumArgs > 0 then some ⟨w[2][1]⟩ else none
  let args := stx[3].getArgs
  let fName ← goalRegsName (← getMainGoal)
  let fId := mkIdent fName
  -- The rule.
  match hd?, ds'? with
  | none, _ => evalTactic (← `(tactic| iapply (wp_step ?hS) $$ $hc:ident))
  | some hd, none => evalTactic (← `(tactic| iapply (wp_step_r ?hS) $$ $hc:ident $hd:ident))
  | some hd, some ds' =>
    evalTactic (← `(tactic| iapply (wp_step_w _ $ds' ?hlen ?hS) $$ $hc:ident $hd:ident))
  let gs ← getGoals
  let some gS ← gs.findM? fun g => return (← g.getTag).eraseMacroScopes == `hS
    | throwError "xstep: no `hS` goal"
  let gLen? ← gs.findM? fun g => return (← g.getTag).eraseMacroScopes == `hlen
  let some gK ← gs.findM? fun g => do
      return (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity
        ``Iris.ProofMode.Entails' 4
    | throwError "xstep: no continuation"
  -- `ds'` has the length of `ds`.
  let lenGs ← match gLen? with
    | some g => do
      match ← tryOn g (evalTactic (← `(tactic| first | rfl | (simp; done) | fail))) with
      | some [] => pure []
      | _ => pure [g]
    | none => pure []
  -- The step.
  setGoals [gS]
  let ids := [`μ, `os, `hcode] ++ (if hd?.isSome then [`hdat, `hfit, `huser] else [])
  let ids := ids.toArray.map mkIdent
  evalTactic (← `(tactic| intro $ids*))
  let news ← stepAuto args false
  let side ← getGoals
  -- The continuation.
  setGoals [gK]
  let hpost := mkIdent `hpost
  match hd? with
  | none => evalTactic (← `(tactic| iintro !> %$fId:ident %$hpost:ident))
  | some hd => evalTactic (← `(tactic| iintro !> $hd:ident %$fId:ident %$hpost:ident))
  let pats ← news.mapM fun n => `(Lean.Parser.Tactic.rcasesPatLo| $(mkIdent n):ident)
  if news.isEmpty then
    evalTactic (← `(tactic| clear $hpost:ident))
  else
    evalTactic (← `(tactic| obtain ⟨$[$pats],*⟩ := $hpost:ident))
  let k ← getGoals
  setGoals (side ++ lenGs ++ k)

end StepTac

end SafeJIT.X86.Sep
