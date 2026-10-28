/-
Symbolic execution in the separation logic.

`sl_step Hc` executes the `.text` instruction at the literal pc of a goal
`… ⊢ WP (AExpr.run ⟨pc, x, f⟩) {{ Φ }}`, using the persistent code
hypothesis `Hc : textCode`.  A memory access takes its points-to:
`sl_step Hc with Hp` (with `Hp : ptsN a dq p n w` for the accessed `a`);
the points-to is returned under the same name.  Side conditions the tactic
cannot discharge (the accessed address, alignment) are left as goals.
-/
import JuicySteak.Sep.Text
import JuicySteak.Sep.Bytes
import JuicySteak.Prog.Tactic

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Lean Meta Elab Tactic

theorem extractLsb'_setWidth_byte (b : BitVec 8) :
    BitVec.extractLsb' 0 8 (BitVec.setWidth 64 b) = b := by bv_decide

/-- Rewrite with every hypothesis `x 0 = 0` (the zero register). -/
elab "sl_x0" : tactic => withMainContext do
  let mut hs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some (_, l, r) := t.eq? then
      if l.isApp && l.appArg!.nat? == some 0 && (← getBitVecValue? r).any (·.2 == 0) then
        hs := hs.push (mkIdent d.userName)
  unless hs.isEmpty do
    let hs' : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← hs.mapM fun h => `(Lean.Parser.Tactic.simpLemma| $h:ident)
    evalTactic (← `(tactic| simp only [$hs',*]))

/-- Normalise registers after a step. -/
syntax "sl_simp" (Lean.Parser.Tactic.location)? : tactic

/-- The register simp set of `sl_simp`. -/
macro "sl_simp_regs" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  try simp (disch := decide) only [BitVec.add_zero, BitVec.zero_add, updX_apply_zero,
    BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    BitVec.reduceAdd, BitVec.reduceAppend, BitVec.reduceSignExtend, BitVec.reduceAnd,
    BitVec.reduceNot, BitVec.reduceOfNat, BitVec.reduceSub, BitVec.reduceMul,
    BitVec.reduceExtractLsb', BitVec.reduceSetWidth, BitVec.setWidth_zero,
    updX_same, updX_ne, updX_updX_same, extractLsb'_setWidth_byte, updX_zero, updF_same, updF_ne, ne_eq, not_false_eq_true] $[$loc]?)

macro_rules
  | `(tactic| sl_simp) => `(tactic| (
  try simp only [Instr.next, ARegs.st, AState.regs]
  sl_simp_regs
  try (sl_x0; sl_simp_regs)))
  | `(tactic| sl_simp $loc:location) => `(tactic| (
  try simp only [Instr.next, ARegs.st, AState.regs] $loc:location
  sl_simp_regs $loc:location))

/-- The pc of the WP in the conclusion of an Iris goal. -/
def slGoalPcExpr (g : MVarId) : MetaM Lean.Expr := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Iris.ProofMode.Entails' 4 do throwError "sl_step: not an Iris goal"
  let some run := t.appArg!.find? (·.isAppOfArity ``AExpr.run 1)
    | throwError "sl_step: no WP in the goal"
  let r ← whnfR run.appArg!
  let pc ← if r.isAppOfArity ``ARegs.mk 3 then pure (r.getArg! 0)
    else whnfR (← mkAppM ``ARegs.pc #[r])
  instantiateMVars pc

/-- The literal pc of the WP in the conclusion of an Iris goal. -/
def slGoalPc (g : MVarId) : MetaM Nat := do
  let pc ← slGoalPcExpr g
  match ← getBitVecValue? pc with
  | some ⟨_, v⟩ => return v.toNat
  | none => throwError "sl_step: pc is not a literal: {pc}"

/-- Close the side conditions of a memory rule where possible. -/
macro "sl_side" : tactic => `(tactic| first
  | exact Nat.mod_one _
  | (simp only [Instr.access]; done)
  | (simp only [Instr.access]; sl_simp; with_reducible rfl)
  | (simp only [Instr.access, BitVec.reduceAppend, BitVec.reduceSignExtend, BitVec.add_zero]; rfl)
  | with_reducible assumption
  | (sl_simp; done)
  | (with_reducible decide)
  | bv_omega
  | skip)

/-- Run `tac`, then `sl_side` on every new non-Iris goal. -/
def slRule (tac : TSyntax `tactic) : TacticM Unit := do
  evalTactic tac
  let gs ← getGoals
  let mut main := #[]
  let mut side := #[]
  for g in gs do
    if (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
      main := main.push g
    else side := side.push g
  let mut rest := #[]
  for g in side do
    setGoals [g]
    evalTactic (← `(tactic| sl_side))
    rest := rest ++ (← getGoals)
  setGoals (main ++ rest).toList

/-- Turn a cell hypothesis into a one-byte `ptsN`; whether it was a cell. -/
def slToPts (hp : TSyntax `ident) : TacticM Bool := do
  let s ← saveState
  try
    evalTactic (← `(tactic| ihave $hp:ident := cell_ptsN1 $$ $hp:ident))
    return true
  catch _ =>
    s.restore
    return false

syntax "sl_step " ident (" with " ident)? : tactic

elab_rules : tactic
  | `(tactic| sl_step $hc:ident $[with $hp?:ident]?) => do
    let pc ← slGoalPc (← getMainGoal)
    let some k := pcIndex? pc | throwError "sl_step: {pc} is not in .text"
    let kS := Syntax.mkNumLit (toString k)
    let pcS := Syntax.mkNumLit (toString pc)
    let .insn i := textAt k | throwError "sl_step: ecall at {pc}"
    let hpc ← `(term| (by exact (by decide : ($pcS : BitVec 64) = textAddr $kS)))
    match i.accessKind, hp? with
    | 0, _ =>
      slRule (← `(tactic|
        iapply (wp_text_none $kS (by decide) rfl $hpc rfl rfl) $$ $hc:ident))
      evalTactic (← `(tactic| iintro !> %fl %m))
      evalTactic (← `(tactic| sl_simp))
    | 1, some hp =>
      let cell ← slToPts hp
      slRule (← `(tactic|
        iapply (wp_text_load $kS (by decide) rfl $hpc rfl ?ha ?haa ?hn ?hal (by first | assumption | rfl)) $$ $hc:ident $hp:ident))
      evalTactic (← `(tactic| iintro !> $hp:ident %fl %m %hld))
      evalTactic (← `(tactic| sl_simp))
      evalTactic (← `(tactic| sl_simp at hld))
      evalTactic (← `(tactic| try simp only [hld, Option.getD_some]))
      evalTactic (← `(tactic| sl_simp))
      if cell then evalTactic (← `(tactic| ihave $hp:ident := ptsN1_cell $$ $hp:ident))
    | 2, some hp =>
      let cell ← slToPts hp
      slRule (← `(tactic|
        iapply (wp_text_store $kS (by decide) rfl $hpc rfl ?ha ?haa ?hn ?hal (by first | assumption | rfl)
          (by first | assumption | rfl)) $$ $hc:ident $hp:ident))
      evalTactic (← `(tactic| iintro !> $hp:ident))
      evalTactic (← `(tactic| sl_simp))
      if cell then evalTactic (← `(tactic| ihave $hp:ident := ptsN1_cell $$ $hp:ident))
    | _, _ => throwError "sl_step: memory access at {pc} needs `with Hp`"

/-- Case split (as `hpc`, or the given name) on the condition of a branching pc. -/
elab "sl_cases" h:(ppSpace colGt ident)? : tactic => withMainContext do
  let h := h.getD (mkIdent `hpc)
  let pc ← slGoalPcExpr (← getMainGoal)
  unless pc.isAppOfArity ``ite 5 do throwError "sl_cases: pc is not an `if`"
  let c ← Term.exprToSyntax (pc.getArg! 1)
  evalTactic (← `(tactic| by_cases $h:ident : $c))
  let g1 :: g2 :: rest ← getGoals | throwError "sl_cases: by_cases failed"
  setGoals [g1]; evalTactic (← `(tactic| rw [if_pos $h:ident]))
  let g1s ← getGoals
  setGoals [g2]; evalTactic (← `(tactic| rw [if_neg $h:ident]))
  let g2s ← getGoals
  setGoals (g1s ++ g2s ++ rest)

/-- `sl_regs y hy`: name the register file of the goal's WP, `hy : … = y`
(to instantiate a callee's spec at it). -/
elab "sl_regs " y:ident hy:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let some run := t.appArg!.find? (·.isAppOfArity ``AExpr.run 1)
    | throwError "sl_regs: no WP in the goal"
  let r ← whnfR run.appArg!
  unless r.isAppOfArity ``ARegs.mk 3 do throwError "sl_regs: registers not explicit"
  let xs ← Term.exprToSyntax (r.getArg! 1)
  evalTactic (← `(tactic| generalize $hy:ident : $xs = $y:ident))

syntax "sl_ecall " ident " as " ident ident : tactic

/-- `sl_ecall Hc as Hi htx` at an `ecall`: adds `Hi : instrAt pc ecallInsn` and
`htx : TextPC pc`, for the syscall rules of `Sep.Sys`. -/
elab_rules : tactic
  | `(tactic| sl_ecall $hc:ident as $hi:ident $htx:ident) => do
    let g ← getMainGoal
    let pc ← slGoalPc g
    let some k := pcIndex? pc | throwError "sl_ecall: {pc} is not in .text"
    let t := (← instantiateMVars (← g.getType)).consumeMData
    let some run := t.appArg!.find? (·.isAppOfArity ``AExpr.run 1)
      | throwError "sl_ecall: no WP in the goal"
    let rS ← Term.exprToSyntax run.appArg!
    let kS := Syntax.mkNumLit (toString k)
    let pcS := Syntax.mkNumLit (toString pc)
    evalTactic (← `(tactic| have $htx:ident : TextPC (ARegs.pc $rS) := by
      show TextPC (BitVec.ofNat 64 $pcS)
      rw [show (BitVec.ofNat 64 $pcS) = textAddr $kS by decide]
      exact textAddr_textPC $kS (by decide)))
    evalTactic (← `(tactic| ihave $hi:ident :=
      (textCode_ecall (k := $kS) (pc := ARegs.pc $rS) (by decide) rfl
        (by exact (by decide : (BitVec.ofNat 64 $pcS) = textAddr $kS))) $$ $hc:ident))

end JuicySteak.Sep
