/-
Symbolic execution of the binary.

`wp_step` executes the instruction at the literal `pc` of a `Wp n ⟨pc, …⟩` goal:
it finds the text index, applies `wp_insn` with the instruction read off
`textAt` by `rfl`, closes a trivial precondition, and normalises the next state
with `wp_simp`.  Data-access preconditions are left as goals.  A conditional
branch leaves an `if` in the `pc`; `wp_split` case-splits on it.
-/
import JuicySteak.Prog.WP
import JuicySteak.Proc.MemFacts

namespace JuicySteak.Image
open JuicySteak.Proc

@[simp] theorem updX_same (x : Nat → BitVec 64) (i : Nat) (v : BitVec 64) (h : i ≠ 0) :
    updX x i v i = v := by simp [updX, h]

@[simp] theorem updX_ne (x : Nat → BitVec 64) (i j : Nat) (v : BitVec 64) (h : j ≠ i) :
    updX x i v j = x j := by simp [updX, h]

@[simp] theorem updX_zero (x : Nat → BitVec 64) (v : BitVec 64) : updX x 0 v = x := by
  funext j; simp [updX]

@[simp] theorem updF_same (x : Nat → BitVec 64) (i : Nat) (v : BitVec 64) : updF x i v i = v := by
  simp [updF]

@[simp] theorem updF_ne (x : Nat → BitVec 64) (i j : Nat) (v : BitVec 64) (h : j ≠ i) :
    updF x i v j = x j := by simp [updF, h]

theorem updX_updX_same (x : Nat → BitVec 64) (i : Nat) (v w : BitVec 64) :
    updX (updX x i v) i w = updX x i w := by
  funext j; simp only [updX]; split <;> simp_all

/-- The text index of a literal `pc`, if it is a text address. -/
def pcIndex? (pc : Nat) : Option Nat :=
  let b := 0x4000017c
  if b ≤ pc ∧ (pc - b) % 4 = 0 ∧ (pc - b) / 4 < textLen then some ((pc - b) / 4) else none

open Lean Meta Elab Tactic

@[simp] theorem updX_apply_zero (x : Nat → BitVec 64) (i : Nat) (v : BitVec 64) :
    updX x i v 0 = x 0 := by unfold updX; split <;> first | rfl | omega

/-- Normalise the state after a step. -/
macro "wp_simp" : tactic => `(tactic| (
  try simp only [Instr.next, Instr.PreA]
  try simp (disch := decide) only [BitVec.add_zero, BitVec.zero_add, updX_apply_zero, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    BitVec.reduceAdd, BitVec.reduceAppend, BitVec.reduceSignExtend, BitVec.reduceAnd,
    BitVec.reduceNot, BitVec.reduceOfNat, BitVec.reduceSub, BitVec.reduceMul,
    BitVec.reduceExtractLsb', BitVec.reduceSetWidth,
    updX_same, updX_ne, updX_zero, updF_same, updF_ne, ne_eq, not_false_eq_true]))

/-- Read the `pc` of a `Wp n s` goal as a literal. -/
def wpGoalPc (g : MVarId) : MetaM Nat := do
  let t ← whnfR (← instantiateMVars (← g.getType))
  let s ← whnfR t.appArg!
  let pc ← if s.isAppOfArity ``AState.mk 5 then pure (s.getArg! 0)
    else pure (← whnfR (← mkAppM ``AState.pc #[s]))
  let pc ← instantiateMVars pc
  match ← getBitVecValue? pc with
  | some ⟨_, v⟩ => return v.toNat
  | none => throwError "wp_step: pc is not a literal: {pc}"

/-- Rewrite with every hypothesis `x k = v` (`k`, `v` literals, e.g. `x 0 = 0` or a
known `gp`), so reads of those registers simplify. -/
def wpX0 : TacticM Unit := withMainContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (_, l, r) := ty.eq? then
      if l.isApp && l.appFn!.isFVar && l.appArg!.nat?.isSome && (← getBitVecValue? r).isSome then
        evalTactic (← `(tactic| try simp only [$(mkIdent d.userName):ident, updX_apply_zero]))

/-- Execute one instruction (or syscall).  The data-access precondition, if not closed,
is left as a goal after the continuation. -/
elab "wp_step" : tactic => do
  let g ← getMainGoal
  let pc ← wpGoalPc g
  let some k := pcIndex? pc | throwError "wp_step: {pc} is not in .text"
  let kStx := Syntax.mkNumLit (toString k)
  let pcStx := Syntax.mkNumLit (toString pc)
  if (textAt k matches .ecall) then
    -- a syscall: leave `hok` and the return continuation as goals
    evalTactic (← `(tactic|
      refine wp_ecall $kStx (by decide) (by exact (by decide : ($pcStx : BitVec 64) = textAddr $kStx))
        rfl ?_ ?_))
    evalTactic (← `(tactic| all_goals ((try simp only [sysArgA_eq]); wp_simp)))
    wpX0
    return
  evalTactic (← `(tactic|
    refine wp_insn $kStx (by decide) (by exact (by decide : ($pcStx : BitVec 64) = textAddr $kStx))
      _ rfl ?_ ?_))
  match ← getGoals with
  | gpre :: gnext :: others =>
    setGoals [gpre]
    evalTactic (← `(tactic| first | exact True.intro | wp_simp))
    if !(← getGoals).isEmpty then wpX0
    let pre ← getGoals
    setGoals [gnext]
    evalTactic (← `(tactic| intro fl; wp_simp))
    wpX0
    setGoals ((← getGoals) ++ pre ++ others)
  | _ => throwError "wp_step: unexpected goals"

/-- `pc_is N` succeeds iff the goal is `Wp _ s` with `s.pc` the literal `N`. -/
elab "pc_is " n:num : tactic => do
  let pc ← wpGoalPc (← getMainGoal)
  unless pc == n.getNat do throwError "pc_is: pc is {pc}"

theorem Wp.zero (s : AState) : Wp 0 s := fun σ _ _ _ => safeN_zero σ

/-- `wp_step` on a goal `Wp (m + 1) s` for a non-syscall instruction, leaving `Wp m` goals:
use it on a loop's back edge, with the loop proved by induction on `m`. -/
elab "wp_step_later" : tactic => do
  let g ← getMainGoal
  let pc ← wpGoalPc g
  let some k := pcIndex? pc | throwError "wp_step_later: {pc} is not in .text"
  let kStx := Syntax.mkNumLit (toString k)
  let pcStx := Syntax.mkNumLit (toString pc)
  evalTactic (← `(tactic|
    refine wp_insn_later $kStx (by decide) (by exact (by decide : ($pcStx : BitVec 64) = textAddr $kStx))
      _ rfl ?_ ?_))
  match ← getGoals with
  | gpre :: gnext :: others =>
    setGoals [gpre]
    evalTactic (← `(tactic| first | exact True.intro | wp_simp))
    if !(← getGoals).isEmpty then wpX0
    let pre ← getGoals
    setGoals [gnext]
    evalTactic (← `(tactic| intro fl; wp_simp))
    wpX0
    setGoals ((← getGoals) ++ pre ++ others)
  | _ => throwError "wp_step_later: unexpected goals"

end JuicySteak.Image
