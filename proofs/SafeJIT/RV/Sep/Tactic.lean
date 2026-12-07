/-
Symbolic execution in the separation logic.

`sl_step Hc` executes the `.text` instruction at the literal pc of a goal
`… ⊢ WP (AExpr.run ⟨pc, x, f⟩) {{ Φ }}`, using the persistent code
hypothesis `Hc : textCode`.  A memory access takes its points-to:
`sl_step Hc` (with `Hp : ptsN a dq p n w` for the accessed `a`);
the points-to is returned under the same name.  Side conditions the tactic
cannot discharge (the accessed address, alignment) are left as goals.

Without `with`, `sl_step` finds the points-to itself: it reads the base register
and offset off the instruction, and looks for a hypothesis `ptsN a …`,
`∃ w, ptsN a …` or a block `slots b k` covering the address, comparing addresses
as an atom plus a constant (so `x 2 - 24` matches `sp + 8` after `addi sp, sp, -32`).
A block is split around the accessed slot.  This makes stack accesses independent
of the frame layout: proofs no longer name slots or offsets.

`sl_slots H : slots a k` gathers the words and blocks covering `[a, a + 8k)` back
into one block, and `sl_steps Hc` steps through straight-line code up to the next
branch, jump or `ecall` (e.g. a function prologue, whatever the compiler scheduled
into it).

`sl_saved H : savedAt S x sv` gathers the spill slots `sv` (read off the code with
`frameSaves`/`spillsIn`) holding `x`'s registers, `sl_words H : wordsAt S sv` the same slots
with any contents, and `sl_unsave H` splits either back into points-tos `H_r`.
-/
import SafeJIT.RV.Sep.Text
import SafeJIT.RV.Sep.Frame
import SafeJIT.RV.Prog.Tactic
import SafeJIT.Proc.RefreshInst

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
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

/-! ## Finding the points-to of an access -/

/-- An address as an optional atom plus a constant offset (mod `2^64`). -/
partial def linAddr (e : Lean.Expr) : MetaM (Option Lean.Expr × Int) := do
  let e := (← instantiateMVars e).consumeMData
  if let some ⟨w, v⟩ ← getBitVecValue? e then
    if w == 64 then return (none, v.toNat)
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    let (a, i) ← linAddr (e.getArg! 4)
    let (b, j) ← linAddr (e.getArg! 5)
    if e.isAppOfArity ``HSub.hSub 6 then
      if b.isNone then return (a, i - j)
    else match a, b with
      | some a, none => return (some a, i + j)
      | none, b => return (b, i + j)
      | _, _ => pure ()
  return (some e, 0)

/-- `(a - b) mod 2^64` if the atoms of `a` and `b` agree. -/
def linDiff0 (a b : Option Lean.Expr × Int) : MetaM (Option Nat) := do
  let same ← match a.1, b.1 with
    | none, none => pure true
    | some x, some y => withReducible <| withNewMCtxDepth <| isDefEq x y
    | _, _ => pure false
  return if same then some ((a.2 - b.2) % (2 ^ 64 : Int)).toNat else none

/-- The address `a`, and its forms after rewriting its atom with a local equation
(`hsp : y 2 = x 2 - 496` relates a stack pointer to the frame it points into). -/
def linForms (a : Option Lean.Expr × Int) : MetaM (Array (Option Lean.Expr × Int)) := do
  let mut out := #[a]
  let some at_ := a.1 | return out
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (ty, l, r) := (← instantiateMVars d.type).consumeMData.eq? | continue
    unless ty.isAppOfArity ``BitVec 1 do continue
    for (u, v) in [(l, r), (r, l)] do
      let (ua, uo) ← linAddr u
      let some ua := ua | continue
      if ← withReducible <| withNewMCtxDepth <| isDefEq ua at_ then
        let (va, vo) ← linAddr v
        out := out.push (va, a.2 - uo + vo)
  return out

/-- `(a - b) mod 2^64` if the atoms of `a` and `b` agree, possibly after rewriting one of
them with a local equation. -/
def linDiff (a b : Option Lean.Expr × Int) : MetaM (Option Nat) := do
  if let some d ← linDiff0 a b then return some d
  for a' in ← linForms a do
    for b' in ← linForms b do
      if let some d ← linDiff0 a' b' then return some d
  return none

/-- Register `j` of a register file `updX (… x …) i v`. -/
partial def regVal (xs : Lean.Expr) (j : Nat) : MetaM Lean.Expr := do
  let xs := (← instantiateMVars xs).consumeMData
  if xs.isAppOfArity ``updX 3 then
    if let some i := (xs.getArg! 1).nat? then
      return ← if i == j && j != 0 then pure (xs.getArg! 2) else regVal (xs.getArg! 0) j
  return mkApp xs (mkNatLit j)

/-- The register file of the WP in the conclusion of an Iris goal. -/
def slGoalRegs (g : MVarId) : MetaM Lean.Expr := do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some run := t.appArg!.find? (·.isAppOfArity ``AExpr.run 1)
    | throwError "sl_step: no WP in the goal"
  let r ← whnfR run.appArg!
  unless r.isAppOfArity ``ARegs.mk 3 do throwError "sl_step: registers not explicit"
  return r.getArg! 1

/-- The spatial hypotheses of an Iris goal. -/
partial def irisHyps {u prop bi} : ∀ {e}, @Iris.ProofMode.Hyps u prop bi e → Array (Name × Bool × Lean.Expr)
  | _, .emp _ => #[]
  | _, .hyp _ n _ p ty _ => #[(n, p.isConstOf ``Bool.true, ty)]
  | _, .sep _ _ _ _ l r => irisHyps l ++ irisHyps r

/-- A stack-like hypothesis: a word (`known` contents or not) or a block of slots. -/
inductive Piece where
  | word (a : Lean.Expr) (n : Nat) (known : Bool)
  | block (a : Lean.Expr) (k : Nat)
  deriving Inhabited

def Piece.addr : Piece → Lean.Expr
  | .word a .. | .block a _ => a

def classifyHyp (ty : Lean.Expr) : MetaM (Option Piece) := do
  let ty := (← instantiateMVars ty).consumeMData
  let pts? (e : Lean.Expr) : Option (Lean.Expr × Nat) :=
    if e.isAppOf ``ptsN && e.getAppNumArgs ≥ 5 then
      let args := e.getAppArgs
      (args[args.size - 2]!.nat?).map (args[args.size - 5]!, ·)
    else none
  if let some (a, n) := pts? ty then return some (.word a n true)
  if ty.isAppOf ``slots && ty.getAppNumArgs ≥ 2 then
    let args := ty.getAppArgs
    if let some k := args[args.size - 1]!.nat? then return some (.block args[args.size - 2]! k)
  if ty.isAppOf `SafeJIT.Sep.word8 && ty.getAppNumArgs ≥ 1 then
    return some (.word ty.appArg! 8 false)
  if ty.isAppOf ``Iris.BI.BIBase.exists then
    if let .lam _ _ b _ := ty.appArg! then
      if let some (a, n) := pts? b then
        unless a.hasLooseBVars do return some (.word a n false)
  return none

/-- Run a tactic given as a string (for Iris patterns, whose `$` token clashes with
antiquotations). -/
def evalTacticStr (str : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic str with
  | .ok stx => evalTactic stx
  | .error e => throwError "internal: cannot parse `{str}`: {e}"

/-- A fresh local name `w_i`. -/
def freshLocal (base : String) : TacticM String := withMainContext do
  let lctx ← getLCtx
  let mut i := 0
  while lctx.findFromUserName? (Name.mkSimple s!"{base}_{i}") |>.isSome do i := i + 1
  return s!"{base}_{i}"

/-- A fresh Iris hypothesis name `base_i`. -/
def freshIName (used : Array Name) (base : String) : Name := Id.run do
  let mut i := 0
  while used.contains (Name.mkSimple s!"{base}_{i}") do i := i + 1
  return Name.mkSimple s!"{base}_{i}"

/-- `atom ± c` as syntax, for the address `(atom, o)`. -/
def linSyntax (at? : Option Lean.Expr) (o : Int) : TermElabM Term := do
  let o := o % (2 ^ 64 : Int)
  let neg := o ≥ 2 ^ 63
  let c := Syntax.mkNumLit (toString (if neg then 2 ^ 64 - o else o))
  match at? with
  | none => `(($c : BitVec 64))
  | some a =>
    let a ← Term.exprToSyntax a
    if o == 0 then return a
    if neg then `($a - $c) else `($a + $c)

/-- Find (or split out of a block) the points-to accessed by `i`; its name. -/
def slFindAt (acc : Option Lean.Expr × Int) (n : Nat) : TacticM (Option Name) := withMainContext do
  let g ← getMainGoal
  let some ig := Iris.ProofMode.parseIrisGoal? (← instantiateMVars (← g.getType)) | return none
  let hyps := irisHyps ig.hyps
  let used := hyps.map (·.1)
  let mut blk : Option (Name × Lean.Expr × Nat × Nat) := none
  for (nm, pers, ty) in hyps do
    if pers then continue
    let some pc ← classifyHyp ty | continue
    let some d ← linDiff acc (← linAddr pc.addr) | continue
    match pc with
    | .word _ m known =>
      if d == 0 && m == n then
        unless known do
          evalTacticStr s!"icases {nm} with ⟨%{← freshLocal "w"}, {nm}⟩"
        return some nm
    | .block a k =>
      if n == 8 && d % 8 == 0 && d < 8 * k && blk.isNone then blk := some (nm, a, k, d / 8)
  let some (nm, a, k, j) := blk | return none
  let mid := freshIName used "Hs"
  let hi := freshIName (used.push mid) "Hs"
  let aS ← Term.exprToSyntax a
  let bS ← linSyntax acc.1 acc.2
  let cS ← linSyntax acc.1 (acc.2 + 8)
  let tmp := freshIName (used.push mid |>.push hi) "Hs"
  let (jS, rS) := (Syntax.mkNumLit (toString j), Syntax.mkNumLit (toString (k - j - 1)))
  evalTactic (← `(tactic| ihave $(mkIdent tmp):ident :=
    (slots_pick (a := $aS) (b := $bS) (c := $cS) $jS $rS rfl (by bv_omega) (by bv_omega)) $$ $(mkIdent nm):ident))
  let loP := if j == 0 then "-" else toString nm
  let hiP := if k - j - 1 == 0 then "-" else toString hi
  evalTacticStr s!"icases {tmp} with ⟨{loP}, ⟨%{← freshLocal "w"}, {mid}⟩, {hiP}⟩"
  return some mid

/-- The points-to accessed by the load/store `i`, opened (`∃`) or split out of a `slots`
block if needed. -/
def slFindPts (i : Instr) : TacticM (Option Name) := withMainContext do
  let some (rs, off, n) := i.memArg? | return none
  let (at?, o0) ← linAddr (← regVal (← slGoalRegs (← getMainGoal)) rs)
  slFindAt (at?, o0 + off) n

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
    | _, none =>
      let some h ← slFindPts i
        | throwError "sl_step: no points-to for the memory access at {pc}; use `with Hp`"
      evalTactic (← `(tactic| sl_step $hc:ident with $(mkIdent h):ident))
    | _, _ => throwError "sl_step: unknown access kind at {pc}"

/-- Case split (as `hpc`, or the given name) on the condition of a branching pc. -/
elab "sl_cases" h:(ppSpace colGt ident)? : tactic => withMainContext do
  let h := h.getD (mkIdent `hpc)
  evalTactic (← `(tactic| refresh_inst))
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

/-- `sl_slots H : slots a k`: gather the words and blocks covering `[a, a + 8k)` into `H`. -/
elab "sl_slots " h:ident " : " t:term : tactic => withMainContext do
  let e ← instantiateMVars (← Term.elabTerm t none)
  unless e.isAppOf ``slots do throwError "sl_slots: expected `slots a k`"
  let args := e.getAppArgs
  let a := args[args.size - 2]!
  let some k := (← whnfD args[args.size - 1]!).nat? <|> args[args.size - 1]!.nat?
    | throwError "sl_slots: the slot count must be a literal"
  let aS ← Term.exprToSyntax a
  if k == 0 then
    evalTactic (← `(tactic| ihave $h:ident := slots_zero (a := $aS)))
    return
  let g ← getMainGoal
  let some ig := Iris.ProofMode.parseIrisGoal? (← instantiateMVars (← g.getType)) | throwError "sl_slots: not an Iris goal"
  let la ← linAddr a
  let mut cands : Array (Nat × Nat × Name × Piece) := #[]
  for (nm, pers, ty) in irisHyps ig.hyps do
    if pers then continue
    let some pc ← classifyHyp ty | continue
    let some d ← linDiff (← linAddr pc.addr) la | continue
    let len := match pc with | .word _ n _ => if n == 8 then 1 else 0 | .block _ k => k
    if len == 0 || d % 8 != 0 || d + 8 * len > 8 * k then continue
    cands := cands.push (d / 8, len, nm, pc)
  -- Cover `[0, k)` from the left, preferring the longest piece at each position.
  let mut pos := 0
  let mut chosen : Array (Nat × Name × Piece) := #[]
  while pos < k do
    let here := cands.filter (·.1 == pos)
    let some best := here.foldl (fun b c => match b with
      | some b => if c.2.1 > b.2.1 then some c else some b | none => some c) none
      | throwError "sl_slots: nothing covers slot {pos} of {e}"
    chosen := chosen.push (best.2.1, best.2.2.1, best.2.2.2)
    pos := pos + best.2.1
  for (_, nm, pc) in chosen do
    if let .word _ _ known := pc then
      let n := mkIdent nm
      if known then evalTactic (← `(tactic| ihave $n:ident := slots_of_ptsN $$ $n:ident))
      else evalTactic (← `(tactic| ihave $n:ident := slots_of_word $$ $n:ident))
  let (c0, n0, p0) := chosen[0]!
  let acc := mkIdent n0
  let a0 ← Term.exprToSyntax p0.addr
  let mut cnt := c0
  for (c, nm, pc) in chosen.toList.drop 1 do
    let ai ← Term.exprToSyntax pc.addr
    evalTactic (← `(tactic| ihave $acc:ident :=
      (slots_cat (a := $a0) (b := $ai) $(Syntax.mkNumLit (toString cnt)) $(Syntax.mkNumLit (toString c))
        (by bv_omega)) $$ $acc:ident $(mkIdent nm):ident))
    cnt := cnt + c
  evalTactic (← `(tactic| ihave $h:ident :=
    (slots_mvk (a := $a0) (b := $aS) (k := $(Syntax.mkNumLit (toString cnt))) (k' := $(Syntax.mkNumLit (toString k)))
      (by bv_omega) rfl) $$ $acc:ident))

/-- Step through straight-line code: up to the next branch, jump or `ecall`, or a memory
access whose points-to `sl_step` cannot find. -/
elab "sl_steps " hc:ident : tactic => do
  repeat
    let g ← getMainGoal
    let some k := pcIndex? (← slGoalPc g) | return
    let .insn i := textAt k | return
    if i.isCtrl then return
    if i.accessKind != 0 then
      let s ← saveState
      let found ← (do pure (← slFindPts i).isSome) <|> pure false
      s.restore
      unless found do return
    let gs ← getGoals
    setGoals [g]
    evalTactic (← `(tactic| sl_step $hc:ident))
    let new ← getGoals
    -- Keep the WP goal first, side goals after.
    let mut wp := #[]
    let mut side := #[]
    for g' in new do
      if (← instantiateMVars (← g'.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
        wp := wp.push g'
      else side := side.push g'
    setGoals (wp.toList ++ side.toList ++ gs.drop 1)
    if wp.size != 1 then return

/-- Evaluate a closed `List (Nat × Nat)` (e.g. `frameSaves &fn`). -/
unsafe def evalSavesImpl (e : Lean.Expr) : MetaM (List (Nat × Nat)) :=
  Meta.evalExpr (List (Nat × Nat)) (mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat))) e

@[implemented_by evalSavesImpl] opaque evalSaves (e : Lean.Expr) : MetaM (List (Nat × Nat))

def savesSyntax (l : List (Nat × Nat)) : TermElabM Term := do
  let elems ← l.toArray.mapM fun (r, o) =>
    `(($(Syntax.mkNumLit (toString r)), $(Syntax.mkNumLit (toString o))))
  `(([$elems,*] : List (Nat × Nat)))

/-- The `S`, `x`, `sv` of `savedAt S x sv` (`x` is `none` for `wordsAt S sv`), with `sv` evaluated. -/
def savedAtParts (e : Lean.Expr) :
    MetaM (Lean.Expr × Option Lean.Expr × Lean.Expr × List (Nat × Nat)) := do
  -- `whnfR` unfolds abbreviations such as `giSaved x`.
  let e := (← whnfR (← instantiateMVars e).consumeMData).consumeMData
  let args := e.getAppArgs
  let sv := args[args.size - 1]!
  if sv.hasFVar || sv.hasMVar then throwError "the spill list {sv} must be closed"
  if e.isAppOf ``savedAt then
    return (args[args.size - 3]!, some args[args.size - 2]!, sv, ← evalSaves sv)
  if e.isAppOf ``wordsAt then
    return (args[args.size - 2]!, none, sv, ← evalSaves sv)
  throwError "expected `savedAt S x sv` or `wordsAt S sv`, got {e}"

/-- `sl_saved H : savedAt S x sv`: gather the spill slots of `sv` (e.g. `frameSaves &fn`,
evaluated) from the points-tos at `S + o`, each holding `x r`. -/
elab "sl_saved " h:ident " : " t:term : tactic => withMainContext do
  let e ← Term.elabTerm t none
  let (sE, some xE, svE, l) ← savedAtParts e | throwError "sl_saved: expected `savedAt S x sv`"
  let (sS, xS, svS, lS) := (← Term.exprToSyntax sE, ← Term.exprToSyntax xE, ← Term.exprToSyntax svE, ← savesSyntax l)
  let g ← getMainGoal
  let some ig := Iris.ProofMode.parseIrisGoal? (← instantiateMVars (← g.getType)) | throwError "sl_saved: not an Iris goal"
  let hyps := irisHyps ig.hyps
  let acc := mkIdent (freshIName (hyps.map (·.1)) "Hsv")
  evalTactic (← `(tactic| ihave $acc:ident := savedAt_nil (S := $sS) (x := $xS)))
  let lS0 ← linAddr sE
  for (r, o) in l.reverse do
    let mut found := none
    for (nm, pers, ty) in hyps do
      if pers then continue
      let some (.word a 8 true) ← classifyHyp ty | continue
      if (← linDiff (← linAddr a) (lS0.1, lS0.2 + o)) == some 0 then found := some nm; break
    let some nm := found | throwError "sl_saved: no points-to at {sE} + {o} (for x{r})"
    evalTactic (← `(tactic| ihave $acc:ident :=
      (savedAt_intro (S := $sS) (x := $xS) (r := $(Syntax.mkNumLit (toString r))) (o := $(Syntax.mkNumLit (toString o)))
        (by bv_omega) (by first | rfl | (simp only [updX]; done) | assumption | exact (Eq.symm ‹_›) | simp_all)) $$ $(mkIdent nm):ident $acc:ident))
  evalTactic (← `(tactic| ihave $h:ident := (savedAt_congr (sv := $lS) (sv' := $svS) (by decide)) $$ $acc:ident))

/-- `sl_unsave H` with `H : savedAt S x sv`: split it into points-tos `H_r`
(for the register `r` spilled there). -/
elab "sl_unsave " h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let some ig := Iris.ProofMode.parseIrisGoal? (← instantiateMVars (← g.getType)) | throwError "sl_unsave: not an Iris goal"
  let some (_, _, ty) := (irisHyps ig.hyps).find? (·.1 == h.getId) | throwError "sl_unsave: no hypothesis {h}"
  let (_, xE?, svE, l) ← savedAtParts ty
  let (svS, lS) := (← Term.exprToSyntax svE, ← savesSyntax l)
  if xE?.isSome then
    evalTactic (← `(tactic| ihave $h:ident := (savedAt_congr (sv := $svS) (sv' := $lS) (by decide)) $$ $h:ident))
  else
    evalTactic (← `(tactic| ihave $h:ident := (wordsAt_congr (sv := $svS) (sv' := $lS) (by decide)) $$ $h:ident))
  for (r, _) in l do
    if xE?.isSome then
      evalTactic (← `(tactic| ihave $h:ident := savedAt_cons.1 $$ $h:ident))
    else
      evalTactic (← `(tactic| ihave $h:ident := wordsAt_cons.1 $$ $h:ident))
    evalTacticStr s!"icases {h.getId} with ⟨{h.getId}_{r}, {h.getId}⟩"
  evalTacticStr s!"iclear {h.getId}"

/-- `sl_words H : wordsAt S sv`: gather the slots of `sv` (any contents) from the points-tos and
`slots` blocks at `S + o`. -/
elab "sl_words " h:ident " : " t:term : tactic => withMainContext do
  let e ← Term.elabTerm t none
  let (sE, none, svE, l) ← savedAtParts e | throwError "sl_words: expected `wordsAt S sv`"
  let (sS, svS, lS) := (← Term.exprToSyntax sE, ← Term.exprToSyntax svE, ← savesSyntax l)
  let some ig := Iris.ProofMode.parseIrisGoal? (← instantiateMVars (← (← getMainGoal).getType))
    | throwError "sl_words: not an Iris goal"
  let acc := mkIdent (freshIName ((irisHyps ig.hyps).map (·.1)) "Hwd")
  evalTactic (← `(tactic| ihave $acc:ident := wordsAt_nil (S := $sS)))
  let lS0 ← linAddr sE
  for (r, o) in l.reverse do
    let some nm ← slFindAt (lS0.1, lS0.2 + o) 8 | throwError "sl_words: nothing at {sE} + {o} (for x{r})"
    evalTactic (← `(tactic| ihave $acc:ident :=
      (wordsAt_intro (S := $sS) (r := $(Syntax.mkNumLit (toString r))) (o := $(Syntax.mkNumLit (toString o)))
        (by bv_omega)) $$ $(mkIdent nm):ident $acc:ident))
  evalTactic (← `(tactic| ihave $h:ident := (wordsAt_congr (sv := $lS) (sv' := $svS) (by decide)) $$ $acc:ident))

end SafeJIT.Sep
