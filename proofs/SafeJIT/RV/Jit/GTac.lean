import SafeJIT.RV.Jit.GenW

/-! # Tracking register facts through a generator body

* `rinit y` starts tracking at the entry register file `y`: `hclT : Clobbers y y []`.
* `rcarry h`, for `h : E = z` (from `sl_regs z h`, `E` an `updX` chain over `y`) or
  `h : Clobbers y z rs` (after a call), moves every fact `hk : y k = v` (numeral `k`) to `z`
  (keeping its name, or naming it `rk` for a freshly written register), the generator context
  `hc : GC e y` to `hc : GC e z`, and the tracker `hclT : Clobbers y₀ y L` to
  `hclT : Clobbers y₀ z L'`.
* `rret` proves `Clobbers y₀ z callerSaved` from the tracker and the facts at a return. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Lean Meta Elab Tactic

open Lean Elab Tactic Meta in
elab "sl_pc_notin " ns:num* : tactic => do
  let pc ← SafeJIT.Sep.slGoalPc (← Lean.Elab.Tactic.getMainGoal)
  if ns.any (·.getNat = pc) then throwError "sl_pc_notin: pc {pc}"


theorem clob_refl (x : Nat → BitVec 64) : Clobbers x x [] := fun _ _ => rfl

theorem clob_close {x z : Nat → BitVec 64} {L rs : List Nat} (h : Clobbers x z L)
    (hf : ∀ j ∈ L, j ∉ rs → z j = x j) : Clobbers x z rs := fun j hj => by
  by_cases e : j ∈ L
  · exact hf j e hj
  · exact h j e

/-- The numerals of a list literal (unfolding definitions such as `callerSaved`). -/
partial def natList? (e : Lean.Expr) : MetaM (Option (List Nat)) := do
  let e ← whnf e
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    let some k := (← instantiateMVars (e.getArg! 1)).nat? | do
      let some k ← evalNat? (e.getArg! 1) | return none
      return (← natList? (e.getArg! 2)).map (k :: ·)
    return (← natList? (e.getArg! 2)).map (k :: ·)
  return none
where evalNat? (e : Lean.Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  return e.rawNatLit?

/-- Peel an `updX` chain: base and written registers. -/
partial def updXChain (e : Lean.Expr) : Lean.Expr × List Nat :=
  if e.isAppOfArity ``updX 3 then
    let (b, ws) := updXChain (e.getArg! 0)
    (b, match (e.getArg! 1).nat? with | some k => k :: ws | none => ws)
  else (e, [])

/-- `f k = v` with `f` a free variable and `k` a numeral. -/
def regFact? (t : Lean.Expr) : Option (Lean.Expr × Nat) := do
  let (_, l, _) ← t.eq?
  guard l.isApp
  guard l.appFn!.isFVar
  let k ← l.appArg!.nat?
  return (l.appFn!, k)

def mkNatListStx (l : List Nat) : TermElabM Term := do
  let xs : Array Term := l.toArray.map fun k => quote k
  `([$xs,*])

/-- All register facts of the local context, as simp lemmas. -/
def regFactLemmas (excl : List FVarId := []) : TacticM (Array (TSyntax `Lean.Parser.Tactic.simpLemma)) :=
  withMainContext do
  let mut hs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || excl.contains d.fvarId then continue
    if (regFact? (← instantiateMVars d.type)).isSome then
      let t ← Term.exprToSyntax (mkFVar d.fvarId)
      hs := hs.push (← `(Lean.Parser.Tactic.simpLemma| $t:term))
  return hs

/-- `rfacts`: rewrite with every register fact. -/
elab "rfacts" : tactic => do
  let hs ← regFactLemmas
  unless hs.isEmpty do evalTactic (← `(tactic| simp only [$hs,*]))

elab "rinit " y:ident : tactic => do
  evalTactic (← `(tactic| have $(mkIdent `hclT) := clob_refl $y))

elab "rcarry " h:ident : tactic => withMainContext do
  let hd ← getLocalDeclFromUserName h.getId
  let ty ← instantiateMVars hd.type
  let (y, z, eqForm, ws) ← do
    if let some (_, lhs, z) := ty.eq? then
      let (y, ws) := updXChain lhs
      pure (y, z, true, ws.eraseDups)
    else if ty.isAppOfArity ``Clobbers 3 then
      let some rs ← natList? (ty.getArg! 2) | throwError "rcarry: registers not a literal list"
      pure (ty.getArg! 0, ty.getArg! 1, false, rs)
    else throwError "rcarry: expected `E = z` or `Clobbers y z rs`"
  let yS ← Term.exprToSyntax y
  let zS ← Term.exprToSyntax z
  -- facts from `GC e y`
  let mut gcName : Option Name := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``GC 2 && t.getArg! 1 == y then gcName := some d.userName
  -- the facts about `y`
  let mut facts : Array (Nat × Name) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (f, k) := regFact? (← instantiateMVars d.type) then
      if f == y && !facts.any (·.1 == k) then facts := facts.push (k, d.userName)
  if let some hc := gcName then
    for (k, fld) in [(0, `r0), (3, `r3), (10, `r10)] do
      unless facts.any (·.1 == k) do
        let n := Name.mkSimple s!"r{k}"
        let hcS := mkIdent hc
        let fS := mkIdent fld
        let kS : Term := quote k
        evalTactic (← `(tactic| have $(mkIdent n) : $yS $kS = _ := ($hcS).$fS:ident))
        facts := facts.push (k, n)
  let mut ks := facts.map (·.1)
  if eqForm then
    for k in ws do unless ks.contains k || k == 0 do ks := ks.push k
  -- new facts under temporary names
  let mut news : Array (Nat × Name) := #[]
  for k in ks do
    let tmp := Name.mkSimple s!"rc_tmp{k}"
    let kS : Term := quote k
    if eqForm then
      evalTactic (← `(tactic| have $(mkIdent tmp) : $zS $kS = _ := (congrFun $h $kS).symm))
      evalTactic (← `(tactic| sl_simp_regs at $(mkIdent tmp):ident))
      news := news.push (k, tmp)
    else
      if ws.contains k then continue
      let some (_, fn) := facts.find? (·.1 == k) | continue
      evalTactic (← `(tactic| have $(mkIdent tmp) := ($h $kS (by decide)).trans $(mkIdent fn)))
      news := news.push (k, tmp)
  if eqForm then
    let excl ← withMainContext do
      news.toList.mapM fun (_, n) => return (← getLocalDeclFromUserName n).fvarId
    let hs ← regFactLemmas excl
    unless hs.isEmpty do
      for (_, n) in news do
        evalTactic (← `(tactic| try simp only [$hs,*] at $(mkIdent n):ident))
        evalTactic (← `(tactic| sl_simp_regs at $(mkIdent n):ident))
  -- the tracker
  withMainContext do
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName != `hclT then continue
      let t ← instantiateMVars d.type
      unless t.isAppOfArity ``Clobbers 3 && t.getArg! 1 == y do continue
      let some L ← natList? (t.getArg! 2) | continue
      let L' := L ++ (ws.filter fun k => !L.contains k)
      let L'S ← mkNatListStx L'
      let T := mkIdent `hclT
      if eqForm then
        evalTactic (← `(tactic| have $T : Clobbers _ $zS $L'S :=
          Clobbers.trans (Clobbers.mono $T (by decide)) (by
            rw [← $h]; repeat (first | exact fun _ _ => rfl | refine clob_upd ?_ (by decide)))))
      else
        evalTactic (← `(tactic| have $T : Clobbers _ $zS $L'S :=
          Clobbers.trans (Clobbers.mono $T (by decide)) (Clobbers.mono $h (by decide))))
      break
  -- in a call's continuation, the old register file still shows in the goal
  unless eqForm do
    for (_, fn) in facts do
      evalTactic (← `(tactic| try rw [$(mkIdent fn):ident]))
    evalTactic (← `(tactic| try simp only [BitVec.reduceAnd]))
  -- rename
  for (k, tmp) in news do
    let n := match facts.find? (·.1 == k) with | some (_, n) => n | none => Name.mkSimple s!"r{k}"
    evalTactic (← `(tactic| have $(mkIdent n) := $(mkIdent tmp); clear $(mkIdent tmp)))
  if let some hc := gcName then
    let hcS := mkIdent hc
    evalTactic (← `(tactic| try have $hcS : GC _ $zS := ⟨by assumption, by assumption,
      by first | assumption | (have := ($hcS).sp; rfacts; bv_omega) | (rfacts; bv_omega), by assumption⟩))

set_option hygiene false in
/-- `Clobbers y₀ z callerSaved` at a return. -/
macro "rret" : tactic => `(tactic| (
  apply clob_close hclT
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, _root_.and_true]
  and_intros
  all_goals first
    | exact fun hn => absurd (by decide) hn
    | (intro _; rfacts; done)
    | (intro _; rfacts; bv_omega)))

end SafeJIT.Jit
