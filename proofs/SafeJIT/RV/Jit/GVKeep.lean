import SafeJIT.RV.Jit.GInsn
import SafeJIT.RV.Jit.VKeepBV

/-! `virt_keep` against the model. -/

set_option linter.unusedSimpArgs false

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The four jump tables of `virt_keep` at `4001a688`. -/
def vkT (k : Nat) : BitVec 32 :=
  [&virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x214#32, &virt_keep+0x214#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x1ec#32, &virt_keep+0x1ec#32, &virt_keep+0x1ec#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x284#32, &virt_keep+0x114#32, &virt_keep+0x214#32, &virt_keep+0x214#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x174#32, &virt_keep+0x114#32, &virt_keep+0x20c#32, &virt_keep+0x20c#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x1e4#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x29c#32, &virt_keep+0x114#32, &virt_keep+0x25c#32, &virt_keep+0x25c#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32, &virt_keep+0x114#32].getD k 0

theorem vkT_img : (postText.drop 9864).take (tblB vkT 177).length = tblB vkT 177 := by
  decide +kernel

/-- The targets of the jump tables by the opcode. -/
def vkC (o : BitVec 8) (a b c : BitVec 64) : BitVec 64 :=
  if o ≤ 7#8 then &virt_keep+0x1e4#64 else if o ≤ 32#8 then a else if o = 34#8 ∨ o = 35#8 then b
  else if 39#8 ≤ o ∧ o ≤ 41#8 then c else if o ≤ 41#8 then &virt_keep+0x114#64 else &virt_keep+0x1e4#64

theorem vkT_1 : ∀ o : BitVec 8, o < 45#8 → @BitVec.signExtend (8 * 4) 64 (vkT o.toNat) &&& 18446744073709551614#64 =
    vkC o &virt_keep+0x114#64 &virt_keep+0x214#64 &virt_keep+0x1ec#64 := by decide

def vkD (o : BitVec 8) (a b : BitVec 64) : BitVec 64 :=
  if o ≤ 7#8 then &virt_keep+0x1e4#64 else if o ≤ 32#8 then a else if o = 34#8 ∨ o = 35#8 then b
  else &virt_keep+0x114#64

theorem vkT_2 : ∀ o : BitVec 8, o < 45#8 → @BitVec.signExtend (8 * 4) 64 (vkT (42 + o.toNat)) &&& 18446744073709551614#64 =
    vkD o &virt_keep+0x284#64 &virt_keep+0x214#64 := by decide

theorem vkT_3 : ∀ o : BitVec 8, o < 45#8 → @BitVec.signExtend (8 * 4) 64 (vkT (87 + o.toNat)) &&& 18446744073709551614#64 =
    vkD o &virt_keep+0x174#64 &virt_keep+0x20c#64 := by decide

theorem vkT_4 : ∀ o : BitVec 8, o < 45#8 → @BitVec.signExtend (8 * 4) 64 (vkT (132 + o.toNat)) &&& 18446744073709551614#64 =
    vkD o &virt_keep+0x29c#64 &virt_keep+0x25c#64 := by decide

theorem shr_mod64 (c v : BitVec 64) : c >>> (v.toNat % 64) = c >>> (v &&& 63#64) := by
  rw [BitVec.ushiftRight_eq']; congr 1
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  exact (Nat.and_two_pow_sub_one_eq_mod v.toNat 6).symm

section
variable [G : EngineGS]

open Lean Meta Elab Tactic in
/-- Clear the hypotheses about register files and memories (keeping `bv_decide`'s context small). -/
elab "vk_clean" : tactic => withMainContext do
  let lctx ← getLCtx
  let mut rf : Array FVarId := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isConstOf ``AMem || (t.isArrow && t.bindingDomain!.isConstOf ``Nat &&
        t.bindingBody!.isAppOfArity ``BitVec 1) then rf := rf.push d.fvarId
  let mut cl : Array FVarId := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.hasAnyFVar (rf.contains ·) then cl := cl.push d.fvarId
  replaceMainGoal [← (← getMainGoal).tryClearMany cl]

open Lean Meta Elab Tactic in
/-- Rewrite `h` (or the goal) with the register facts. -/
elab "vk_rf" h:(ident)? : tactic => do
  let hs ← SafeJIT.Jit.regFactLemmas
  if hs.isEmpty then return
  match h with
  | some h => evalTactic (← `(tactic| simp only [$hs,*] at $h:ident))
  | none => evalTactic (← `(tactic| simp only [$hs,*]))

open Lean Meta Elab Tactic in
/-- `bv_decide`, its proof checked as a separate auxiliary lemma (the kernel overflows on it
inside the deep proof term). -/
elab "vk_aux" tac:tacticSeq : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let m ← mkFreshExprSyntheticOpaqueMVar t
  let gs ← Tactic.run m.mvarId! (evalTactic tac)
  unless gs.isEmpty do throwError "vk_bvd: goals left"
  let v ← instantiateMVars m
  -- close over the used fvars (and those their types mention); `mkAuxTheorem` overflows here
  let lctx ← getLCtx
  let mut used : Std.HashSet FVarId := {}
  for d in lctx do
    if !d.isImplementationDetail && (v.containsFVar d.fvarId || t.containsFVar d.fvarId) then
      used := used.insert d.fvarId
  let mut changed := true
  while changed do
    changed := false
    for d in lctx do
      if used.contains d.fvarId then
        for d2 in lctx do
          if !used.contains d2.fvarId && d.type.containsFVar d2.fvarId then
            used := used.insert d2.fvarId; changed := true
  let fvs := lctx.foldl (init := #[]) fun acc d =>
    if used.contains d.fvarId then acc.push d.toExpr else acc
  let nm ← mkAuxDeclName `vk_bvd_aux
  let ty ← mkForallFVars fvs t
  let val ← mkLambdaFVars fvs v
  addDecl (.thmDecl { name := nm, levelParams := [], type := ty, value := val })
  g.assign (mkAppN (.const nm []) fvs)
  replaceMainGoal []

macro "vk_bvd" : tactic => `(tactic| vk_aux bv_decide)

/-- Prune an infeasible branch. -/
macro "vk_prune" : tactic => `(tactic| (exfalso; vk_clean; vk_bvd))

open Lean Meta Elab Tactic in
/-- One step of `virt_keep`: a branch (pruned), a jump-table target, or an instruction. -/
elab "vk_step" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``Iris.ProofMode.Entails' 4 do throwError "vk_step: not an Iris goal"
  let pc ← SafeJIT.Sep.slGoalPcExpr g
  let hc := mkIdent `Hc
  if pc.isAppOfArity ``ite 5 then
    evalTactic (← `(tactic| sl_cases c))
    let gs ← getGoals
    let mut keep := #[]
    for g in gs do
      setGoals [g]
      evalTactic (← `(tactic| try sl_simp at c))
      if (← getGoals).isEmpty then continue
      evalTactic (← `(tactic| try vk_rf c))
      if (← getGoals).isEmpty then continue
      let g ← getMainGoal
      let s ← saveState
      try evalTactic (← `(tactic| vk_prune))
      catch _ => s.restore; keep := keep.push g
    setGoals keep.toList
    return
  if (pc.find? (·.isConstOf ``vkT)).isSome then
    let ho := mkIdent `ho
    try evalTactic (← `(tactic| (first | rw [vkT_1 _ $ho] | rw [vkT_2 _ $ho] | rw [vkT_3 _ $ho] | rw [vkT_4 _ $ho]); (try unfold vkC); (try unfold vkD)))
    catch ex => logInfo m!"vkT fail {ex.toMessageData} {← withOptions (fun o => o.setBool `pp.explicit true) (Lean.Meta.ppExpr pc)}"; throw ex
    return
  let some ⟨_, v⟩ ← getBitVecValue? pc | throwError "vk_step: leaf"
  let gs ← getGoals
  setGoals [g]
  let tbl : List (Nat × Name) := [(0x4000fe64, `Hj), (0x4000fe8c, `Hfbp), (0x4000fe94, `Hb),
    (0x4000fe9c, `Hfbp), (0x4000fea0, `Hcp), (0x4000fea8, `Hb), (0x4000feb8, `Ho), (0x4000fef8, `Ht1),
    (0x4000ff5c, `Ht2), (0x4000ffa4, `Ht3), (0x4000fffc, `Hob), (0x40010000, `Hlen), (0x40010024, `Hnb),
    (0x40010030, `Htp), (0x4001003c, `Htb), (0x40010074, `Hps), (0x40010084, `Hsb), (0x400100dc, `Ht4)]
  match tbl.lookup v.toNat with
  | some h => evalTactic (← `(tactic| sl_step $hc with $(mkIdent h):ident))
  | none => evalTactic (← `(tactic| sl_step $hc))
  let new ← getGoals
  let mut wp := #[]
  let mut side := #[]
  for g' in new do
    if (← instantiateMVars (← g'.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
      wp := wp.push g'
    else
      setGoals [g']
      evalTactic (← `(tactic| try vk_aux (first | bv_omega | ((try sl_simp); bv_decide))))
      side := side ++ (← getGoals)
  if h : wp.size = 1 then
    setGoals [wp[0]]
    let t := (← instantiateMVars (← wp[0].getType)).consumeMData
    if let some run := t.appArg!.find? (·.isAppOfArity ``AExpr.run 1) then
      let r ← whnfR run.appArg!
      if r.isAppOfArity ``ARegs.mk 3 && (updXChain (r.getArg! 1)).2.length ≥ 8 then
        evalTactic (← `(tactic| sl_regs $(mkIdent `z) $(mkIdent `hz)))
        evalTactic (← `(tactic| rcarry $(mkIdent `hz)))
        evalTactic (← `(tactic| clear $(mkIdent `hz)))
    setGoals ((← getGoals) ++ side.toList ++ gs.drop 1)
  else
    setGoals (wp.toList ++ side.toList ++ gs.drop 1)

open Lean Meta Elab Tactic in
elab "vk_show" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``Iris.ProofMode.Entails' 4 then
    logInfo m!"pc: {← SafeJIT.Sep.slGoalPcExpr g}"
  else logInfo m!"side: {t}"

open Lean Meta Elab Tactic in
elab "vk_rapc" : tactic => withMainContext do
  let pc ← SafeJIT.Sep.slGoalPcExpr (← getMainGoal)
  let some a := (pc.find? fun e => e.isApp && (e.appArg!.nat? == some 1 || e.appArg!.rawNatLit? == some 1)) | throwError "vk_rapc: {pc}"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Eq 3 && t.appFn!.appArg! == a then
      evalTactic (← `(tactic| rw [$(mkIdent d.userName):ident]))
      return
  throwError "vk_rapc: no fact for {a}"

set_option hygiene false in
macro "vk_leaf" : tactic => `(tactic| (
  vk_rapc
  sl_regs z hz
  rcarry hz
  clear hz
  iapply K $$ Hj Hb Hps Hsb
  ipureintro
  refine ⟨by rret, ?_⟩
  (vk_rf)
  vk_clean
  try simp only [shr_mod64, shr_mod8] at *
  unfold vkBV stratBV cfBV; vk_bvd))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem vk_bin {x f : Nat → BitVec 64} {Φ : Byte → IP} {ra j P D fp fbp cp tp ps : Addr}
    {o b sb nb tb : BitVec 8} {ob L : BitVec 32} {lt hasS hasN : Bool} {dj db : DFrac} {pm : Perm}
    (hpm : pm.r = true) (hx0 : x 0 = 0) (h1 : x 1 = ra) (h10 : x 10 = j) (h11 : x 11 = P) (h13 : x 13 = D) (hj8 : j.toNat % 8 = 0) (hfp8 : fp.toNat % 8 = 0) (h12 : x 12 = BitVec.setWidth 64 o) (ho : o < 45#8) (hP : P < 268435456#64)
    (hL : L < 268435456#32) (hlt : lt = (P + 1#64).ult (L.setWidth 64))
    (hob : 8#8 ≤ o → o ≤ 26#8 → ob = 0#32)
    (hS : o = 34#8 ∨ o = 35#8 → hasS = true) (hN : lt = true → hasN = true) :
    ⊢ textCode -∗ □ (ptsN (fp + 80#64) .discard rwPerm 8 fbp ∗ ptsN (fp + 32#64) .discard rwPerm 8 cp ∗
        ptsN (fp + 40#64) .discard rwPerm 4 L ∗ (cp + P) ↦ₘ{.discard} ⟨rwPerm, o⟩ ∗
        ptsN (&op_operand_bytes#64 + 4#64 * BitVec.setWidth 64 o) .discard pm 4 ob ∗
        ptsN (0x4001a688#64 + 4#64 * BitVec.setWidth 64 o) .discard pm 4 (vkT o.toNat) ∗
        ptsN (0x4001a730#64 + 4#64 * BitVec.setWidth 64 o) .discard pm 4 (vkT (42 + o.toNat)) ∗
        ptsN (0x4001a7e4#64 + 4#64 * BitVec.setWidth 64 o) .discard pm 4 (vkT (87 + o.toNat)) ∗
        ptsN (0x4001a898#64 + 4#64 * BitVec.setWidth 64 o) .discard pm 4 (vkT (132 + o.toNat))) -∗
      □ (if hasN then (cp + P + 1#64) ↦ₘ{.discard} ⟨rwPerm, nb⟩ ∗ ptsN (fp + 72#64) .discard rwPerm 8 tp ∗
        (tp + P + 1#64) ↦ₘ{.discard} ⟨rwPerm, tb⟩ else emp) -∗
      ptsN j dj rwPerm 8 fp -∗ (fbp + P) ↦ₘ{db} ⟨rwPerm, b⟩ -∗
      (if hasS then ptsN (j + 320#64) (.own 1) rwPerm 8 ps else emp) -∗
      (if hasS then (ps + D - 1#64) ↦ₘ{.own 1} ⟨rwPerm, sb⟩ else emp) -∗
      (ptsN j dj rwPerm 8 fp -∗ (fbp + P) ↦ₘ{db} ⟨rwPerm, b⟩ -∗
        (if hasS then ptsN (j + 320#64) (.own 1) rwPerm 8 ps else emp) -∗
        (if hasS then (ps + D - 1#64) ↦ₘ{.own 1} ⟨rwPerm, sb⟩ else emp) -∗
        ∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = vkBV o b sb nb tb lt (D)⌝ -∗
        WP (AExpr.run ⟨ra &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&virt_keep#64, x, f⟩) {{ Φ }} := by
  cases hasS <;> cases hasN <;> simp only [Bool.false_eq_true, ↓reduceIte, imp_false] at hS hN ⊢
  · iintro #Hc #⟨Hfbp, Hcp, Hlen, Ho, Hob, Ht1, Ht2, Ht3, Ht4⟩ #- Hj Hb Hps Hsb K
    rinit x
    repeat' vk_step
    all_goals vk_leaf
  · iintro #Hc #⟨Hfbp, Hcp, Hlen, Ho, Hob, Ht1, Ht2, Ht3, Ht4⟩ #⟨Hnb, Htp, Htb⟩ Hj Hb Hps Hsb K
    rinit x
    repeat' vk_step
    all_goals vk_leaf
  · iintro #Hc #⟨Hfbp, Hcp, Hlen, Ho, Hob, Ht1, Ht2, Ht3, Ht4⟩ #- Hj Hb Hps Hsb K
    rinit x
    repeat' vk_step
    all_goals vk_leaf
  · iintro #Hc #⟨Hfbp, Hcp, Hlen, Ho, Hob, Ht1, Ht2, Ht3, Ht4⟩ #⟨Hnb, Htp, Htb⟩ Hj Hb Hps Hsb K
    rinit x
    repeat' vk_step
    all_goals vk_leaf


variable [GDeps]

omit [GDeps] in
theorem vk_lt (pc len : Nat) (h : len < 2 ^ 28) (hp : pc < 2 ^ 28) :
    decide (pc + 1 < len) = (BitVec.ofNat 64 pc + 1#64).ult (BitVec.setWidth 64 (BitVec.ofNat 32 len)) := by
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  congr 1
  apply propext
  rw [Nat.mod_eq_of_lt (a := pc) (by omega), Nat.mod_eq_of_lt (a := len) (by omega),
    Nat.mod_eq_of_lt (a := len) (by omega), Nat.mod_eq_of_lt (by omega)]

omit [GDeps] in
/-- `stype[d - 1]` if `1 ≤ d`. -/
theorem vk_S (j : Addr) {st : List Nat} {ss : List Int} {lt : List Nat} (d : Nat) (hd : d ≤ st.length)
    (hd62 : d < 2 ^ 62) :
    jTypes j st ss lt ⊢ ∃ ps : Addr, ⌜1 ≤ d → st.getD (d - 1) 0 < 256⌝ ∗
      (if decide (1 ≤ d) then ptsN (j + 320#64) (.own 1) rwPerm 8 ps else emp) ∗
      (if decide (1 ≤ d) then (ps + BitVec.ofNat 64 d - 1#64) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD (d - 1) 0)⟩
        else emp) ∗
      ((if decide (1 ≤ d) then ptsN (j + 320#64) (.own 1) rwPerm 8 ps else emp) -∗
       (if decide (1 ≤ d) then (ps + BitVec.ofNat 64 d - 1#64) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (st.getD (d - 1) 0)⟩
        else emp) -∗ jTypes j st ss lt) := by
  by_cases h : 1 ≤ d
  · have ha : ∀ ps : Addr, ps + BitVec.ofNat 64 d - 1#64 = ps + BitVec.ofNat 64 (d - 1) := by
      intro ps; bv_omega
    simp only [h, decide_true, ↓reduceIte, ha, forall_const]
    iintro HT
    ihave ⟨%ps, %h256, Hps, Hk, Hcl⟩ := ty_read j (d - 1) (by omega) $$ HT
    iexists ps
    isplitr; · ipureintro; exact h256
    iframe Hps Hk Hcl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, false_implies]
    iintro HT
    iexists 0#64
    isplitr; · ipureintro; trivial
    isplitr; · iempintro
    isplitr; · iempintro
    iintro - -; iexact HT

/-- The next opcode and its target flag, if `pc + 1` is in the code. -/
theorem vk_N {e : GEnv} (pc : Nat) :
    □ gRo e ⊢ □ (if decide (pc + 1 < e.fi.fc.len) then
      (e.fi.codeP + BitVec.ofNat 64 pc + 1#64) ↦ₘ{.discard} ⟨rwPerm, e.fi.fc.code.getD (pc + 1) 0⟩ ∗
      ptsN (e.fp + 72#64) .discard rwPerm 8 e.fi.tgtP ∗
      (e.fi.tgtP + BitVec.ofNat 64 pc + 1#64) ↦ₘ{.discard} ⟨rwPerm, e.fi.tgts.getD (pc + 1) 0⟩ else emp) := by
  by_cases h : pc + 1 < e.fi.fc.len
  · simp only [h, decide_true, ↓reduceIte]
    have ha : ∀ a : Addr, a + BitVec.ofNat 64 pc + 1#64 = a + BitVec.ofNat 64 (pc + 1) := by
      intro a; bv_omega
    simp only [ha]
    iintro #Hfi
    ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
    ihave #⟨Htp, Htg⟩ := gRo_tgts $$ Hfi
    ihave %hro := gRo_pure $$ Hfi
    ihave ⟨#Hn, -⟩ := bytesQ_read _ (pc + 1) e.fi.codeP (by unfold FnCode.len at h; omega) $$ Hcb
    ihave ⟨#Ht, -⟩ := bytesQ_read _ (pc + 1) e.fi.tgtP (by omega) $$ Htg
    imodintro
    iframe Hn Htp Ht
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    iintro -; imodintro; iempintro


omit [GDeps] in
theorem oab_bin : ∀ o : BitVec 8, 8#8 ≤ o → o ≤ 26#8 → oabT o.toNat = 0#32 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem w_vkeep {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {pc op d : Nat}
    (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 pc) (h12 : y 12 = BitVec.ofNat 64 op)
    (h13 : y 13 = BitVec.ofNat 64 d) (hop : e.fi.fc.byte pc = op) (hpc : pc < e.fi.fc.len)
    (hlen : e.fi.fc.len < 2 ^ 28) (hop45 : op < 45) (hjif : op = 34 ∨ op = 35 → 1 ≤ d)
    (hd : d ≤ s.stype.length) (hd62 : d < 2 ^ 62) (hti : e.i.tgts = e.fi.tgts) :
    ⊢ GSpec e Φ n &virt_keep#64 y f s (virtKeep pc op (d : Int)) (fun k v => v = BitVec.ofInt 64 k) := by
  unfold GSpec gP
  rw [exec_virtKeep]
  iintro #⟨Hc, HR, HΦ, #Hfi⟩ HW K
  ihave #⟨Hcp, Hcb⟩ := gRo_code $$ Hfi
  ihave #Hfb := gRo_fb $$ Hfi
  ihave #Hlen := gRo_len $$ Hfi
  ihave %hro := gRo_pure $$ Hfi
  ihave HI := gRo_img $$ Hfi
  ihave #HN := vk_N pc $$ Hfi
  generalize ho : e.fi.fc.code.getD pc 0 = o
  have hoo : o.toNat = op := by rw [← ho, ← hop]; rfl
  have ho45 : o < 45#8 := by bv_omega
  ihave HT := roImg_bytes (pm := e.pm) 6864 _ oabT_img (by decide) $$ HI
  ihave ⟨#Hob, -⟩ := tbl_rd _ 45 o.toNat (by omega) (&_etext#64 + BitVec.ofNat 64 6864)
    (&op_operand_bytes#64 + 4#64 * BitVec.setWidth 64 o) (by bv_omega) $$ HT
  ihave HV := roImg_bytes (pm := e.pm) 9864 _ vkT_img (by decide) $$ HI
  ihave ⟨#Ht1, -⟩ := tbl_rd _ 177 o.toNat (by omega) (&_etext#64 + BitVec.ofNat 64 9864)
    (0x4001a688#64 + 4#64 * BitVec.setWidth 64 o) (by bv_omega) $$ HV
  ihave ⟨#Ht2, -⟩ := tbl_rd _ 177 (42 + o.toNat) (by omega) (&_etext#64 + BitVec.ofNat 64 9864)
    (0x4001a730#64 + 4#64 * BitVec.setWidth 64 o) (by bv_omega) $$ HV
  ihave ⟨#Ht3, -⟩ := tbl_rd _ 177 (87 + o.toNat) (by omega) (&_etext#64 + BitVec.ofNat 64 9864)
    (0x4001a7e4#64 + 4#64 * BitVec.setWidth 64 o) (by bv_omega) $$ HV
  ihave ⟨#Ht4, -⟩ := tbl_rd _ 177 (132 + o.toNat) (by omega) (&_etext#64 + BitVec.ofNat 64 9864)
    (0x4001a898#64 + 4#64 * BitVec.setWidth 64 o) (by bv_omega) $$ HV
  ihave ⟨#Ho, -⟩ := bytesQ_read _ pc e.fi.codeP (by unfold FnCode.len at hpc; omega) $$ Hcb
  rw [ho]
  ihave ⟨Hs, HG⟩ := gW_open $$ HW
  unfold gR jCore
  icases HG with ⟨Hos, HS, He, HA, ⟨HJ, HFl, HGd, HT, HV⟩, HF, HX, HM, HD, HB, %hTL⟩
  have hfbl := e.hfbl
  ihave ⟨Hb, Wb⟩ := bytesQ_read _ pc e.fbp (by omega) $$ HB
  ihave ⟨%ps, %h256, Hps, Hsb, Wt⟩ := vk_S e.j d hd hd62 $$ HT
  rw [← e.hfb] at *
  have hb := vk_bin (x := y) (f := f) (Φ := Φ) (ra := y 1) (j := e.j) (P := BitVec.ofNat 64 pc)
    (D := BitVec.ofNat 64 d) (fp := e.fp) (fbp := e.fbp) (cp := e.fi.codeP) (tp := e.fi.tgtP) (ps := ps)
    (o := o) (b := e.i.fb.getD pc 0) (sb := BitVec.ofNat 8 (s.stype.getD (d - 1) 0))
    (nb := e.fi.fc.code.getD (pc + 1) 0) (tb := e.fi.tgts.getD (pc + 1) 0) (ob := oabT o.toNat)
    (L := BitVec.ofNat 32 e.fi.fc.len) (lt := decide (pc + 1 < e.fi.fc.len)) (hasS := decide (1 ≤ d))
    (hasN := decide (pc + 1 < e.fi.fc.len)) (dj := .own 1) (db := .own 1) (pm := e.pm)
    e.hpm hc.r0 rfl hc.r10 h11 h13 e.hj e.hfp (by rw [h12, ← hoo]; bv_omega) ho45 (by bv_omega)
    (by simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega) (vk_lt pc _ hlen (by omega))
    (oab_bin o) (fun h => by simp only [decide_eq_true_eq]; apply hjif; bv_omega) id
  iapply hb $$ Hc [] HN HX Hb Hps Hsb
  · isplitr; · iexact Hfb
    isplitr; · iexact Hcp
    isplitr; · iexact Hlen
    isplitr; · iexact Ho
    iframe Hob Ht1 Ht2 Ht3 Ht4
  iintro HX Hb Hps Hsb %y' %⟨hcl, hv⟩
  ihave HT := Wt $$ Hps Hsb
  ihave HB := Wb $$ Hb
  iapply K
  · ipureintro
    refine ⟨hcl, ?_⟩
    dsimp only
    rw [hv, vk_bv e.i s pc op d o (e.i.fb.getD pc 0) _ (by rw [e.hfc, ← ho]; rfl) rfl hoo.symm hop45
      (fun h => h256 (hjif h)) hd62 (by rw [e.hfc]), ← hti, e.hfc]
  · iapply gW_close
    unfold gR jCore
    iframe Hs Hos HS He HA HJ HFl HGd HT HV HF HX HM HD HB
    ipureintro; exact hTL

end

end SafeJIT.Jit
