/-
Symbolic execution of one instruction: `x86_step` / `x86_step L`.

On a goal `SafeN n ⟨f, μ, os⟩` with hypotheses `hcfg : Cfg f`,
`hrip : f .RIP = pc` (`pc` a literal) and `hcode : (codeSeg a bs).loaded μ`
covering `pc`, `x86_step L` executes the instruction at `pc` with the bridge
lemma `L` (possibly with named arguments for data values, e.g.
`x86_step cycle_cmp_rm8_imm8_m0 (v := x)`):

* the instruction bytes the lemma leaves as arguments are read off the code,
  and the byte side conditions are closed by `decide`;
* instruction fetches are served from the code;
* the remaining side conditions (e.g. `Canonical` effective addresses) and the
  data accesses are left as goals, in that order, followed by the
  continuation, in which `f`, `hcfg`, `hrip`, `hgpr`, `hzf`, … now describe the
  state after the instruction (the old ones are shadowed), simplified with
  the old register facts.  Every bridge lemma states the vector register file
  (`f' .ZMM = f .ZMM` for the integer instructions), so `hzmm` is carried
  along: from `hzmm : f .ZMM = Z` it is again `hzmm : f .ZMM = Z` after the
  step, and without one it relates the new `f .ZMM` to the old (`f✝ .ZMM`),
  and from then on to that state.

Without `L`, `x86_step` tries the bridge lemmas (`cycle_*`) whose literal
instruction bytes match the code, and uses one that applies, preferring one
with no open side conditions; named arguments are passed on
(`x86_step (v := x)`). `x86_step?` also reports the lemma it used.
-/
import SafeJIT.X86.Code
import SafeJIT.X86.BridgeGrp3Base

namespace SafeJIT.X86
open Sail Sail.ArchSem LeanX86
open SafeJIT.Proc (Addr Mem Byte OS)

theorem serves_cons_ifetch {μ μ' : Mem} {pa : Addr} {n : Nat} {w : BitVec (8 * n)}
    {evs : List MemEv} (h1 : μ.load pa n = some w) (h2 : μ.executable pa n)
    (h3 : Serves μ evs μ') : Serves μ (.read akFetch pa n w :: evs) μ' :=
  ⟨h1, (accessOk_ifetch _ _ _ _).2 h2, h3⟩

theorem serves_cons_data {μ μ' : Mem} {pa : Addr} {n : Nat} {w : BitVec (8 * n)}
    {evs : List MemEv} (h1 : μ.load pa n = some w) (h2 : μ.readable pa n)
    (h3 : Serves μ evs μ') : Serves μ (.read akData pa n w :: evs) μ' :=
  ⟨h1, by simpa [accessOk, akIfetch] using h2, h3⟩

theorem serves_cons_write {μ μ' : Mem} {pa : Addr} {n : Nat} {w : BitVec (8 * n)}
    {evs : List MemEv} (h1 : μ.readable pa n) (h2 : μ.writable pa n)
    (h3 : Serves (μ.store pa n w) evs μ') : Serves μ (.write pa n w :: evs) μ' :=
  ⟨h1, h2, h3⟩

theorem vector_set!_getElem!_self {α : Type} [Inhabited α] {n : Nat} (G : Vector α n) (i : Nat)
    (x : α) (h : i < n) : (G.set! i x)[i]! = x := by
  simp [h]

theorem vector_set!_getElem!_ne {α : Type} [Inhabited α] {n : Nat} (G : Vector α n) (i j : Nat)
    (x : α) (h : i ≠ j) : (G.set! i x)[j]! = G[j]! := by
  by_cases hj : j < n
  · by_cases hi : i < n
    · simp [hj, Vector.getElem_set!_ne, h]
    · simp [hj, Vector.set!, h]
  · simp [hj]

theorem vector_set_eq_set! {α : Type} {n : Nat} (G : Vector α n) (i : Nat) (x : α) (h : i < n) :
    G.set i x h = G.set! i x := by
  ext j hj; by_cases e : i = j <;> simp [e]

theorem vector_replicate_getElem! {α : Type} [Inhabited α] {n : Nat} (a : α) (i : Nat)
    (h : i < n) : (Vector.replicate n a)[i]! = a := by
  simp [h]

theorem gpr8_eq (f : Regs) (i : Nat) : gpr8 f i = (f .GPR)[i]!.setWidth 8 := rfl

theorem gpr8h_eq (f : Regs) (i : Nat) : gpr8h f i = (f .GPR)[i]!.extractLsb' 8 8 := rfl

theorem setWidth_setWidth_byte (c : BitVec 8) : (c.setWidth 64).setWidth 8 = c := by bv_decide

theorem codeSeg_loaded_store {a : Addr} {bs : List Byte} {μ : Mem} {p : Addr} {n : Nat}
    {w : BitVec (8 * n)} (h : (codeSeg a bs).loaded μ) (hw : μ.writable p n) :
    (codeSeg a bs).loaded (μ.store p n w) := by
  intro i hi
  have hc := h i hi
  rw [Mem.store_apply]
  split
  · rename_i hr
    simp only [Mem.inRange, decide_eq_true_eq] at hr
    obtain ⟨c, hc', hcw⟩ := hw.2 _ hr
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hc'
    rw [hc] at hc'
    cases hc'
    simp [codeSeg] at hcw
  · exact hc

/-- Code (read-execute) survives the writes of a step. -/
theorem codeSeg_loaded_serves {a : Addr} {bs : List Byte} :
    ∀ {μ : Mem} {evs : List MemEv} {μ' : Mem}, Serves μ evs μ' →
      (codeSeg a bs).loaded μ → (codeSeg a bs).loaded μ'
  | _, [], _, hs, h => by cases hs; exact h
  | _, .read .. :: _, _, hs, h => codeSeg_loaded_serves hs.2.2 h
  | _, .write .. :: _, _, hs, h => codeSeg_loaded_serves hs.2.2 (codeSeg_loaded_store h hs.2.1)

/-- **The syscall rule.** At a `syscall` in the code, the process is safe if the
kernel accepts the call (some outcome exists) and is safe after every return. -/
theorem safeN_syscall {n : Nat} {f : Regs} {μ : Mem} {os : SafeJIT.Proc.OS} {a pc : Addr}
    {bs : List Byte} (hcode : (codeSeg a bs).loaded μ) (hw : a.toNat + bs.length ≤ 2 ^ 64)
    (hrip : f .RIP = pc) (hk2 : (pc - a).toNat + 2 ≤ bs.length)
    (hv : leBytes 2 (fun j => bs.getD ((pc - a).toNat + j) 0) = syscallInsn) (hcfg : Cfg f)
    (hex : ∃ o, sysStep (f.gpr 0) (sysArg f) μ os o)
    (hk : ∀ r μ' os', sysStep (f.gpr 0) (sysArg f) μ os (.ret r μ' os') → ∀ rcx r11 : BitVec 64,
      SafeN n ⟨(f.set .GPR (sysRetGprs f r rcx r11)).set .RIP (pc + 2), μ', os'⟩) :
    SafeN n ⟨f, μ, os⟩ := by
  subst hrip
  apply safeN_step
  obtain ⟨hl, hx⟩ := code_fetch hcode hw hk2 hv
  refine .inl ⟨⟨hx, hl⟩, ?_, ?_⟩
  · obtain ⟨o, ho⟩ := hex
    cases o with
    | exit c => exact ⟨_, _, hcfg.TF, .exit c, ho, rfl, rfl⟩
    | ret r μ' os' => exact ⟨_, _, hcfg.TF, .ret r μ' os', ho, rfl, 0, 0, rfl⟩
  · rintro e' σ' ⟨-, o, ho, hm⟩ rfl
    cases o with
    | exit c => exact absurd hm.1 (by simp [Loop])
    | ret r μ' os' =>
      obtain ⟨-, rcx, r11, rfl⟩ := hm
      exact hk r μ' os' ho rcx r11

theorem serves_nil_self (μ : Mem) : Serves μ [] μ := rfl

/-- Serve an instruction fetch at a literal address from loaded code. -/
macro "x86_fetch " h:term : tactic => `(tactic| first
  | exact (code_fetch $h (by decide +kernel) (by decide +kernel) (by decide +kernel)).1
  | exact (code_fetch $h (by decide +kernel) (by decide +kernel) rfl).2)

namespace StepTac
open Lean Meta Elab Tactic

/-- Whether the access kind `e` is an instruction fetch. -/
def isFetchAk (e : Lean.Expr) : MetaM Bool := do
  if e.isConstOf ``akFetch then return true
  let e ← whnfR e
  unless e.isAppOfArity ``x86_mem_acc.mk 2 do return false
  return (← whnfR (e.getArg! 0)).isConstOf ``x86_access_type.AT_ifetch

/-- The value of a numeric literal (`0x31#8`, `(0x31 : Byte)`, …). -/
def litVal? (e : Lean.Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if let some ⟨_, v⟩ ← getBitVecValue? e then return some v.toNat
  if e.isAppOfArity ``OfNat.ofNat 3 then
    let a := e.getArg! 1
    if let some n := a.rawNatLit? then return some n
    if let some n := a.nat? then return some n
  return none

/-- The bytes of a literal byte list (constants are unfolded). -/
partial def byteList (e : Lean.Expr) : MetaM (Array Nat) := do
  let e ← whnfD e
  if e.isAppOfArity ``List.nil 1 then return #[]
  if e.isAppOfArity ``List.cons 3 then
    let some b ← litVal? (e.getArg! 1)
      | throwError "x86_step: code byte is not a literal: {e.getArg! 1}"
    return #[b] ++ (← byteList (e.getArg! 2))
  throwError "x86_step: code is not a literal list: {e}"

/-- `r` in `f r`, for `f : Regs`, by its short name. -/
def regName? (f e : Lean.Expr) : Option String :=
  if e.isApp && e.appFn! == f then
    e.appArg!.constName?.map (·.getString!)
  else none

/-- The right-nested conjuncts of `e`. -/
partial def conjuncts (e : Lean.Expr) : List Lean.Expr :=
  if e.isAppOfArity ``And 2 then e.getArg! 0 :: conjuncts (e.getArg! 1) else [e]

/-- The literal of `n : Nat` (reducing, e.g. `8 * 4`). -/
def natLit (e : Lean.Expr) : MetaM Nat := do
  let some n ← evalNat (← instantiateMVars e) | throwError "x86_step: not a literal: {e}"
  return n

/-- Little-endian value of `n` bytes at offset `off`. -/
def leVal (bs : Array Nat) (off n : Nat) : Nat := Id.run do
  let mut v := 0
  for j in [0:n] do
    v := v + bs.getD (off + j) 0 * 256 ^ j
  return v

/-- Run `tac` on `g`; `none` if it fails. -/
def tryOn (g : MVarId) (tac : TacticM Unit) : TacticM (Option (List MVarId)) := do
  let s ← saveState
  try
    let gs ← withoutRecover <| Tactic.run g tac
    return some gs
  catch _ =>
    restoreState s
    return none

/-- Is `t` (a `load`/`executable`/`readable` goal) about a closed address? -/
def groundAddr (t : Lean.Expr) : MetaM Bool := do
  let t ← instantiateMVars t
  let t := if t.isAppOfArity ``Eq 3 then t.getArg! 1 else t
  let args := t.getAppArgs
  if args.size < 2 then return false
  return !(args[1]!.hasFVar || args[1]!.hasMVar)

/-- Serve the events of a `Serves μ evs ?μ'` goal: fetches from the code,
the rest left as goals. -/
partial def serve (hcode : Term) (g : MVarId) : TacticM (List MVarId) := do
  let t ← whnfR (← instantiateMVars (← g.getType))
  unless t.isAppOfArity ``Serves 3 do return [g]
  let evs ← whnfR (t.getArg! 1)
  if evs.isAppOfArity ``List.nil 1 then
    let _ ← withAssignableSyntheticOpaque <| g.apply (mkConst ``serves_nil_self)
    return []
  let hd ← whnfR (evs.getArg! 1)
  let lem ← if hd.isAppOfArity ``MemEv.write 3 then pure ``serves_cons_write
    else
      let ak := hd.getArg! 0
      if ← isFetchAk ak then
        pure ``serves_cons_ifetch
      else pure ``serves_cons_data
  let gs ← g.apply (← mkConstWithFreshMVarLevels lem)
  let mut out := []
  for g' in gs do
    if (← g'.isAssigned) then continue
    let ty ← instantiateMVars (← g'.getType)
    if ty.isAppOf ``Serves then
      out := out ++ (← serve hcode g')
    else if (← groundAddr ty) then
      match ← tryOn g' (evalTactic (← `(tactic| x86_fetch $hcode))) with
      | some [] => pure ()
      | _ => out := out ++ [g']
    else out := out ++ [g']
  return out

/-- The `codeSeg` hypothesis (proof, base, bytes) among `codes` that covers `pc`. -/
def pickCode (codes : Array (Lean.Expr × Nat × Lean.Expr)) (pc : Nat) (μ : Lean.Expr) :
    MetaM (Lean.Expr × Nat × Array Nat) := do
  if codes.isEmpty then throwError "x86_step: no `(codeSeg a bs).loaded {μ}`"
  for (h, base, bsE) in codes do
    let bs ← byteList bsE
    if base ≤ pc ∧ pc < base + bs.size then return (h, base, bs)
  throwError "x86_step: no `codeSeg` hypothesis covers pc {pc}"

/-- The registers and memory of a goal `SafeN n ⟨f, μ, os⟩` or (in the separation
logic, `Sep/StepTac`) `StepS f μ os Q`; whether it is the latter. -/
def goalState (g : MVarId) : MetaM (Lean.Expr × Lean.Expr × Bool) := do
  let gty ← instantiateMVars (← g.getType)
  if gty.isAppOfArity `SafeJIT.X86.Sep.StepS 4 then
    return (gty.getArg! 0, ← whnfR (gty.getArg! 1), true)
  let gty ← whnfR gty
  unless gty.isAppOfArity ``SafeN 2 do throwError "x86_step: goal is not `SafeN n σ`"
  let σ ← whnfR (gty.getArg! 1)
  unless σ.isAppOfArity ``PState.mk 3 do throwError "x86_step: state is not `⟨f, μ, os⟩`"
  return (σ.getArg! 0, ← whnfR (σ.getArg! 1), false)

/-- Close a `StepS` continuation `C₁ ∧ … ∧ ?Post f'`: each `Cᵢ` by `rfl` or left as a
goal, and `?Post` assigned the conjunction of the new facts `news`. -/
partial def closeStepS (g : MVarId) (news : Array Lean.Expr) : TacticM (List MVarId) := do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isAppOfArity ``And 2 && !(t.getArg! 0).getAppFn.isMVar then
    let gs ← g.apply (mkConst ``And.intro)
    let [gl, gr] := gs | throwError "x86_step: cannot split {t}"
    let l ← match ← tryOn gl (evalTactic (← `(tactic| rfl))) with
      | some [] => pure []
      | _ => pure [gl]
    return l ++ (← closeStepS gr news)
  g.withContext do
  let tys ← news.mapM fun h => do instantiateMVars (← inferType h)
  let body := if tys.isEmpty then mkConst ``True else
    tys.pop.foldr (fun a b => mkApp2 (mkConst ``And) a b) tys.back!
  unless ← isDefEq t body do throwError "x86_step: cannot assign the postcondition {t} := {body}"
  let pf := if news.isEmpty then mkConst ``True.intro else
    (news.zip tys).pop.foldr (fun (h, a) (pb, b) =>
      (mkApp4 (mkConst ``And.intro) a b h pb, mkApp2 (mkConst ``And) a b)) (news.back!, tys.back!) |>.1
  g.assign pf
  return []

/-- Run one step with lemma `lem`; returns the number of open side conditions and
the names of the new facts. -/
def stepWith (lem : Term) : TacticM (Nat × Array Name) := do
  let g ← getMainGoal
  g.withContext do
  -- The state.
  let (f, μ, sep) ← goalState g
  -- Hypotheses about it.
  let lctx ← getLCtx
  let mut hcfg? := none
  let mut hrip? := none
  let mut codes : Array (Lean.Expr × Nat × Lean.Expr) := #[]
  let mut olds : Array Lean.Expr := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Cfg 1 && ty.getArg! 0 == f then hcfg? := some d.toExpr
    if let some (_, l, r) := ty.eq? then
      if let some rn := regName? f l then
        olds := olds.push d.toExpr
        if rn == "RIP" then
          if let some v ← litVal? r then hrip? := some (d.toExpr, r, v)
    if ty.isAppOfArity ``Segment.loaded 2 && ty.getArg! 1 == μ then
      let s ← whnfR (ty.getArg! 0)
      if s.isAppOfArity ``codeSeg 2 then
        if let some a ← litVal? (s.getArg! 0) then
          codes := codes.push (d.toExpr, a, s.getArg! 1)
  let some hcfg := hcfg? | throwError "x86_step: no `Cfg {f}` hypothesis"
  let some (hrip, pcE, pc) := hrip? | throwError "x86_step: no `{f} .RIP = <literal>` hypothesis"
  let (hcode, base, bs) ← pickCode codes pc μ
  let off := pc - base
  -- The lemma, with its arguments.
  let e ← Term.withSynthesize <| Term.elabTerm lem none
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  let names ← forallTelescope ty fun xs _ => xs.mapM (·.fvarId!.getUserName)
  let (xs, _, body) ← forallMetaTelescope ty
  let mut orc? := none
  for x in xs, nm in names do
    match nm.toString with
    | "f" => unless ← isDefEq x f do throwError "x86_step: cannot instantiate f"
    | "pc" => unless ← isDefEq x pcE do throwError "x86_step: cannot instantiate pc"
    | "h" => unless ← isDefEq x hcfg do throwError "x86_step: cannot instantiate h"
    | "hpc" => unless ← isDefEq x hrip do throwError "x86_step: cannot instantiate hpc"
    | "orc" => orc? := some x
    | _ => pure ()
  let some orc := orc? | throwError "x86_step: {lem} has no `orc` argument"
  let body ← zetaReduce (← instantiateMVars body)
  let some P := body.getAppArgs.find? (·.isLambda) | throwError "x86_step: not a `TFin` lemma"
  -- Assign the instruction bytes from the code, and name the conjuncts.
  let hypNames ← lambdaTelescope P fun ys pb => do
    let f' := ys[1]!
    let cs := conjuncts pb
    let some (_, _, evl) := cs.getLast!.eq? | throwError "x86_step: no event list"
    let mut l ← whnfR evl
    let mut k := off
    let mut prev? : Option (Lean.Expr × Nat) := none
    while l.isAppOfArity ``List.cons 3 do
      let ev ← whnfR (l.getArg! 1)
      if ev.isAppOfArity ``MemEv.read 4 && (← isFetchAk (ev.getArg! 0)) then
        let n ← natLit (ev.getArg! 2)
        let w ← instantiateMVars (ev.getArg! 3)
        -- A re-fetch of the previous address (SSE bridges read the ModRM byte twice).
        let a ← instantiateMVars (ev.getArg! 1)
        if let some (pa, pk) := prev? then
          if a == pa then k := pk
        prev? := some (a, k)
        let v := leVal bs k n
        if w.isMVar then
          let wty ← whnf (← inferType w)
          let width ← natLit (wty.getArg! 0)
          unless ← isDefEq w (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit width) (mkNatLit v)) do
            throwError "x86_step: cannot assign instruction byte at {k}"
        else if let some v' ← litVal? w then
          unless v' == v do
            throwError "x86_step: {lem} does not match the code at {pc}: expected {v'}, \
              found {v} at offset {k - off}"
        k := k + n
      l ← whnfR (l.getArg! 2)
    let mut out := #[]
    let mut i := 0
    for c in cs.dropLast do
      i := i + 1
      if c.isAppOfArity ``Cfg 1 then out := out.push "hcfg"
      else if let some (_, lhs, _) := c.eq? then
        match regName? f' lhs with
        | some rn => out := out.push ("h" ++ rn.toLower)
        | none => out := out.push s!"hpost{i}"
      else out := out.push s!"hpost{i}"
    return out
  -- Side conditions.
  let mut side := #[]
  for x in xs, nm in names do
    if x == orc then continue
    let x ← instantiateMVars x
    unless x.isMVar do continue
    let m := x.mvarId!
    let t ← instantiateMVars (← m.getType)
    unless ← isProp t do
      throwError "x86_step: cannot determine argument `{nm}`; supply it as `({nm} := …)`"
    let closed := !t.hasFVar && !t.hasMVar
    let r ← if closed then tryOn m (evalTactic (← `(tactic| decide +kernel))) else pure none
    match r with
    | some [] => pure ()
    | _ =>
      if closed then throwError "x86_step: side condition `{nm} : {t}` of {lem} is false here"
      m.setKind .syntheticOpaque
      m.setTag nm
      side := side.push m
  let app ← instantiateMVars (mkAppN e xs).headBeta
  let lam := Lean.Expr.lam `orc (← inferType orc) (app.abstract #[orc]) .default
  let lamS ← Term.exprToSyntax lam
  let hripS ← Term.exprToSyntax hrip
  let hcodeS ← Term.exprToSyntax hcode
  -- Run the step.
  let fName ← if f.isFVar then f.fvarId!.getUserName else pure `f
  let fTmp := mkIdent (fName.appendAfter "'")
  let pats ← hypNames.mapM fun s =>
    `(Lean.Parser.Tactic.rcasesPatLo| $(mkIdent (Name.mkSimple (s ++ "'"))):ident)
  -- Not a `syscall`: by the first byte, or by the first two when it is `0F`.
  let notSys ← if bs[off]! == 0x0f then
      `(not_atSyscall_of2 $hripS
        (code_fetch $hcodeS (by decide +kernel) (by decide +kernel) rfl).1 (by decide +kernel))
    else
      `(not_atSyscall_of $hripS
        (code_fetch $hcodeS (by decide +kernel) (by decide +kernel) rfl).1 (by decide +kernel))
  let gs ← Tactic.run g do
    if sep then
      let lemS := mkIdent `SafeJIT.X86.Sep.stepS_cycle
      evalTactic (← `(tactic| refine $lemS $notSys $lamS ?_))
    else
      evalTactic (← `(tactic| refine safeN_cycle $notSys $lamS ?_))
    let rflP ← `(Lean.Parser.Tactic.rcasesPatLo| $(mkIdent `rfl):ident)
    evalTactic (← `(tactic| rintro $fTmp:ident evs ⟨$[$pats],*, $rflP⟩))
    evalTactic (← `(tactic| refine ⟨?μ', ?_, ?_⟩))
  let live ← gs.filterM fun g => do
    let t ← whnfR (← g.getType)
    return !(← g.isAssigned) && !t.isConstOf ``Mem
  let [gserve, gk] := live
    | throwError "x86_step: unexpected goals after the step: {gs}"
  let rest ← serve hcodeS gserve
  -- The continuation: rename and simplify.
  let gk ← gk.withContext do
    let mut gk := gk
    let lctx ← getLCtx
    let pairs := (hypNames.map fun s => (Name.mkSimple (s ++ "'"), Name.mkSimple s)).push
      (fName.appendAfter "'", fName)
    for d in lctx do
      if let some (_, fin) := pairs.find? (·.1 == d.userName) then
        gk ← gk.rename d.fvarId fin
    pure gk
  -- Memory changed: carry the code slices over.
  let sty ← instantiateMVars (← gserve.getType)
  let μ' ← whnfR (sty.getArg! 2)
  let (gk, codeIds) ← gk.withContext do
    let mut gk := gk
    let mut ids : Array Ident := #[]
    unless μ' == μ do
      for (h, _, _) in codes do
        let nm ← h.fvarId!.getUserName
        let val ← mkAppM ``codeSeg_loaded_serves #[mkMVar gserve, h]
        let (_, gk') ← gk.note nm val
        gk := gk'
        ids := ids.push (mkIdent nm)
    pure (gk, ids)
  let simpOn (g : MVarId) (locs : Array Ident) (goal : Bool) : TacticM (List MVarId) :=
    g.withContext do
      let oldS ← olds.mapM fun o => Term.exprToSyntax o
      Tactic.run g do
        evalTactic (← `(tactic| try dsimp only))
        let lems : Array Term := oldS ++ #[← `(BitVec.reduceAdd), ← `(BitVec.reduceExtractLsb'),
          ← `(BitVec.reduceToNat), ← `(BitVec.reduceSetWidth), ← `(BitVec.reduceAppend),
          ← `(BitVec.xor_self), ← `(BitVec.reduceOfNat), ← `(BitVec.reduceSignExtend),
          ← `(BitVec.shiftLeft_zero'), ← `(vector_set!_getElem!_self), ← `(vector_set!_getElem!_ne),
          ← `(vector_set!_set!), ← `(vector_set_eq_set!), ← `(vector_replicate_getElem!), ← `(Nat.reduceAdd), ← `(Nat.reduceMod), ← `(bv_ofNat_add_one),
          ← `(BitVec.sub_zero), ← `(BitVec.reduceSub), ← `(gpr8_eq), ← `(gpr8h_eq),
          ← `(setWidth_setWidth_byte), ← `(BitVec.and_self), ← `(BitVec.or_self)] ++
          (← #[`ccHolds_o, `ccHolds_no, `ccHolds_b, `ccHolds_ae, `ccHolds_e, `ccHolds_ne,
            `ccHolds_be, `ccHolds_a, `ccHolds_s, `ccHolds_ns, `ccHolds_p, `ccHolds_np,
            `ccHolds_l, `ccHolds_ge, `ccHolds_le, `ccHolds_g].mapM fun n => `($(mkIdent n):ident))
        if goal then
          evalTactic (← `(tactic| simp (config := {failIfUnchanged := false}) (disch := decide) only
            [$[$lems:term],*] at ⊢))
        else if !locs.isEmpty then
          let ts : Array Term := locs.map (⟨·.raw⟩)
          evalTactic (← `(tactic| simp (config := {failIfUnchanged := false}) (disch := decide) only
            [$[$lems:term],*] at $[$ts:term]*))
  let newNames ← gk.withContext do
    let lctx ← getLCtx
    let mut news : Array Name := #[]
    for h in hypNames.map Name.mkSimple do
      if let some d := lctx.findFromUserName? h then
        if !olds.contains d.toExpr then news := news.push h
    pure news
  let gks ← gk.withContext do
    let gs ← simpOn gk (newNames.map mkIdent ++ codeIds) false
    if sep then
      gs.flatMapM fun g => g.withContext do
        let lctx ← getLCtx
        let news := newNames.filterMap fun h => (lctx.findFromUserName? h).map (·.toExpr)
        let gs ← closeStepS g news
        gs.flatMapM fun g => simpOn g #[] true
    else
      gs.flatMapM fun g => simpOn g #[] true
  let side' ← side.toList.flatMapM fun g => simpOn g #[] true
  let rest' ← rest.flatMapM fun g => simpOn g #[] true
  replaceMainGoal (side' ++ rest' ++ gks)
  return (side.size, newNames)

/-- The code at the `pc` of the main goal: the bytes and the offset of `pc`. -/
def codeAtPc : TacticM (Array Nat × Nat) := do
  let g ← getMainGoal
  g.withContext do
  let (f, μ, _) ← goalState g
  let mut pc? := none
  let mut codes : Array (Lean.Expr × Nat × Lean.Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (_, l, r) := ty.eq? then
      if regName? f l == some "RIP" then
        if let some v ← litVal? r then pc? := some v
    if ty.isAppOfArity ``Segment.loaded 2 && ty.getArg! 1 == μ then
      let s ← whnfR (ty.getArg! 0)
      if s.isAppOfArity ``codeSeg 2 then
        if let some a ← litVal? (s.getArg! 0) then codes := codes.push (d.toExpr, a, s.getArg! 1)
  let some pc := pc? | throwError "x86_step: no `{f} .RIP = <literal>` hypothesis"
  let (_, base, bs) ← pickCode codes pc μ
  return (bs, pc - base)

/-- Do the literal instruction bytes of bridge lemma `c` match the code at `off`? -/
def bytesMatch (c : Name) (bs : Array Nat) (off : Nat) : MetaM Bool :=
  withNewMCtxDepth do
  let ci ← getConstInfo c
  let ty ← instantiateTypeLevelParams ci.toConstantVal (← mkFreshLevelMVarsFor ci)
  let (_, _, body) ← forallMetaTelescope ty
  let body ← zetaReduce (← instantiateMVars body)
  let some P := body.getAppArgs.find? (·.isLambda) | return false
  lambdaTelescope P fun _ pb => do
    let some (_, _, evl) := (conjuncts pb).getLast!.eq? | return false
    let mut l ← whnfR evl
    let mut k := off
    let mut prev? : Option (Lean.Expr × Nat) := none
    let mut any := false
    while l.isAppOfArity ``List.cons 3 do
      let ev ← whnfR (l.getArg! 1)
      if ev.isAppOfArity ``MemEv.read 4 && (← isFetchAk (ev.getArg! 0)) then
        any := true
        let some n ← evalNat (← instantiateMVars (ev.getArg! 2)) | return false
        let a ← instantiateMVars (ev.getArg! 1)
        if let some (pa, pk) := prev? then
          if a == pa then k := pk
        prev? := some (a, k)
        if k + n > bs.size then return false
        if let some v ← litVal? (ev.getArg! 3) then
          unless v == leVal bs k n do return false
        k := k + n
      l ← whnfR (l.getArg! 2)
    return any

/-- The bridge lemmas (`cycle_*` in `SafeJIT.X86`), sorted by name. -/
def bridgeLemmas : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    if let .thmInfo _ := ci then
      if let .str (.str (.str .anonymous "SafeJIT") "X86") s := n then
        if s.startsWith "cycle_" then out := out.push n
  return out.qsort (·.toString < ·.toString)

/-- Find and run the bridge lemma for the instruction at `pc`. Among the lemmas
that apply, one with no open side conditions is preferred. -/
def stepAuto (args : Array Syntax) (report : Bool) : TacticM (Array Name) := do
  let (bs, off) ← codeAtPc
  let cands ← (← bridgeLemmas).filterM fun c => bytesMatch c bs off
  let s0 ← saveState
  let mut best? : Option (Nat × Name × Tactic.SavedState × Array Name) := none
  for c in cands do
    let lem : Term := ⟨Syntax.mkApp (mkIdent c) (args.map (⟨·⟩))⟩
    try
      let (n, news) ← withoutRecover <| stepWith lem
      let s ← saveState
      if best?.all (n < ·.1) then best? := some (n, c, s, news)
      s0.restore (restoreInfo := true)
      if n == 0 then break
    catch _ => s0.restore (restoreInfo := true)
  let some (_, c, s, news) := best? |
    throwError "x86_step: no bridge lemma applies at offset {off} \
      (bytes {(bs.extract off (off + 8)).toList.map fun b => String.ofList (Nat.toDigits 16 b)})"
  s.restore (restoreInfo := true)
  if report then logInfo m!"x86_step {c.componentsRev.head!}"
  return news

syntax (name := x86Step) "x86_step " colGt term : tactic
/-- `x86_step` finds the bridge lemma itself; named arguments are passed on. -/
syntax (name := x86StepAuto) "x86_step" (ppSpace colGt Lean.Parser.Term.namedArgument)* : tactic
/-- Like `x86_step`, and reports the lemma it used. -/
syntax (name := x86StepAutoQ) "x86_step?" (ppSpace colGt Lean.Parser.Term.namedArgument)* : tactic

@[tactic x86Step] def evalX86Step : Tactic := fun stx => do
  let `(tactic| x86_step $lem) := stx | throwUnsupportedSyntax
  discard <| stepWith lem

@[tactic x86StepAuto] def evalX86StepAuto : Tactic := fun stx =>
  discard <| stepAuto stx[1].getArgs false

@[tactic x86StepAutoQ] def evalX86StepAutoQ : Tactic := fun stx =>
  discard <| stepAuto stx[1].getArgs true

end StepTac

end SafeJIT.X86
