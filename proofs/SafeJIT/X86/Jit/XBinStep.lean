import SafeJIT.X86.Jit.Emit
import SafeJIT.X86.Sep.StepTac

/-! # Stepping emitted instructions: `xjstep`

`xjstep Hc hs` runs one instruction of JIT code `codeAt B C` (`Hc`) at `rip = jpc B n`, whose
bytes are the head of `bs` in `hs : JSeg C n bs` (as `xstep` does for code at literal
addresses). The bridge lemma is found from the instruction bytes; bytes may be symbolic: a
symbolic byte is passed to a 1-byte field, a `rel32`/`imm32` field `v.extractLsb' 0 8, …,
v.extractLsb' 24 8` as `v`. Afterwards `rip = jpc B (n + L)` and `hs : JSeg C (n + L) bs'` for
the rest `bs'` of the bytes. Variants as for `xstep`: `xjstep Hc hs with Hd` (a read of the
bytes `Hd`), `xjstep Hc hs with Hd writes ds'`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

theorem xj_ld0 {μ : Mem} {B : Addr} {C : List Byte} {n : Nat} {bs : List Byte}
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n bs) (m : Nat)
    {w : BitVec (8 * m)} (hk : m ≤ bs.length) (hw : leBytes m (fun j => bs.getD (0 + j) 0) = w) :
    μ.load (jpc B n) m = some w := by
  have := (jseg_fetch hc hfit hs (k := 0) (m := m) (by omega)).1
  rwa [Nat.add_zero, hw] at this

theorem xj_ex0 {μ : Mem} {B : Addr} {C : List Byte} {n : Nat} {bs : List Byte}
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n bs) (m : Nat)
    (hk : m ≤ bs.length) : μ.executable (jpc B n) m := by
  have := (jseg_fetch hc hfit hs (k := 0) (m := m) (by omega)).2
  rwa [Nat.add_zero] at this

theorem xj_ldk {μ : Mem} {B : Addr} {C : List Byte} {n : Nat} {bs : List Byte}
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n bs) (k m : Nat)
    {w : BitVec (8 * m)} (hk : k + m ≤ bs.length) (hw : leBytes m (fun j => bs.getD (k + j) 0) = w) :
    μ.load (jpc B n + BitVec.ofNat 64 k) m = some w := by
  rw [jpc_add, ← hw]; exact (jseg_fetch hc hfit hs hk).1

theorem xj_exk {μ : Mem} {B : Addr} {C : List Byte} {n : Nat} {bs : List Byte}
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n bs) (k m : Nat)
    (hk : k + m ≤ bs.length) : μ.executable (jpc B n + BitVec.ofNat 64 k) m := by
  rw [jpc_add]; exact (jseg_fetch hc hfit hs hk).2

theorem xj_lit_bytes {bs lit : List Byte} {k m : Nat} (hl : (bs.drop k).take m = lit) :
    (leBytes m fun j => bs.getD (k + j) 0) = leBytes m fun j => lit.getD j 0 := by
  subst hl
  exact leBytes_congr fun j hj => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hj, if_true]

/-- Fetching closed bytes `lit` at offset `k` of the emitted bytes `bs`. -/
theorem xj_ldL {μ : Mem} {B : Addr} {C : List Byte} {n : Nat} {bs : List Byte}
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n bs) (k m : Nat)
    (lit : List Byte) {w : BitVec (8 * m)} (hk : k + m ≤ bs.length) (hl : (bs.drop k).take m = lit)
    (hw : leBytes m (fun j => lit.getD j 0) = w) :
    μ.load (jpc B n + BitVec.ofNat 64 k) m = some w :=
  xj_ldk hc hfit hs k m hk ((xj_lit_bytes hl).trans hw)

theorem xj_ldL0 {μ : Mem} {B : Addr} {C : List Byte} {n : Nat} {bs : List Byte}
    (hc : (codeSeg B C).loaded μ) (hfit : x86JitFits B C.length) (hs : JSeg C n bs) (m : Nat)
    (lit : List Byte) {w : BitVec (8 * m)} (hk : m ≤ bs.length) (hl : bs.take m = lit)
    (hw : leBytes m (fun j => lit.getD j 0) = w) :
    μ.load (jpc B n) m = some w :=
  xj_ld0 hc hfit hs m hk ((xj_lit_bytes (k := 0) (by simpa using hl)).trans hw)

theorem xj_textPC {B : Addr} {C : List Byte} {n : Nat} {b : Byte} {bs : List Byte}
    (hfit : x86JitFits B C.length) (hs : JSeg C n (b :: bs)) : TextPC (jpc B n) :=
  jpc_textPC hfit (by have := hs.le; simp at this; omega)

theorem xj_leBytes1 (g : Nat → Byte) : leBytes 1 g = g 0 := by
  simp only [leBytes]; generalize g 0 = v
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_cast, BitVec.toNat_append]; simp

theorem xj_leBytes4 (v : BitVec 32) (g : Nat → Byte) (h0 : g 0 = v.extractLsb' 0 8)
    (h1 : g 1 = v.extractLsb' 8 8) (h2 : g 2 = v.extractLsb' 16 8) (h3 : g 3 = v.extractLsb' 24 8) :
    leBytes 4 g = v := by
  rw [← leBytes_le32 v]
  exact leBytes_congr fun j hj => by
    match j, hj with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3

/-- `JSeg` of the bytes after the first `pre`. -/
theorem xj_seg_drop {C : List Byte} {n : Nat} (pre tail : List Byte) (hs : JSeg C n (pre ++ tail)) :
    JSeg C (n + pre.length) tail := hs.right

/-- Normalizing `rip` after a long instruction. -/
theorem xj_jpc_9 (B : Addr) (n : Nat) : jpc B n + 9 = jpc B (n + 9) := jpc_add B n 9
theorem xj_jpc_10 (B : Addr) (n : Nat) : jpc B n + 10 = jpc B (n + 10) := jpc_add B n 10
theorem xj_jpc_11 (B : Addr) (n : Nat) : jpc B n + 11 = jpc B (n + 11) := jpc_add B n 11
theorem xj_jpc_12 (B : Addr) (n : Nat) : jpc B n + 12 = jpc B (n + 12) := jpc_add B n 12

theorem xj_jpc_zero (B : Addr) (n : Nat) : jpc B (n + 0) = jpc B n := rfl

namespace XJStepTac
open Lean Meta Elab Tactic
open SafeJIT.X86.StepTac

/-- The value of a closed byte. -/
def byteVal? (b : Lean.Expr) : MetaM (Option Nat) := do
  if let some v ← litVal? b then return some v
  if b.hasFVar || b.hasMVar then return none
  try
    let e ← withTransparency .all <| reduce (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 8) b)
    return e.rawNatLit? <|> e.nat?
  catch _ => return none

/-- The first bytes of the list `e` (up to 16): value (if closed), expression and the rest. -/
partial def jbytes (e : Lean.Expr) (acc : Array (Option Nat × Lean.Expr × Lean.Expr)) :
    MetaM (Array (Option Nat × Lean.Expr × Lean.Expr)) := do
  if acc.size ≥ 16 then return acc
  let e' ← whnfD e
  if e'.isAppOfArity ``List.cons 3 then
    let b ← instantiateMVars (e'.getArg! 1)
    let v ← byteVal? b
    jbytes (e'.getArg! 2) (acc.push (v, b, e'.getArg! 2))
  else return acc

def leValO (bs : Array (Option Nat × Lean.Expr × Lean.Expr)) (off n : Nat) : Option Nat := Id.run do
  let mut v := 0
  for j in [0:n] do
    match bs[off + j]? with
    | some (some b, _, _) => v := v + b * 256 ^ j
    | _ => return none
  return some v

/-- `v` if the bytes at `off` are `v.extractLsb' 0 8, …, v.extractLsb' 24 8`. -/
def sym32? (bs : Array (Option Nat × Lean.Expr × Lean.Expr)) (off : Nat) : MetaM (Option Lean.Expr) := do
  let some (_, b0, _) := bs[off]? | return none
  let b0 ← whnfR b0
  unless b0.isAppOfArity ``BitVec.extractLsb' 4 do return none
  let v := b0.getArg! 3
  let vty ← whnf (← inferType v)
  unless vty.isAppOfArity ``BitVec 1 && (← evalNat (vty.getArg! 0)) == some 32 do return none
  return some v

/-- Do the closed instruction bytes of bridge lemma `c` match the bytes `bs`? -/
def jbytesMatch (c : Name) (bs : Array (Option Nat × Lean.Expr × Lean.Expr)) : MetaM Bool :=
  withNewMCtxDepth do
  let ci ← getConstInfo c
  let ty ← instantiateTypeLevelParams ci.toConstantVal (← mkFreshLevelMVarsFor ci)
  let (_, _, body) ← forallMetaTelescope ty
  let body ← zetaReduce (← instantiateMVars body)
  let some P := body.getAppArgs.find? (·.isLambda) | return false
  lambdaTelescope P fun _ pb => do
    let some (_, _, evl) := (conjuncts pb).getLast!.eq? | return false
    let mut l ← whnfR evl
    let mut k := 0
    let mut prev? : Option (Lean.Expr × Nat) := none
    let mut any := false
    while l.isAppOfArity ``List.cons 3 do
      let ev ← whnfR (l.getArg! 1)
      if ev.isAppOfArity ``MemEv.read 4 &&
          (ev.getArg! 0).getAppFn.constName?.map (·.getString!) == some "AK_ifetch" then
        any := true
        let some n ← evalNat (← instantiateMVars (ev.getArg! 2)) | return false
        let a ← instantiateMVars (ev.getArg! 1)
        if let some (pa, pk) := prev? then
          if a == pa then k := pk
        prev? := some (a, k)
        if k + n > bs.size then return false
        if let some v ← litVal? (ev.getArg! 3) then
          match leValO bs k n with
          | some v' => unless v == v' do return false
          | none => return false
        k := k + n
      l ← whnfR (l.getArg! 2)
    return any

/-- The goal's `codeSeg`, `x86JitFits` and `rip` hypotheses for the code `C`. -/
def findHyps (f μ C : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Array Lean.Expr) := do
  let mut hcode? := none
  let mut hfit? := none
  let mut hcfg? := none
  let mut hrip? := none
  let mut olds := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Cfg 1 && ty.getArg! 0 == f then hcfg? := some d.toExpr
    if let some (_, l, r) := ty.eq? then
      if let some rn := regName? f l then
        olds := olds.push d.toExpr
        if rn == "RIP" then hrip? := some (d.toExpr, r)
    if ty.isAppOfArity ``Segment.loaded 2 && ty.getArg! 1 == μ then
      let s ← whnfR (ty.getArg! 0)
      if s.isAppOfArity ``codeSeg 2 && (← isDefEq (s.getArg! 1) C) then
        hcode? := some (d.toExpr, s.getArg! 0)
    if ty.isAppOfArity ``x86JitFits 2 then
      if ← isDefEq (ty.getArg! 1) (← mkAppM ``List.length #[C]) then hfit? := some d.toExpr
  let some (hcode, B) := hcode? | throwError "xjstep: no `(codeSeg B C).loaded {μ}`"
  let some hfit := hfit? | throwError "xjstep: no `x86JitFits B C.length`"
  let some hcfg := hcfg? | throwError "xjstep: no `Cfg {f}`"
  let some (hrip, pcE) := hrip? | throwError "xjstep: no `{f} .RIP = …`"
  return (hcode, B, hfit, hcfg, hrip, olds.push pcE)

/-- The list expression `[b₀, …, b_{L-1}]` of the first `L` bytes. -/
def preList (bs : Array (Option Nat × Lean.Expr × Lean.Expr)) (L : Nat) : MetaM Lean.Expr := do
  let byteTy := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut l := mkApp (mkConst ``List.nil [Level.zero]) byteTy
  for j in (List.range L).reverse do
    l := mkApp3 (mkConst ``List.cons [Level.zero]) byteTy bs[j]!.2.1 l
  return l

/-- Run one step of JIT code with bridge lemma `c`; returns the open side conditions, the names
of the new facts and the number `L` of instruction bytes. -/
def jstepWith (c : Name) (args : Array Syntax) (hsE : Lean.Expr) : TacticM (Nat × Array Name × Nat) := do
  let g ← getMainGoal
  g.withContext do
  let (f, μ, sep) ← goalState g
  unless sep do throwError "xjstep: goal is not `StepS`"
  let hsTy ← whnfR (← instantiateMVars (← inferType hsE))
  unless hsTy.isAppOfArity ``JSeg 3 do throwError "xjstep: not a `JSeg` hypothesis: {hsTy}"
  let C := hsTy.getArg! 0
  let nE := hsTy.getArg! 1
  let bsE := hsTy.getArg! 2
  let bs ← jbytes bsE #[]
  let (hcode, B, hfit, hcfg, hrip, olds) ← findHyps f μ C
  let pcE := olds.back!
  let olds := olds.pop
  unless ← isDefEq pcE (← mkAppM ``jpc #[B, nE]) do
    throwError "xjstep: rip {pcE} is not `jpc {B} {nE}`"
  let lem : Term := ⟨Syntax.mkApp (mkIdent c) (args.map (⟨·⟩))⟩
  let e ← Term.withSynthesize <| Term.elabTerm lem none
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  let names ← forallTelescope ty fun xs _ => xs.mapM (·.fvarId!.getUserName)
  let (xs, _, body) ← forallMetaTelescope ty
  let mut orc? := none
  let mut htx? := none
  for x in xs, nm in names do
    match nm.toString with
    | "f" => unless ← isDefEq x f do throwError "xjstep: cannot instantiate f"
    | "pc" => unless ← isDefEq x pcE do throwError "xjstep: cannot instantiate pc"
    | "h" => unless ← isDefEq x hcfg do throwError "xjstep: cannot instantiate h"
    | "hpc" => unless ← isDefEq x hrip do throwError "xjstep: cannot instantiate hpc"
    | "orc" => orc? := some x
    | "htx" => htx? := some x
    | _ => pure ()
  let some orc := orc? | throwError "xjstep: {c} has no `orc` argument"
  let body ← zetaReduce (← instantiateMVars body)
  let some P := body.getAppArgs.find? (·.isLambda) | throwError "xjstep: not a `TFin` lemma"
  -- Assign the instruction bytes, and name the conjuncts; the fetches `(k, m)` in order.
  let (hypNames, fetches) ← lambdaTelescope P fun ys pb => do
    let f' := ys[1]!
    let cs := conjuncts pb
    let some (_, _, evl) := cs.getLast!.eq? | throwError "xjstep: no event list"
    let mut l ← whnfR evl
    let mut k := 0
    let mut prev? : Option (Lean.Expr × Nat) := none
    let mut fetches : Array (Nat × Nat) := #[]
    while l.isAppOfArity ``List.cons 3 do
      let ev ← whnfR (l.getArg! 1)
      if ev.isAppOfArity ``MemEv.read 4 &&
          (ev.getArg! 0).getAppFn.constName?.map (·.getString!) == some "AK_ifetch" then
        let n ← natLit (ev.getArg! 2)
        let w ← instantiateMVars (ev.getArg! 3)
        let a ← instantiateMVars (ev.getArg! 1)
        if let some (pa, pk) := prev? then
          if a == pa then k := pk
        prev? := some (a, k)
        fetches := fetches.push (k, n)
        if w.isMVar then
          let val ← match leValO bs k n with
            | some v =>
              let wty ← whnf (← inferType w)
              let width ← natLit (wty.getArg! 0)
              pure (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit width) (mkNatLit v))
            | none =>
              if n == 1 then pure bs[k]!.2.1
              else if n == 4 then
                match ← sym32? bs k with
                | some v => pure v
                | none => throwError "xjstep: symbolic bytes at {k} are not an `extractLsb'` word"
              else throwError "xjstep: symbolic {n}-byte field at {k}"
          unless ← isDefEq w val do throwError "xjstep: cannot assign instruction bytes at {k}"
        else if let some v' ← litVal? w then
          unless leValO bs k n == some v' do
            throwError "xjstep: {c} does not match the code at offset {k}"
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
    return (out, fetches)
  let L := fetches.foldl (fun a (k, n) => max a (k + n)) 0
  let pre ← preList bs L
  let tail := bs[L - 1]!.2.2
  let hsP ← mkExpectedTypeHint hsE (mkApp3 (mkConst ``JSeg) C nE
    (← mkAppM ``HAppend.hAppend #[pre, tail]))
  let hsL ← mkAppM ``JSeg.left #[hsP]
  -- `TextPC`
  if let some htx := htx? then
    let htxE ← mkAppM ``xj_textPC #[hfit, hsL]
    unless ← isDefEq htx htxE do throwError "xjstep: cannot instantiate htx"
  -- Side conditions.
  let mut side := #[]
  for x in xs, nm in names do
    if x == orc then continue
    let x ← instantiateMVars x
    unless x.isMVar do continue
    let m := x.mvarId!
    let t ← instantiateMVars (← m.getType)
    unless ← isProp t do
      throwError "xjstep: cannot determine argument `{nm}`; supply it as `({nm} := …)`"
    let closed := !t.hasFVar && !t.hasMVar
    let r ← if closed then tryOn m (evalTactic (← `(tactic| decide +kernel))) else pure none
    match r with
    | some [] => pure ()
    | _ =>
      if closed then throwError "xjstep: side condition `{nm} : {t}` of {c} is false here"
      m.setKind .syntheticOpaque
      m.setTag nm
      side := side.push m
  let app ← instantiateMVars (mkAppN e xs).headBeta
  let lam := Lean.Expr.lam `orc (← inferType orc) (app.abstract #[orc]) .default
  let lamS ← Term.exprToSyntax lam
  let hripS ← Term.exprToSyntax hrip
  let hcodeS ← Term.exprToSyntax hcode
  let hfitS ← Term.exprToSyntax hfit
  let hsLS ← Term.exprToSyntax hsL
  let fName ← if f.isFVar then f.fvarId!.getUserName else pure `f
  let fTmp := mkIdent (fName.appendAfter "'")
  let pats ← hypNames.mapM fun s =>
    `(Lean.Parser.Tactic.rcasesPatLo| $(mkIdent (Name.mkSimple (s ++ "'"))):ident)
  -- The proof that `w` is the bytes at `k`.
  let hwTac (k n : Nat) : TacticM (TSyntax `term) := do
    if n == 1 then `((xj_leBytes1 _).trans rfl)
    else `(xj_leBytes4 _ _ rfl rfl rfl rfl)
  let lit0 ← Term.exprToSyntax (← preList bs 1)
  let lit1 ← if bs.size ≥ 2 then Term.exprToSyntax (← preList bs 2) else pure lit0
  let notSys ← match bs[0]? with
    | some (some 0x0f, _, _) =>
      let some v := leValO bs 0 2 | throwError "xjstep: the second instruction byte is not closed"
      let vS := Syntax.mkNumLit (toString v)
      `(not_atSyscall_of2 $hripS (xj_ldL0 $hcodeS $hfitS $hsLS 2 $lit1 (w := BitVec.ofNat 16 $vS) (by simp)
        rfl (by decide +kernel)) (by decide +kernel))
    | some (some b, _, _) =>
      let vS := Syntax.mkNumLit (toString b)
      `(not_atSyscall_of $hripS (xj_ldL0 $hcodeS $hfitS $hsLS 1 $lit0 (w := BitVec.ofNat 8 $vS) (by simp)
        rfl (by decide +kernel)) (by decide +kernel))
    | _ => throwError "xjstep: the first instruction byte is not closed"
  let gs ← Tactic.run g do
    let lemS := mkIdent `SafeJIT.X86.Sep.stepS_cycle
    evalTactic (← `(tactic| refine $lemS $notSys $lamS ?_))
    let rflP ← `(Lean.Parser.Tactic.rcasesPatLo| $(mkIdent `rfl):ident)
    evalTactic (← `(tactic| rintro $fTmp:ident evs ⟨$[$pats],*, $rflP⟩))
    evalTactic (← `(tactic| refine ⟨?μ', ?_, ?_⟩))
  let live ← gs.filterM fun g => do
    let t ← whnfR (← g.getType)
    return !(← g.isAssigned) && !t.isConstOf ``Mem
  let [gserve, gk] := live
    | throwError "xjstep: unexpected goals after the step: {gs}"
  -- Serve the fetches.
  let mut gsv := gserve
  for (k, n) in fetches do
    let hw ← hwTac k n
    let kS := Syntax.mkNumLit (toString k)
    let nS := Syntax.mkNumLit (toString n)
    let litS ← if (leValO bs k n).isSome then do
        let l ← preList (bs.extract k (k + n)) n
        pure (some (← Term.exprToSyntax l))
      else pure none
    let gs ← Tactic.run gsv do
      if let some litS := litS then
        if k == 0 then
          evalTactic (← `(tactic| refine serves_cons_ifetch
            (xj_ldL0 $hcodeS $hfitS $hsLS $nS $litS (by simp) rfl (by decide +kernel))
            (xj_ex0 $hcodeS $hfitS $hsLS $nS (by simp)) ?_))
        else
          evalTactic (← `(tactic| refine serves_cons_ifetch
            (xj_ldL $hcodeS $hfitS $hsLS $kS $nS $litS (by simp) rfl (by decide +kernel))
            (xj_exk $hcodeS $hfitS $hsLS $kS $nS (by simp)) ?_))
      else if k == 0 then
        evalTactic (← `(tactic| refine serves_cons_ifetch
          (xj_ld0 $hcodeS $hfitS $hsLS $nS (by simp) $hw) (xj_ex0 $hcodeS $hfitS $hsLS $nS (by simp)) ?_))
      else
        evalTactic (← `(tactic| refine serves_cons_ifetch
          (xj_ldk $hcodeS $hfitS $hsLS $kS $nS (by simp) $hw)
          (xj_exk $hcodeS $hfitS $hsLS $kS $nS (by simp)) ?_))
    let [g'] := gs | throwError "xjstep: cannot serve the fetch at {k}: {gs}"
    gsv := g'
  let rest ← serve hcodeS gsv
  let gk ← gk.withContext do
    let mut gk := gk
    let lctx ← getLCtx
    let pairs := (hypNames.map fun s => (Name.mkSimple (s ++ "'"), Name.mkSimple s)).push
      (fName.appendAfter "'", fName)
    for d in lctx do
      if let some (_, fin) := pairs.find? (·.1 == d.userName) then
        gk ← gk.rename d.fvarId fin
    pure gk
  let sty ← instantiateMVars (← gserve.getType)
  let μ' ← whnfR (sty.getArg! 2)
  let (gk, codeIds) ← gk.withContext do
    let mut gk := gk
    let mut ids : Array Ident := #[]
    unless μ' == μ do
      let nm ← hcode.fvarId!.getUserName
      let val ← mkAppM ``codeSeg_loaded_serves #[mkMVar gserve, hcode]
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
          ← `(vector_set!_set!), ← `(vector_set_eq_set!), ← `(vector_replicate_getElem!),
          ← `(Nat.reduceAdd), ← `(Nat.reduceMod), ← `(bv_ofNat_add_one),
          ← `(BitVec.sub_zero), ← `(BitVec.reduceSub), ← `(gpr8_eq), ← `(gpr8h_eq),
          ← `(setWidth_setWidth_byte), ← `(BitVec.and_self), ← `(BitVec.or_self),
          ← `(jpc_one), ← `(jpc_2), ← `(jpc_3), ← `(jpc_4), ← `(jpc_5), ← `(jpc_6), ← `(jpc_7),
          ← `(jpc_8), ← `(xj_jpc_9), ← `(xj_jpc_10), ← `(xj_jpc_11), ← `(xj_jpc_12), ← `(Nat.add_assoc)] ++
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
    gs.flatMapM fun g => g.withContext do
      let lctx ← getLCtx
      let news := newNames.filterMap fun h => (lctx.findFromUserName? h).map (·.toExpr)
      let gs ← closeStepS g news
      gs.flatMapM fun g => simpOn g #[] true
  let side' ← side.toList.flatMapM fun g => simpOn g #[] true
  let rest' ← rest.flatMapM fun g => simpOn g #[] true
  replaceMainGoal (side' ++ rest' ++ gks)
  return (side.size, newNames, L)

/-- Find and run the bridge lemma for the instruction at the head of `hs`. -/
def jstepAuto (args : Array Syntax) (hsE : Lean.Expr) : TacticM (Array Name × Nat) := do
  let g ← getMainGoal
  let bs ← g.withContext do
    let hsTy ← whnfR (← instantiateMVars (← inferType hsE))
    unless hsTy.isAppOfArity ``JSeg 3 do throwError "xjstep: not a `JSeg` hypothesis: {hsTy}"
    jbytes (hsTy.getArg! 2) #[]
  let cands ← (← bridgeLemmas).filterM fun c => jbytesMatch c bs
  let s0 ← saveState
  let mut best? : Option (Nat × Name × Tactic.SavedState × Array Name × Nat) := none
  let mut errs : Array MessageData := #[]
  for c in cands do
    try
      let (n, news, L) ← withoutRecover <| jstepWith c args hsE
      let s ← saveState
      if best?.all (n < ·.1) then best? := some (n, c, s, news, L)
      s0.restore (restoreInfo := true)
      if n == 0 then break
    catch ex =>
      errs := errs.push m!"{c}: {ex.toMessageData}"
      s0.restore (restoreInfo := true)
  let some (_, _, s, news, L) := best? |
    throwError "xjstep: no bridge lemma applies (bytes {bs.toList.take 8 |>.map (·.1)}); \
      tried {cands}: {errs}"
  s.restore (restoreInfo := true)
  return (news, L)

end XJStepTac

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep.StepTac
open Lean Meta Elab Tactic
open SafeJIT.X86.StepTac SafeJIT.X86.Jit.XJStepTac

syntax (name := xjstepStx) "xjstep " ident ident (" with " ident (" writes " term:max)?)?
  (ppSpace colGt Lean.Parser.Term.namedArgument)* : tactic

@[tactic xjstepStx] def evalXJStep : Tactic := fun stx => do
  let hc : Ident := ⟨stx[1]⟩
  let hs : Ident := ⟨stx[2]⟩
  let w := stx[3]
  let hd? : Option Ident := if w.getNumArgs > 0 then some ⟨w[1]⟩ else none
  let ds'? : Option Term :=
    if w.getNumArgs > 0 && w[2].getNumArgs > 0 then some ⟨w[2][1]⟩ else none
  let args := stx[4].getArgs
  let fName ← goalRegsName (← getMainGoal)
  let fId := mkIdent fName
  match hd?, ds'? with
  | none, _ => evalTactic (← `(tactic| iapply (wp_step ?hS) $$ $hc:ident))
  | some hd, none => evalTactic (← `(tactic| iapply (wp_step_r ?hS) $$ $hc:ident $hd:ident))
  | some hd, some ds' =>
    evalTactic (← `(tactic| iapply (wp_step_w _ $ds' ?hlen ?hS) $$ $hc:ident $hd:ident))
  let gs ← getGoals
  let some gS ← gs.findM? fun g => return (← g.getTag).eraseMacroScopes == `hS
    | throwError "xjstep: no `hS` goal"
  let gLen? ← gs.findM? fun g => return (← g.getTag).eraseMacroScopes == `hlen
  let some gK ← gs.findM? fun g => do
      return (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity
        ``Iris.ProofMode.Entails' 4
    | throwError "xjstep: no continuation"
  let lenGs ← match gLen? with
    | some g => do
      match ← tryOn g (evalTactic (← `(tactic| first | rfl | (simp; done) | fail))) with
      | some [] => pure []
      | _ => pure [g]
    | none => pure []
  setGoals [gS]
  let ids := [`μ, `os, `hcode] ++ (if hd?.isSome then [`hdat, `hfit', `huser] else [])
  let ids := ids.toArray.map mkIdent
  evalTactic (← `(tactic| intro $ids*))
  let hsE ← (← getMainGoal).withContext do elabTerm hs none
  let (news, L) ← jstepAuto args hsE
  let side ← getGoals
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
  -- The rest of the bytes.
  let g ← getMainGoal
  let g ← g.withContext do
    let hsE ← elabTerm hs none
    let hsTy ← whnfR (← instantiateMVars (← inferType hsE))
    let bs ← jbytes (hsTy.getArg! 2) #[]
    let pre ← preList bs L
    let tail := bs[L - 1]!.2.2
    let hsP ← mkExpectedTypeHint hsE (mkApp3 (mkConst ``SafeJIT.X86.Jit.JSeg) (hsTy.getArg! 0)
      (hsTy.getArg! 1) (← mkAppM ``HAppend.hAppend #[pre, tail]))
    let v ← mkAppM ``SafeJIT.X86.Jit.xj_seg_drop #[pre, tail, hsP]
    let (_, g) ← g.note `hs_new v
    pure g
  setGoals [g]
  evalTactic (← `(tactic| clear $hs:ident))
  let g ← getMainGoal
  let g ← g.withContext do
    let some d := (← getLCtx).findFromUserName? `hs_new | throwError "xjstep: lost hs"
    g.rename d.fvarId hs.getId
  setGoals [g]
  evalTactic (← `(tactic| simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
    Nat.add_assoc, List.append_eq, List.nil_append] at $hs:ident))
  let k ← getGoals
  setGoals (side ++ lenGs ++ k)

end SafeJIT.X86.Sep.StepTac
