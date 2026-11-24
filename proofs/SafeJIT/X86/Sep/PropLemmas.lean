import SafeJIT.X86.Sep.Value
import SafeJIT.X86.Sep.JsError
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.Sep.Model.PropGet

set_option linter.unusedSectionVars false
/-! Helpers shared by the property and element accessors (`rt_get_prop`, `rt_set_prop`,
`rt_get_elem`, `rt_set_elem`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

open Lean Elab Tactic in
/-- Run `t` unless the goal is an Iris entailment (the continuation of `xstep`). -/
elab "pl_noniris " t:tactic : tactic => do
  let g ← getMainGoal
  if (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
    pure ()
  else evalTactic t

/-- The name `type_name` gives `null` (`0xfffa000000000002`) and `undefined`. -/
def tynN (v : BitVec 64) : Addr := if v = 0xfffa000000000002#64 then 0x4180f5#64 else 0x4180fa#64

theorem tynN_ro {pm : Perm} (v : BitVec 64) : roImg pm ⊢ tyName pm (tynN v) := by
  unfold tynN; split
  · exact tyName_ro "null" (by decide +kernel)
  · exact tyName_ro "undefined" (by decide +kernel)

set_option maxHeartbeats 4000000 in
/-- `type_name` on `null` or `undefined`, stepped through: its callers rely on it leaving all
registers but RAX and RDX alone (GCC's interprocedural register allocation), which
`type_name_spec` does not say. -/
theorem tyn_nullish {E : CoPset} {Φ : Byte → IP} {f : Regs} {Gr : Vector (BitVec 64) 16}
    {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x406cf0#64) (hG : f .GPR = Gr) (h4 : Gr[4]! = sp)
    (hpm : pm.r = true) (hv : Gr[7]! = 0xfffa000000000002#64 ∨ Gr[7]! = 0xfffa000000000003#64) :
    ⊢ codeAt 0x406cf0#64 typeNameCode -∗ bytesQ sp dq pm (qword ra) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[4]! = sp + 8 ∧ (f' .GPR)[0]! = tynN Gr[7]! ∧
          ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → (f' .GPR)[i]! = Gr[i]!⌝ -∗ bytesQ sp dq pm (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hra K
  rcases hv with hv7 | hv7
  all_goals
    repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x406d72#64); xstep Hc)
    all_goals try (exfalso; generalize Gr[7]! = v at *; bv_decide)
  all_goals
    xstep Hc with Hra (v := ra)
    · simp (disch := decide) only [vector_set!_getElem!_ne, h4]; exact hdat.load8 hfit
    · simp (disch := decide) only [vector_set!_getElem!_ne, h4]
      simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])
    have hpost : Cfg f ∧ f .RIP = ra ∧ (f .GPR)[4]! = sp + 8 ∧ (f .GPR)[0]! = tynN Gr[7]! ∧
        ∀ i, i ≠ 0 → i ≠ 2 → i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
      refine ⟨hcfg, hrip, ?_, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
      · rw [hgpr, hv7]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, tynN]; decide
      · intro i h0 h2 h4'
        rw [hgpr]
        simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2),
          vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4')]
    iapply K $$ %f %hpost Hra

theorem pl_si_eq {m : AMem} {ns obs nt} :
    stateInterp (GF := EngineS) m ns obs nt = memInterp m := rfl

/-- A C string in memory is shorter than the user address space. -/
theorem wp_cstr_len {E : CoPset} {f : Regs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {p : Perm}
    {s : List Byte} :
    ⊢ bytesQ a dq p (s ++ [0]) -∗ (⌜s.length < 2 ^ 47⌝ -∗ bytesQ a dq p (s ++ [0]) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hb H
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, pl_si_eq]
  iintro %σ %ns %obs %obs' %nt Hσ
  unfold memInterp
  icases Hσ with ⟨%h, Hauth, %hok, Hos⟩
  ihave %hh := bytesQ_lookup (s ++ [0]) a $$ Hauth Hb
  have hfit := fits_of_user hok hh
  have hu : UserAddr (a + BitVec.ofNat 64 s.length) := hok.user _ _ (hh s.length (by simp))
  have hl : s.length < 2 ^ 47 := by
    simp only [UserAddr, SafeJIT.Proc.Sys.userTop] at hu
    simp at hfit
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := s.length) (by omega),
      Nat.mod_eq_of_lt (by omega)] at hu
    omega
  ispecialize H $$ %hl Hb %σ %ns %obs %obs' %nt
  iapply H
  iexists h
  iframe Hauth Hos
  ipureintro; exact hok

theorem pl_vaF_lits {R O : List (BitVec 64)} {t : List Byte} {c : VaCur} {args : List (BitVec 64)} :
    ∀ l : List Byte, 37 ∉ l → VaF R O t c args → VaF R O (l ++ t) c args
  | [], _, h => h
  | _ :: l, hl, h => VaF.lit _ _ _ _ (fun e => hl (e ▸ List.mem_cons_self ..))
      (pl_vaF_lits l (fun e => hl (List.mem_cons_of_mem _ e)) h)

/-- The `va_list` reads of `geErrF`'s two `%s` (RSI and RDX). -/
theorem gpErr_vaF {R : List (BitVec 64)} {a b : BitVec 64} (ha : R.getD 1 0 = a)
    (hb : R.getD 2 0 = b) : VaF R [] geErrF ⟨8, 48, 0⟩ [a, b] := by
  have hq : parseDir ((115 : Byte) :: geErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrT } := by rfl
  have hp : parseDir ((115 : Byte) :: geErrPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrPost } := by rfl
  unfold geErrF
  refine pl_vaF_lits _ (by decide +kernel) (VaF.dir _ _ ⟨16, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · rw [hq]; simp [vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using ha
  · rw [hq]; simp [Dir.hasArg, Dir.isInt, Dir.nargs]
  · rw [hq]; simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
    unfold geErrT
    refine pl_vaF_lits _ (by decide +kernel) (VaF.dir _ _ ⟨24, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
    · rw [hp]; simp [vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs]
      simpa using hb
    · rw [hp]; simp [Dir.hasArg, Dir.isInt, Dir.nargs]
    · rw [hp]; simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
      rw [← List.append_nil geErrPost]
      exact pl_vaF_lits _ (by decide +kernel) (VaF.nil _ _)

omit G in
/-- `geErrF` with a `%s` for a property name, which may be null (as on RV64). -/
theorem gpErr_fmt (a b : Addr) (args : List (BitVec 64)) (s : List Byte) (ss2 : List StrR) (l2 : Nat)
    {dq : DFrac} {pm : Perm} (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s)
    (hd : DirS (115#8 :: geErrPost) (b :: args) ss2 l2) :
    FmtS geErrF (a :: b :: args) (⟨a, dq, pm, s⟩ :: ss2)
      (geErrPre.length + (s.length + (geErrMid.length + (l2 + (geErrPost.length + 0))))) := by
  have hq : parseDir (115#8 :: geErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrT } := by rfl
  have hp : parseDir ((115 : Byte) :: geErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrT } := by rfl
  unfold geErrF
  refine FmtS.lits geErrPre (by decide +kernel) ?_
  refine (show (⟨a, dq, pm, s⟩ :: ss2 : List StrR) = [⟨a, dq, pm, s⟩] ++ ss2
    from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hq, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  simp only [hp, Dir.hasArg, Dir.isInt, Dir.nargs]
  unfold geErrT
  refine FmtS.lits geErrMid (by decide +kernel) ?_
  rw [show ss2 = ss2 ++ [] by simp]
  refine FmtS.dir _ _ _ _ _ _ (by simpa using hd) ?_
  simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
  exact FmtS.lits geErrPost (by decide +kernel) (FmtS.nil _)

/-- `"TypeError: Cannot read properties of %s (reading '%s')"` at `0x418aa8`. -/
theorem geErr_msg {pm : Perm} : rtCtx pm ⊢ bytesQ 0x418aa8#64 .discard pm (geErrF ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

end SafeJIT.X86.Sep
