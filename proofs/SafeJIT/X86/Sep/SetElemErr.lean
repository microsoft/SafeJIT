import SafeJIT.X86.Sep.SetElemBase

set_option linter.unusedSectionVars false
/-! The error paths of `rt_set_elem`: the two `RangeError`s and `null[i] = v`'s `TypeError`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The 196 words below `sp - 48` that `js_error` needs, out of `to_number`'s block. -/
theorem se_js {sp : Addr} {nj : Nat} (_hsl : 8 * seWx nj ≤ sp.toNat) :
    slots (sp - 48 - BitVec.ofNat 64 (8 * tnWx nj)) (tnWx nj) ⊢ slots (sp - 48 - 1568) 196 := by
  have h := slots_split (a := sp - 48 - BitVec.ofNat 64 (8 * tnWx nj)) (b := sp - 48 - 1568)
    (tnWx nj - 196) 196 (by unfold tnWx tsWx; bv_omega)
  rw [Nat.sub_add_cancel (by unfold tnWx tsWx; omega)] at h
  iintro H
  ihave ⟨-, H⟩ := h.1 $$ H
  iexact H

/-- The `va_list` read of `seErrPre ++ "%s"`'s `%s` (RSI). -/
theorem seErr_vaF {R : List (BitVec 64)} {a : BitVec 64} (ha : R.getD 1 0 = a) :
    VaF R [] (seErrPre ++ [37, 115]) ⟨8, 48, 0⟩ [a] := by
  have hq : parseDir [(115 : Byte)] =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := [] } := by rfl
  refine pl_vaF_lits _ (by decide +kernel) (VaF.dir _ _ ⟨16, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · rw [hq]; simp [vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using ha
  · rw [hq]; simp [Dir.hasArg, Dir.isInt, Dir.nargs]
  · rw [hq]; simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
    exact VaF.nil _ _

omit G in
/-- `seErrPre ++ "%s"` with the receiver's type name (as on RV64). -/
theorem seErr_fmt (a : Addr) (args : List (BitVec 64)) (s : List Byte) {dq : DFrac} {pm : Perm}
    (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s) :
    FmtS (seErrPre ++ [37, 115]) (a :: args) [⟨a, dq, pm, s⟩] (seErrPre.length + (s.length + 0)) := by
  have hp : parseDir [115#8] =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := [] } := by rfl
  refine FmtS.lits _ (by decide +kernel) ?_
  refine (show [(⟨a, dq, pm, s⟩ : StrR)] = [⟨a, dq, pm, s⟩] ++ [] from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hp, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  · simp only [hp, Dir.hasArg, Dir.isInt, Dir.nargs]
    exact FmtS.nil _

theorem seErr_msg {pm : Perm} : rtCtx pm ⊢ bytesQ 0x418ae0#64 .discard pm ((seErrPre ++ [37, 115]) ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem seIdx_msg {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x418b08#64 .discard pm (sb "RangeError: unsupported array index" ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem seBig_msg {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x418b30#64 .discard pm (sb "RangeError: array index too large" ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds js_error_spec.Stmt] [SafeJIT.Holds js_error_lit.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407cf7`/`0x407e09`: a `RangeError` with the literal message at `msg`. Never returns. -/
theorem se_cst {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat} {pm : Perm} {f : Regs}
    {pc msg : Addr} {fs : List Byte}
    (hpc : (pc = 0x407cf7#64 ∧ msg = 0x418b08#64) ∨ (pc = 0x407e09#64 ∧ msg = 0x418b30#64))
    (hm : rtCtx pm ⊢ bytesQ msg .discard pm (fs ++ [0])) (h0 : 0 ∉ fs) (hp : 37 ∉ fs)
    (hfs : fs.length < 2 ^ 64)
    (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = pc) (h4 : (f .GPR)[4]! = sp - 40) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407c50#64 seElCode -∗
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ rtWorld -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc Hs HW
  ihave %hpm := rtCtx_pm $$ HC
  ihave #Hm := hm $$ HC
  ihave ⟨A, B⟩ := (se_split hsl).1 $$ Hs
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  ihave A := se_js hsl $$ A
  generalize hF : f .GPR = F0 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = pc + 12 := ⟨_, rfl⟩
  rcases hpc with ⟨rfl, hmsg⟩ | ⟨rfl, hmsg⟩
  all_goals
    xstep Hc
    have e1 := hgpr
    xstep Hc
    have e2 := hgpr
    have hs48 : (f .GPR)[4]! - 8 = sp - 48 := by
      simp (disch := decide) only [hgpr, e1, vector_set!_getElem!_ne, h4]; bv_omega
    generalize hG1 : f .GPR = G1 at *
    xstep Hc with B writes (bytesOf 8 ra1)
    all_goals pl_noniris (try (rw [hs48]))
    all_goals pl_noniris (try (subst hra1; mside))
    rw [bytesOf_qword ra1]
    have h4c : (f .GPR)[4]! = sp - 48 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs48]
    have h7c : (f .GPR)[7]! = msg := by
      rw [hgpr, hmsg]; simp (disch := decide) only [e2, vector_set!_getElem!_ne,
        vector_set!_getElem!_self]
    unfold rtWorld
    icases HW with ⟨%os, Hos, HSt, -, -, -, Hb, Hd, -⟩
    have M := js_error_lit' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
      (os := os) (pf := pm) (dqf := .discard) (fs := fs) hcfg hrip rfl
    rw [h4c, h7c] at M
    iapply M (by bv_omega) (by unfold seWx tnWx tsWx at hsl; bv_omega) hpm h0 hp hfs
      $$ HC A Hos HSt Hm Hb Hd HΦ B

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x407df5`: `null[i] = v` or `undefined[i] = v`: a `TypeError` naming the receiver's type.
Never returns. -/
theorem se_tyErr {E : CoPset} {Φ : Byte → IP} {sp : Addr} {nj : Nat} {pm : Perm} {f : Regs}
    {a : BitVec 64}
    (hcfg : Cfg f) (hsl : 8 * seWx nj ≤ sp.toNat) (hal : sp.toNat % 16 = 8)
    (hrip : f .RIP = 0x407df5#64) (h4 : (f .GPR)[4]! = sp - 40) (h7 : (f .GPR)[7]! = a)
    (hv : a = 0xfffa000000000002#64 ∨ a = 0xfffa000000000003#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ codeAt 0x407c50#64 seElCode -∗
      slots (sp - BitVec.ofNat 64 (8 * seWx nj)) (tnWx nj + 2) -∗ rtWorld -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hc Hs HW
  ihave #Ht := rtCtx_text $$ HC
  ihave #Htn := type_name_code $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨A, B⟩ := (se_split hsl).1 $$ Hs
  ihave ⟨⟨%w0, B⟩, -⟩ := slots_succ.1 $$ B
  rw [ptsN_eq_bytes 8 (sp - 48) w0]
  ihave A := se_js hsl $$ A
  generalize hF : f .GPR = F1 at *
  have hs8 : F1[4]! - 8 = sp - 48 := by rw [h4]; bv_omega
  have hs8' : F1[4]! - 8#64 = sp - 48 := by rw [h4]; bv_omega
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x407dfa#64 := ⟨_, rfl⟩
  xstep Hc with B writes (bytesOf 8 ra2)
  all_goals pl_noniris (try (rw [hs8]))
  all_goals pl_noniris (try (rw [hs8']))
  all_goals pl_noniris (try (subst hra2; mside))
  rw [bytesOf_qword ra2]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = a := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  iapply (tyn_nullish (pm := rwPerm) (dq := .own 1) hcfg hrip rfl h4c rfl (by rw [h7c]; exact hv)) $$ Htn B
  iintro %f %⟨hc2, hr2, h42, h02, hk2⟩ B
  rw [h7c] at h02
  clear hrip hcfg hgpr h7c h4c hk2
  rw [hra2] at hr2
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  have hs16 : (f .GPR)[4]! - 8 = sp - 48 := by
    simp (disch := decide) only [hgpr, e1, e2, vector_set!_getElem!_ne, h42]
    bv_omega
  rw [← bytesOf_qword ra2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x407e09#64 := ⟨_, rfl⟩
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with B writes (bytesOf 8 ra3)
  all_goals pl_noniris (try (rw [hs16]))
  all_goals pl_noniris (try (subst hra3; mside))
  rw [bytesOf_qword ra3]
  have h4c : (f .GPR)[4]! = sp - 48 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7c : (f .GPR)[7]! = 0x418ae0#64 := by
    simp (disch := decide) only [hgpr, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = tynN a := by
    simp (disch := decide) only [hgpr, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self, h02]
  ihave #HT := (rtCtx_ro.trans (tynN_ro a)) $$ HC
  ihave ⟨%s, %⟨ha, h37, hsl'⟩, %h0s, HT2⟩ := (show tyName pm (tynN a) ⊢ iprop(∃ s : List Byte,
    ⌜tynN a ≠ 0 ∧ (37 : Byte) ∉ s ∧ s.length < 2 ^ 32⌝ ∗ ⌜(0 : Byte) ∉ s⌝ ∗
    bytesQ (tynN a) .discard pm (s ++ [0])) from .rfl) $$ HT
  ihave #Hm := seErr_msg $$ HC
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, -, -, -, Hb, Hd, -⟩
  have M := js_error_spec' (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (os := os) (pf := pm) (po := pm) (dqf := .discard) (dqo := .discard) (fs := seErrPre ++ [37, 115])
    (O := []) (ss := [⟨tynN a, .discard, pm, s⟩]) (args := [(f .GPR)[6]!]) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; unfold seWx tnWx tsWx at hsl; bv_omega) hpm hpm
    (by decide +kernel) (by decide +kernel)
    (fun R hR => seErr_vaF (hR.2.1 1 (by decide) (by decide)))
    ⟨_, by rw [h6c]; exact seErr_fmt _ _ s ha hpm h0s, by simp only [seErrPre, sb]; simp; omega⟩
  rw [h4c, h7c] at M
  iapply M $$ HC A Hos HSt Hm [] [HT2] Hb Hd HΦ B
  · simp only [argsAt]; iempintro
  · simp only [strsAt]
    isplitl [HT2]; · iexact HT2
    iempintro

end heap
end SafeJIT.X86.Sep
