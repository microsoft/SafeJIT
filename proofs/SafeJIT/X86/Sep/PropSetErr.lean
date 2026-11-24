import SafeJIT.X86.Sep.PropSetBase
import SafeJIT.Sep.Model.SetElem

set_option linter.unusedSectionVars false
/-! The error path of `rt_set_prop` (`0x40835e`, `null`/`undefined` receiver). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `" (setting '"` -/
def spErrMid : List Byte := sb " (setting '"

/-- The format string after its first `%s`. -/
def spErrT : List Byte := spErrMid ++ 37 :: 115 :: geErrPost

/-- The format string at `0x418b98`. -/
def spErrF : List Byte := seErrPre ++ 37 :: 115 :: spErrT

/-- `spErrF` with a `%s` for a property name, which may be null (as on RV64). -/
theorem spErr_fmt (a b : Addr) (args : List (BitVec 64)) (s : List Byte) (ss2 : List StrR) (l2 : Nat)
    {dq : DFrac} {pm : Perm} (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s)
    (hd : DirS (115#8 :: geErrPost) (b :: args) ss2 l2) :
    FmtS spErrF (a :: b :: args) (⟨a, dq, pm, s⟩ :: ss2)
      (seErrPre.length + (s.length + (spErrMid.length + (l2 + (geErrPost.length + 0))))) := by
  have hq : parseDir (115#8 :: spErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := spErrT } := by rfl
  have hp : parseDir ((115 : Byte) :: spErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := spErrT } := by rfl
  unfold spErrF
  refine FmtS.lits seErrPre (by decide +kernel) ?_
  refine (show (⟨a, dq, pm, s⟩ :: ss2 : List StrR) = [⟨a, dq, pm, s⟩] ++ ss2
    from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hq, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  simp only [hp, Dir.hasArg, Dir.isInt, Dir.nargs]
  unfold spErrT
  refine FmtS.lits spErrMid (by decide +kernel) ?_
  rw [show ss2 = ss2 ++ [] by simp]
  refine FmtS.dir _ _ _ _ _ _ (by simpa using hd) ?_
  simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
  exact FmtS.lits geErrPost (by decide +kernel) (FmtS.nil _)

variable [G : EngineGS]

/-- The `va_list` reads of `spErrF`'s two `%s` (RSI and RDX). -/
theorem spErr_vaF {R : List (BitVec 64)} {a b : BitVec 64} (ha : R.getD 1 0 = a)
    (hb : R.getD 2 0 = b) : VaF R [] spErrF ⟨8, 48, 0⟩ [a, b] := by
  have hq : parseDir ((115 : Byte) :: spErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := spErrT } := by rfl
  have hp : parseDir ((115 : Byte) :: geErrPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrPost } := by rfl
  unfold spErrF
  refine pl_vaF_lits _ (by decide +kernel) (VaF.dir _ _ ⟨16, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · rw [hq]; simp [vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using ha
  · rw [hq]; simp [Dir.hasArg, Dir.isInt, Dir.nargs]
  · rw [hq]; simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
    unfold spErrT
    refine pl_vaF_lits _ (by decide +kernel) (VaF.dir _ _ ⟨24, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
    · rw [hp]; simp [vaTake, vaNext, dirCls, Dir.hasArg, Dir.isInt, Dir.nargs]
      simpa using hb
    · rw [hp]; simp [Dir.hasArg, Dir.isInt, Dir.nargs]
    · rw [hp]; simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
      rw [← List.append_nil geErrPost]
      exact pl_vaF_lits _ (by decide +kernel) (VaF.nil _ _)

/-- `"TypeError: Cannot set properties of %s (setting '%s')"` at `0x418b98`. -/
theorem spErr_msg {pm : Perm} : rtCtx pm ⊢ bytesQ 0x418b98#64 .discard pm (spErrF ++ [0]) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem sp_pna : (propNamesA : Addr) = 0x43d340#64 := rfl

theorem sp_shl3 (n : Nat) (h : n < 2 ^ 32) : BitVec.ofNat 64 n <<< 3#2 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  try rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds js_error_spec.Stmt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x40835e`: `rt_set_prop` on `null`/`undefined` (RDI): throws, never returns. -/
theorem sp_err {E : CoPset} {Φ : Byte → IP} {f : Regs} {S : Addr} {pm : Perm} {n : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40835e#64) (h4 : (f .GPR)[4]! = S - 56)
    (hal : S.toNat % 16 = 8) (hsl : 1640 ≤ S.toNat)
    (hv : (f .GPR)[7]! = 0xfffa000000000002#64 ∨ (f .GPR)[7]! = 0xfffa000000000003#64) :
    ⊢ □ rtCtx pm -∗ □ propName n -∗ ptsN ((f .GPR)[6]! + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
      slots (S - 1632) 198 -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #Hpn Hn Hs HW HΦ
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := sp_code $$ Ht
  ihave #Htn := type_name_code $$ Ht
  ihave %hpm := rtCtx_pm $$ HC
  generalize hG : f .GPR = G0 at *
  unfold propName
  icases Hpn with ⟨%nm, %hn, #Hpa, #Hg⟩
  unfold gName
  icases Hg with ⟨%pn, %t, %hpn, #Hts⟩
  ihave ⟨Hs, Hf⟩ := (slots_split (a := S - 1632) (b := S - 64) 196 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hf
  rw [ptsN_eq_bytes 4 (G0[6]! + 16#64)]
  xstep Hc with Hn (v := BitVec.ofNat 32 n)
  gside
  have e2 := hgpr
  have hpa : BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 3#2 + 4444992#64 =
      propNamesA + BitVec.ofNat 64 (8 * n) := by
    rw [show BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n by
      apply BitVec.eq_of_toNat_eq; simp; omega]
    rw [sp_shl3 _ (by omega), BitVec.add_comm, sp_pna]
  rw [ptsN_eq_bytes 8 (propNamesA + _), bytesOf_qword]
  xstep Hc with Hpa (v := nm)
  all_goals pl_noniris (try (rw [hpa]))
  all_goals pl_noniris (try (exact hdat.load8 hfit))
  all_goals pl_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals pl_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  have e3 := hgpr
  have hs64 : (f .GPR)[4]! - 8 = S - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    bv_omega
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40836e#64 := ⟨_, rfl⟩
  rw [ptsN_eq_bytes 8 (S - 64) w0]
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals pl_noniris (try (rw [hs64]))
  all_goals pl_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs64]
  have h7c : (f .GPR)[7]! = G0[7]! := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have h1c : (f .GPR)[1]! = nm := by
    rw [hgpr, e3]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear e2 e3 hs64
  iapply (tyn_nullish (pm := rwPerm) (dq := .own 1) hcfg hrip rfl h4c rfl (by rw [h7c]; exact hv)) $$ Htn H0
  iintro %f %⟨hc2, hr2, h42, h02, hk2⟩ H0
  rw [h7c] at h02
  have h12 : (f .GPR)[1]! = nm := by rw [hk2 1 (by decide) (by decide) (by decide), h1c]
  clear hrip hcfg hgpr hzf hsf hpf hcf hof hzmm h7c h1c h4c hk2
  rw [hra1] at hr2
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  gfix
  have e4 := hgpr
  have hs64 : (f .GPR)[4]! - 8 = S - 64 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h42]
    bv_omega
  rw [← bytesOf_qword ra1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x408380#64 := ⟨_, rfl⟩
  generalize hG3 : f .GPR = G3 at *
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals pl_noniris (try (rw [hs64]))
  all_goals pl_noniris (try (subst hra2; mside))
  rw [bytesOf_qword ra2]
  have h4c : (f .GPR)[4]! = S - 64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs64]
  have h7c : (f .GPR)[7]! = 0x418b98#64 := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    try rfl
  have h6c : (f .GPR)[6]! = tynN G0[7]! := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self, h02]
  have h2c : (f .GPR)[2]! = nm := by
    simp (disch := decide) only [hgpr, e4, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12]
  ihave #HT := (rtCtx_ro.trans (tynN_ro G0[7]!)) $$ HC
  ihave ⟨%s, %⟨ha, h37, hsl'⟩, %h0s, HT2⟩ := (show tyName pm (tynN G0[7]!) ⊢ iprop(∃ s : List Byte, ⌜tynN G0[7]! ≠ 0 ∧ (37 : Byte) ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜(0 : Byte) ∉ s⌝ ∗ bytesQ (tynN G0[7]!) .discard pm (s ++ [0])) from .rfl) $$ HT
  ihave ⟨%h0t, Htb⟩ := (show cstrQ nm .discard pn t ⊢ iprop(⌜(0 : Byte) ∉ t⌝ ∗ bytesQ nm .discard pn (t ++ [0]))
    from .rfl) $$ Hts
  iapply wp_cstr_len $$ Htb
  iintro %htl -
  ihave ⟨%ss2, %l2, %⟨hd, hl2⟩, H2s⟩ := gpName_str nm [] hpn $$ Hts
  ihave #Hm := spErr_msg $$ HC
  unfold rtWorld
  icases HW with ⟨%os, Hos, HSt, -, -, -, Hb, Hd, -⟩
  have M := js_error_spec' (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (os := os) (pf := pm) (po := pm) (dqf := .discard) (dqo := .discard) (fs := spErrF) (O := [])
    (ss := ⟨tynN G0[7]!, .discard, pm, s⟩ :: ss2) (args := [(f .GPR)[6]!, (f .GPR)[2]!]) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) hpm hpm
    (by decide +kernel) (by decide +kernel)
    (fun R hR => spErr_vaF (hR.2.1 1 (by decide) (by decide)) (hR.2.1 2 (by decide) (by decide)))
    ⟨_, by rw [h6c, h2c]; exact spErr_fmt _ _ [] s ss2 l2 ha hpm h0s hd, by
      simp only [seErrPre, spErrMid, geErrPost, sb]; simp; omega⟩
  rw [h4c, h7c, show S - 64 - 1568 = S - 1632 by bv_omega] at M
  iapply M $$ HC Hs Hos HSt Hm [] [HT2 H2s] Hb Hd HΦ H0
  · simp only [argsAt]; iempintro
  · simp only [strsAt]
    isplitl [HT2]; · iexact HT2
    iexact H2s

end heap

end SafeJIT.X86.Sep
