/-
The interpreter's entry errors: calling a non-function (`0x405d81`, a `TypeError` naming the
callee's type) and the call-depth/VM-stack overflow (`0x405da0`, a `RangeError`). Neither
returns.
-/
import SafeJITX86.Sep.ValueLen
import SafeJITX86.Sep.JsError
import SafeJITX86.Sep.InterpCode

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `"TypeError: "`. -/
def vbErrPre : List Byte := sb "TypeError: "
/-- `" is not a function"`. -/
def vbErrPost : List Byte := sb " is not a function"

def vbErrFs : List Byte := vbErrPre ++ 37 :: 115 :: vbErrPost

theorem vb_err_ro {pm : Perm} : roImg pm ⊢ bytesQ 0x412860#64 .discard pm (vbErrFs ++ [0]) :=
  roImg_bytes (by decide +kernel)

theorem vb_ovf_ro {pm : Perm} :
    roImg pm ⊢ bytesQ 0x412880#64 .discard pm (sb "RangeError: Maximum call stack size exceeded" ++ [0]) :=
  roImg_bytes (by decide +kernel)

theorem vb_err_vaF {R : List (BitVec 64)} {a : BitVec 64} (h : R.getD 1 0 = a) :
    VaF R [] vbErrFs ⟨8, 48, 0⟩ [a] := by
  unfold vbErrFs
  have hp : parseDir (115#8 :: vbErrPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := vbErrPost } := by rfl
  refine len_vaF_lits _ (by decide +kernel) (VaF.dir _ _ ⟨16, 48, 0⟩ _ ?_ ?_ (by decide) ?_)
  · simp [vaTake, vaNext, dirCls, hp, Dir.hasArg, Dir.isInt, Dir.nargs]
    simpa using h
  · simp [hp, Dir.hasArg, Dir.isInt, Dir.nargs]
  · simp only [hp, Dir.hasArg, Dir.isInt, Dir.nargs]
    exact len_vaF_lits vbErrPost (by decide +kernel) (VaF.nil _ _)

theorem vb_err_fmt (a : Addr) (s : List Byte) {dq : DFrac} {pm : Perm}
    (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s) :
    FmtS vbErrFs [a] [⟨a, dq, pm, s⟩]
      (vbErrPre.length + (s.length + (vbErrPost.length + 0))) := by
  unfold vbErrFs
  have hp : parseDir (115#8 :: vbErrPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := vbErrPost } := by rfl
  refine FmtS.lits _ (by decide +kernel) ?_
  refine (show [(⟨a, dq, pm, s⟩ : StrR)] = [⟨a, dq, pm, s⟩] ++ [] from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hp, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  · simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
    exact FmtS.lits vbErrPost (by decide +kernel) (FmtS.nil _)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds type_name_spec.Stmt] [SafeJIT.Holds js_error_spec.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt]

set_option maxRecDepth 100000

set_option maxHeartbeats 8000000 in
/-- `0x405d81`: the callee is not a function: `TypeError: <type> is not a function`. -/
theorem vb_tyerr {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x405d81#64) (hsp : (f .GPR)[4]! = sp)
    (hal : sp.toNat % 16 = 0) (hsl : 1576 + 8 ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (f .GPR)[7]! -∗ slots (sp - 1576) 197 -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #HC #Hv Hs HW HΦ
  ihave #HC2 := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from .rfl) $$ HC
  icases HC2 with ⟨%hpm, #Ht, #Hro⟩
  ihave #Hc := vcb_code $$ Ht
  ihave #HR := roImg_rt $$ Hro
  ihave #HF := roImg_fmt $$ Hro
  ihave #HB := vb_err_ro $$ Hro
  ihave ⟨Hs, H1⟩ := (slots_split (a := sp - 1576) (b := sp - 8) 196 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H1
  rw [ptsN_eq_bytes 8 (sp - 8) w1]
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x405d86#64 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4' : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7' : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have T := type_name_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    hcfg hrip rfl
  rw [h4', h7'] at T
  iapply T $$ HC Hv HW H1
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨#HT, HW⟩ H1
  rw [hra1] at hrip2
  clear hgpr T h4' h7'
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hs16 : (f2 .GPR)[4]! - 8 = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]; bv_omega
  have h6 : (f2 .GPR)[6]! = G2[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h7 : (f2 .GPR)[7]! = 0x412860#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x405d95#64 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 ra2)
  all_goals try (rw [hs16])
  all_goals try (subst hra2; mside)
  all_goals try (rw [← bytesOf_qword] at hdat; exact hdat.store (n := 8) (by simp) (by decide) _)
  all_goals try (rw [← bytesOf_qword] at hdat; rw [hra2]; exact hdat.store (n := 8) (by simp) (by decide) _)
  rw [bytesOf_qword ra2]
  have h4' : (f2 .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h6' : (f2 .GPR)[6]! = G2[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  have h7' : (f2 .GPR)[7]! = 0x412860#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  ihave ⟨%s, %⟨ha, h37, hsl'⟩, %h0s, HT⟩ := (show tyName pm G2[0]! ⊢ iprop(∃ s : List Byte, ⌜G2[0]! ≠ 0 ∧ 37 ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜0 ∉ s⌝ ∗ bytesQ G2[0]! .discard pm (s ++ [0])) from .rfl) $$ HT
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩
  have hlp : vbErrPre.length = 11 := by decide
  have hlq : vbErrPost.length = 18 := by decide
  have J := js_error_spec (E := E) (Φ := Φ) (os := os) (pm := pm) (pf := pm) (dqf := .discard)
    (fs := vbErrFs) (O := []) (dqo := .own 1) (po := rwPerm) (args := [G2[0]!])
    (ss := [⟨G2[0]!, .discard, pm, s⟩]) hcfg hrip
    (by rw [h4']; bv_omega) (by rw [h4']; bv_omega) hpm hpm rfl
    (by decide +kernel) (by decide +kernel)
    (fun R hR => vb_err_vaF (by
      have := hR.2.1 1 (by decide) (by decide)
      rw [← h6']; simpa using this))
    ⟨_, vb_err_fmt G2[0]! s ha hpm h0s, by rw [hlp, hlq]; omega⟩
  rw [h4', h7', show sp - 8 - (1568 : BitVec 64) = sp - 1576 by bv_omega] at J
  iapply J $$ Ht HF HR Hs Hos HS HB [] [HT] Hbn Hd HΦ
  · simp only [argsAt]; iempintro
  · simp only [strsAt]; isplitl; · iexact HT
    iempintro

set_option maxHeartbeats 8000000 in
/-- `0x405da0`: the VM stack or the call depth would overflow:
`RangeError: Maximum call stack size exceeded`. -/
theorem vb_ovf {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x405da0#64) (hsp : (f .GPR)[4]! = sp)
    (hal : sp.toNat % 16 = 0) (hsl : 1576 + 8 ≤ sp.toNat) :
    ⊢ □ rtCtx pm -∗ slots (sp - 1576) 197 -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #HC Hs HW HΦ
  ihave #HC2 := (show rtCtx pm ⊢ iprop(⌜pm.r = true⌝ ∗ textCode ∗ roImg pm) from .rfl) $$ HC
  icases HC2 with ⟨%hpm, #Ht, #Hro⟩
  ihave #Hc := vcb_code $$ Ht
  ihave #HB := vb_ovf_ro $$ Hro
  ihave ⟨Hs, H1⟩ := (slots_split (a := sp - 1576) (b := sp - 8) 196 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H1
  rw [ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc
  xstep Hc
  have hs8 : (f .GPR)[4]! - 8 = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
  have h7 : (f .GPR)[7]! = 0x412880#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x405dac#64 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4' : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7' : (f .GPR)[7]! = 0x412880#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, -, -, -, Hb, Hd, -⟩
  have M := js_error_lit' (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (pm := pm)
    (os := os) (pf := pm) (dqf := .discard) (fs := sb "RangeError: Maximum call stack size exceeded")
    hcfg hrip rfl
  rw [h4', h7', show sp - 8 - (1568 : BitVec 64) = sp - 1576 by bv_omega] at M
  iapply M (by bv_omega) (by bv_omega) hpm (by decide +kernel) (by decide +kernel) (by decide +kernel)
    $$ HC Hs Hos HS HB Hb Hd HΦ H1

end heap
end SafeJIT.X86.Sep
