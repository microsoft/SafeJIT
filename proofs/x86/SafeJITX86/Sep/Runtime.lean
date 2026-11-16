import SafeJITX86.Sep.Intf.Runtime
import SafeJITX86.Sep.MathBase

set_option linter.unusedSectionVars false
/-! The runtime's helpers in separation logic: `mk_number`, the out-of-memory exit
`xrealloc.part.0`, `xmalloc` and `xrealloc`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def mkNumberCode : List Byte :=
  [0x66, 0x0f, 0x2f, 0x05, 0xf8, 0xd3, 0x00, 0x00, 0x72, 0x56, 0xf2, 0x0f, 0x10, 0x0d, 0xf6, 0xd3,
   0x00, 0x00, 0x66, 0x0f, 0x2f, 0xc8, 0x72, 0x21, 0xf2, 0x0f, 0x2c, 0xc0, 0x66, 0x0f, 0xef, 0xc9,
   0xf2, 0x0f, 0x2a, 0xc8, 0x66, 0x0f, 0x2e, 0xc8, 0x7a, 0x0f, 0x75, 0x0d, 0x85, 0xc0, 0x75, 0x48,
   0x66, 0x0f, 0x50, 0xd0, 0x83, 0xe2, 0x01, 0x74, 0x3f, 0x48, 0xba, 0xff, 0xff, 0xff, 0xff, 0xff,
   0xff, 0xf8, 0xff, 0x66, 0x48, 0x0f, 0x7e, 0xc0, 0x48, 0x39, 0xc2, 0x48, 0xba, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0xf8, 0x7f, 0x48, 0x0f, 0x42, 0xc2, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x66, 0x0f, 0x2e, 0xc0, 0x7b, 0xd3, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xf8, 0x7f,
   0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xf9, 0xff, 0x89, 0xc0, 0x48, 0x09, 0xd0, 0xc3]

variable [G : EngineGS]

theorem mk_number_code : textCode ⊢ codeAt 0x4061e0#64 mkNumberCode := textCode_code (by decide +kernel)

/-! ## `mk_number` -/

theorem isNum_canon (x : BitVec 64) : IsNum (if BitVec.ofBool ((18444773748872577023#64).usubOverflow x) =
    1#1 then 9221120237041090560#64 else x) := by
  unfold IsNum; left
  by_cases h : (18444773748872577023#64).usubOverflow x = true
  · rw [if_pos (by simp [h])]; decide
  · rw [if_neg (by simp [h])]; simp only [BitVec.usubOverflow, decide_eq_true_eq] at h; bv_omega

/-- At `pc` inside `mk_number`, with RSP and the callee-saved registers as on entry, it
returns a number. -/
abbrev mkAt (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (pc : Addr) : IP :=
  iprop(∀ f, ⌜Cfg f ∧ f .RIP = pc ∧ MInv Gr (f .GPR)⌝ -∗ bytesQ Gr[4]! dq' pm' (qword ra) -∗
    retK E Φ Gr[4]! ra dq' pm' Gr (fun f' => iprop(⌜IsNum (f' .GPR)[0]!⌝)) -∗
    WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

set_option hygiene false in
/-- Return `v` from `mk_number`. -/
macro "mkexit" : tactic => `(tactic| (
  xstep Hc with Hr (v := ra)
  · rw [hI.2.1]; exact hdat.load8 hfit
  · rw [hI.2.1]; simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hx := MInv.xret hI hcfg hrip hgpr
  iapply K $$ %f %hx [] Hr
  ipureintro))

section
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {Gr : Vector (BitVec 64) 16}

set_option maxHeartbeats 4000000 in
/-- `0x406219`: canonicalize a NaN. -/
theorem mk_canon (hpr' : pm'.r = true) :
    codeAt 0x4061e0#64 mkNumberCode ⊢ mkAt E Φ ra dq' pm' Gr 0x406219#64 := by
  iintro #Hc %f %⟨hcfg, hrip, hI⟩ Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc (b := (0 : BitVec 8) + (0xc0 : BitVec 8))
  xstep Hc
  xstep Hc
  xstep Hc
  have hn : IsNum (f .GPR)[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact isNum_canon _
  minv
  generalize hG1 : f .GPR = G1 at *
  mkexit
  rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hn

set_option maxHeartbeats 4000000 in
/-- `0x406258`: an int32-valued number. -/
theorem mk_int (hpr' : pm'.r = true) :
    codeAt 0x4061e0#64 mkNumberCode ⊢ mkAt E Φ ra dq' pm' Gr 0x406258#64 := by
  iintro #Hc %f %⟨hcfg, hrip, hI⟩ Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hn : IsNum (f .GPR)[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
    unfold IsNum; right; bv_decide
  minv
  generalize hG1 : f .GPR = G1 at *
  mkexit
  rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hn

set_option maxHeartbeats 4000000 in
/-- `0x406240`: out of the low range: NaN or `-inf`-ish values. -/
theorem mk_low (hpr' : pm'.r = true) :
    codeAt 0x4061e0#64 mkNumberCode ⊢ mkAt E Φ ra dq' pm' Gr 0x406240#64 := by
  iintro #Hc %f %⟨hcfg, hrip, hI⟩ Hr K
  xstep Hc (b := (0 : BitVec 8) + (0xc0 : BitVec 8))
  minv
  xstep Hc
  minv
  split at hrip
  · ihave H := mk_canon hpr' $$ Hc
    iapply H $$ %f %⟨hcfg, hrip, hI⟩ Hr K
  generalize hG : f .GPR = G0 at *
  xstep Hc
  have hn : IsNum (f .GPR)[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; unfold IsNum; left; decide
  minv
  generalize hG1 : f .GPR = G1 at *
  mkexit
  rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hn

end

set_option maxHeartbeats 8000000 in
spec_holds mk_number_spec := by
  replace hrip : f .RIP = 0x4061e0#64 := hrip
  iintro #Ht #⟨Hm0, Hm1⟩ Hr K
  ihave #Hc := mk_number_code $$ Ht
  have hI := MInv.rfl' (f .GPR)
  generalize hG : f .GPR = Gr at *
  rw [ptsN_eq_bytes 8 0x4135e0#64, ptsN_eq_bytes 8 0x4135e8#64]
  xstep Hc with Hm0 (b := (0 : BitVec 8) + (0x05 : BitVec 8))
    (d := (0 : BitVec 32) + (0xd3f8 : BitVec 32))
    (v := leBytes 8 fun j => (bytesOf 8 (0xc1e0000000000000#64 : BitVec (8 * 8))).getD j 0)
  · simpa using hdat.load hfit (n := 8) (off := 0) (by simp [bytesOf])
  · simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [bytesOf])
  minv
  xstep Hc
  minv
  split at hrip
  · ihave H := mk_low hpr' $$ Hc
    iapply H $$ %f %⟨hcfg, hrip, hI⟩ Hr K
  xstep Hc with Hm1 (b := (0 : BitVec 8) + (0x0d : BitVec 8))
    (d := (0 : BitVec 32) + (0xd3f6 : BitVec 32))
    (v := leBytes 8 fun j => (bytesOf 8 (0x41dfffffffc00000#64 : BitVec (8 * 8))).getD j 0)
  · simpa using hdat.load hfit (n := 8) (off := 0) (by simp [bytesOf])
  · simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [bytesOf])
  minv
  repeat' first
    | (guard_hyp hrip : f .RIP = 0x406219#64
       ihave H := mk_canon hpr' $$ Hc
       iapply H $$ %f %⟨hcfg, hrip, hI⟩ Hr K)
    | (guard_hyp hrip : f .RIP = 0x406258#64
       ihave H := mk_int hpr' $$ Hc
       iapply H $$ %f %⟨hcfg, hrip, hI⟩ Hr K)
    | msse 0xc8
    | msse 0xc0
    | msse 0xc9
    | msse 0xd0
    | mstep

end SafeJIT.X86.Sep
