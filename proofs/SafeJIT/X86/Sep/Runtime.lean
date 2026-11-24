import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.MathBase
import SafeJIT.X86.Sep.Intf.Realloc
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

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
  [0x66, 0x0f, 0x2f, 0x05, 0xf8, 0x32, 0x01, 0x00, 0x72, 0x56, 0xf2, 0x0f, 0x10, 0x0d, 0xf6, 0x32,
   0x01, 0x00, 0x66, 0x0f, 0x2f, 0xc8, 0x72, 0x21, 0xf2, 0x0f, 0x2c, 0xc0, 0x66, 0x0f, 0xef, 0xc9,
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
  rw [ptsN_eq_bytes 8 0x4194e0#64, ptsN_eq_bytes 8 0x4194e8#64]
  xstep Hc with Hm0 (b := (0 : BitVec 8) + (0x05 : BitVec 8))
    (d := (0 : BitVec 32) + (0x132f8 : BitVec 32))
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
    (d := (0 : BitVec 32) + (0x132f6 : BitVec 32))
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

def oomPartCode : List Byte :=
  [0x50, 0x58, 0xbf, 0xec, 0x83, 0x41, 0x00, 0xba, 0x0e, 0x00, 0x00, 0x00, 0xbe, 0x01, 0x00, 0x00,
   0x00, 0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x0d, 0x74, 0xc2, 0x01, 0x00, 0xe8, 0x6f, 0x49, 0x00,
   0x00, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8, 0x15, 0x59, 0x00, 0x00]
def xmallocCode : List Byte :=
  [0x48, 0x83, 0xec, 0x08, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x85, 0xff, 0x48, 0x0f, 0x44, 0xf8,
   0xe8, 0xdb, 0x3c, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x74, 0x05, 0x48, 0x83, 0xc4, 0x08, 0xc3, 0xbf,
   0xec, 0x83, 0x41, 0x00, 0xba, 0x0e, 0x00, 0x00, 0x00, 0xbe, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8b,
   0x0d, 0xeb, 0xbf, 0x01, 0x00, 0xe8, 0xe6, 0x46, 0x00, 0x00, 0xbf, 0x01, 0x00, 0x00, 0x00, 0xe8,
   0x8c, 0x56, 0x00, 0x00]
def xreallocCode : List Byte :=
  [0x48, 0x83, 0xec, 0x08, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x85, 0xf6, 0x48, 0x0f, 0x44, 0xf0,
   0xe8, 0xcb, 0x3e, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x74, 0x05, 0x48, 0x83, 0xc4, 0x08, 0xc3, 0xe8,
   0x1c, 0xfd, 0xff, 0xff]


theorem oom_part_code : textCode ⊢ codeAt 0x405ef0#64 oomPartCode := textCode_code (by decide +kernel)
theorem xmalloc_code : textCode ⊢ codeAt 0x406160#64 xmallocCode := textCode_code (by decide +kernel)
theorem xrealloc_code : textCode ⊢ codeAt 0x4061b0#64 xreallocCode := textCode_code (by decide +kernel)

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]

theorem slot_of_qword' {a : Addr} {w : BitVec 64} : ⊢ bytesAt a rwPerm (qword w) -∗ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

set_option hygiene false in
/-- `fwrite("out of memory\n", 1, 14, stderr); exit(1)` from the `stderr` load on. -/
macro "oomtail " r1:term:max r2:term:max : tactic => `(tactic| (
  xstep Hc with Hpe (v := pe)
  all_goals try mside
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; bv_omega
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = $r1 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs16])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h1c : (f .GPR)[1]! = pe := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h7c : (f .GPR)[7]! = &"out of memory\n"#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  have hlen : oomMsg.length = (f .GPR)[6]!.toNat * (f .GPR)[2]!.toNat := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6, h2]; decide
  have M := fwrite_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (bs := oomMsg) (fd := fe) (u := ue) (af := ae) (pos := qe) (dq := .discard) (p := pm)
    hcfg hrip rfl hout.2.1 hlen hpm
  rw [h4c, h1c, h7c, show sp - 16 - 112 = sp - 128 by bv_omega] at M
  iapply M $$ Ht Hs Hos HFe Hm H0
  iintro %f2 %⟨hcfg2, hrip2, h42, -⟩ ⟨%os', %pos', %hsame, Hs, Hos, HFe, -⟩ H0
  subst hra1
  clear M h4c h1c h7c hlen hs16 hgpr e1 hrip
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  ihave H0 := slot_of_qword' $$ H0
  ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ H0
  rw [ptsN_eq_bytes 8 (sp - 16) w1]
  have hs16 : (f2 .GPR)[4]! - 8 = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h42]; bv_omega
  have e2 := hgpr
  generalize hG3 : f2 .GPR = G3 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = $r2 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs16])
  all_goals try (subst hra2; mside)
  have h4c : (f2 .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7c : (f2 .GPR)[7]!.setWidth 8 = 1 := by
    rw [hgpr, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    decide
  ihave ⟨-, Hs⟩ := (slots_split (a := sp - 128) (b := sp - 96) 4 10 (by bv_omega)).1 $$ Hs
  have X := libc_exit_spec (E := E) (Φ := Φ) (os := os') hcfg hrip
  rw [h4c, h7c, show sp - 16 - 80 = sp - 96 by bv_omega] at X
  ihave Hpe := (show bytesQ &stderr#64 .discard rwPerm (bytesOf 8 pe) ⊢ ptsN &stderr#64 .discard rwPerm 8 pe by
    rw [ptsN_eq_bytes]) $$ Hpe
  iapply X $$ Ht Hs Hos [Hpo Hpe HFo HFe] HΦ
  iexists po, pe, fo, uo, ao, fe, ue, ae, qo, pos'
  iframe Hpo Hpe HFo HFe
  ipureintro; exact ⟨hout.1.of_same hsame, hout.2.1.of_same hsame, hout.2.2⟩))

set_option maxHeartbeats 4000000 in
/-- The out-of-memory exit from its `stderr` load on (in `xrealloc.part.0` or `xmalloc`), with
RSP 8 below the caller's `sp`. -/
theorem oom_tail {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {sp : Addr}
    (hcfg : Cfg f) (hpc : f .RIP = 0x405f05#64 ∨ f .RIP = 0x40618e#64)
    (h7 : (f .GPR)[7]! = 0x4183ec#64) (h2 : (f .GPR)[2]! = 14#64) (h6 : (f .GPR)[6]! = 1#64)
    (h4 : (f .GPR)[4]! = sp - 8) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (sp - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Ht #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, #Hpe, HFo, HFe, %hout⟩ HΦ
  icases HR with ⟨#Hm, -⟩
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 &stderr#64, ptsN_eq_bytes 8 (sp - 16) w0]
  rcases hpc with hrip | hrip
  · ihave #Hc := oom_part_code $$ Ht
    oomtail 0x405f11#64 0x405f1b#64
  · ihave #Hc := xmalloc_code $$ Ht
    oomtail 0x40619a#64 0x4061a4#64

set_option hygiene false in
/-- A register fact from the `set!` chain in `hgpr`. -/
macro "vfact" : tactic => `(tactic| (
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
  try first | rfl | decide | bv_omega))

set_option maxHeartbeats 4000000 in
spec_holds oom_part := by
  replace hrip : f .RIP = 0x405ef0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #HR Hs Hos HS HΦ
  ihave #Hc := oom_part_code $$ Ht
  ihave ⟨Hs, Hs1⟩ := (slots_split (a := sp - 128) (b := sp - 8) 15 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (sp - 8) w0]
  obtain ⟨a0, ha0⟩ : ∃ v : BitVec 64, v = Gr[0]! := ⟨_, rfl⟩
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  xstep Hc with H0 writes (bytesOf 8 a0)
  all_goals try (rw [hs8])
  all_goals try (subst ha0; mside)
  have h4 : (f .GPR)[4]! = sp - 8 := by vfact
  rw [bytesOf_qword a0]
  xstep Hc with H0 (v := a0)
  all_goals try (first | rw [h4] | rw [hs8] | skip)
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword]))
  rw [← bytesOf_qword a0]
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  ihave H0 := ptsN_of_bytes $$ H0
  ihave H0 := slots_of_ptsN $$ H0
  ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs H0
  iapply (oom_tail (sp := sp) hcfg (.inl hrip) (by vfact) (by vfact) (by vfact) (by vfact) hpm) $$
    Ht HR Hs Hos HS HΦ

variable [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds realloc_spec.Stmt]

set_option maxHeartbeats 4000000 in
spec_holds xmalloc_spec := by
  replace hrip : f .RIP = 0x406160#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #HR #HΦ Hs Hos HS He HA Hra K
  ihave #Hc := xmalloc_code $$ Ht
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 128) (b := sp - 16) 14 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs3⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406175#64 := ⟨_, rfl⟩
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by vfact
  have h7v : (f .GPR)[7]! = if Gr[7]! = 0 then 1#64 else Gr[7]! := by
    rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    split <;> split <;> (generalize Gr[7]! = v at *; bv_decide)
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs16])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h7c : (f .GPR)[7]!.toNat = xmSize Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h7v]; unfold xmSize
    by_cases hz : Gr[7]! = 0
    · rw [if_pos hz, if_pos hz]; rfl
    · rw [if_neg hz, if_neg hz]
  have hk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := malloc_spec (E := E) (Φ := Φ) (os := os) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    hcfg hrip rfl
  rw [h4c, h7c, show sp - 16 - 32 = sp - 48 by bv_omega] at M
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := sp - 128) (b := sp - 48) 10 4 (by bv_omega)).1 $$ Hs
  iapply M $$ Ht HA Hos He Hs4 H0
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ Hv HA Hs4 Hos He H0
  subst hra1
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := fun i hi => (hk2 i hi).trans (hk i hi)
  clear hk2 hk hgpr e1 hrip M h4c h7c h7v hs16
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc; xstep Hc
  ihave H0 := slot_of_qword' $$ H0
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h02]; decide)] at hrip
    xstep Hc; xstep Hc; xstep Hc
    ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hs4
    ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H0
    ihave Hs := slots_cat 15 1 (by bv_omega) $$ Hs Hs3
    iapply (oom_tail (sp := sp) hcfg (.inr hrip) (by vfact) (by vfact) (by vfact)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h42]; bv_omega) hpm) $$
      Ht HR Hs Hos HS HΦ
  rw [if_neg (by rw [h02, show (v == 0) = false by simpa using hv]; decide)] at hrip
  icases Hv with (%h0 | Hn)
  · exact absurd h0 hv
  xstep Hc
  xstep Hc with Hra (v := ra)
  · rw [h42, show sp - 16 + 8 + 8#64 = sp by bv_omega]; exact hdat.load8 hfit
  · rw [h42, show sp - 16 + 8 + 8#64 = sp by bv_omega]
    simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h42]
      bv_omega
    · intro i hi
      rw [← gk i hi, hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  have r0 : (f2 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h02]
  iapply K $$ %f2 %hret [Hn HA Hs Hs4 H0 Hs3 Hos HS He] Hra
  dsimp only
  rw [r0]
  iframe Hn HA Hos HS He
  ihave Hs := slots_cat 10 4 (by bv_omega) $$ Hs Hs4
  ihave Hs := slots_cat 14 1 (by bv_omega) $$ Hs H0
  iapply (slots_cat 15 1 (by bv_omega)) $$ Hs Hs3

set_option maxHeartbeats 4000000 in
spec_holds xrealloc_spec := by
  replace hrip : f .RIP = 0x4061b0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #Ht #HR #HΦ Hs Hos HS He HA Hold Hra K
  ihave #Hc := xrealloc_code $$ Ht
  ihave ⟨Hs, Hs2⟩ := (slots_split (a := sp - 144) (b := sp - 16) 16 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs3⟩ := slots_succ.1 $$ Hs2
  rw [ptsN_eq_bytes 8 (sp - 16) w0]
  ihave ⟨Hs, Hs4⟩ := (slots_split (a := sp - 144) (b := sp - 80) 8 8 (by bv_omega)).1 $$ Hs
  xstep Hc; xstep Hc; xstep Hc; xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4061c5#64 := ⟨_, rfl⟩
  have hs16 : (f .GPR)[4]! - 8 = sp - 16 := by vfact
  have h6v : (f .GPR)[6]! = if Gr[6]! = 0 then 1#64 else Gr[6]! := by
    rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self]
    split <;> split <;> (generalize Gr[6]! = v at *; bv_decide)
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs16])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
  have h6c : (f .GPR)[6]!.toNat = xmSize Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h6v]; unfold xmSize
    by_cases hz : Gr[6]! = 0
    · rw [if_pos hz, if_pos hz]; rfl
    · rw [if_neg hz, if_neg hz]
  have h7c : (f .GPR)[7]! = Gr[7]! := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have hk : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := realloc_spec (E := E) (Φ := Φ) (os := os) (bs := bs) (ra := ra1) (dq' := .own 1)
    (pm' := rwPerm) rfl hcfg hrip
  rw [h4c, h6c, h7c, show sp - 16 - 64 = sp - 80 by bv_omega] at M
  iapply M $$ Ht HA Hos He Hs4 H0 Hold
  iintro %f2 %v %⟨hcfg2, hrip2, h02, h42, hk2⟩ HRR HA Hs4 Hos He H0
  subst hra1
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := fun i hi => (hk2 i hi).trans (hk i hi)
  clear hk2 hk hgpr e1 hrip M h4c h6c h7c h6v hs16
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc; xstep Hc
  ihave H0 := slot_of_qword' $$ H0
  by_cases hv : v = 0
  · subst hv
    rw [if_pos (by rw [h02]; decide)] at hrip
    ihave ⟨⟨%w1, H0⟩, -⟩ := slots_succ.1 $$ H0
    rw [ptsN_eq_bytes 8 (sp - 16) w1]
    have hs16 : (f2 .GPR)[4]! - 8 = sp - 16 := by
      rw [hgpr]; try simp (disch := decide) only [vector_set!_getElem!_ne]
      rw [h42]; bv_omega
    obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4061d4#64 := ⟨_, rfl⟩
    have e2 := hgpr
    generalize hG3 : f2 .GPR = G3 at *
    xstep Hc with H0 writes (bytesOf 8 ra2)
    all_goals try (rw [hs16])
    all_goals try (subst hra2; mside)
    have h4c : (f2 .GPR)[4]! = sp - 16 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
    ihave H0 := ptsN_of_bytes $$ H0
    ihave H0 := slots_of_ptsN $$ H0
    ihave Hs := slots_cat 8 8 (by bv_omega) $$ Hs Hs4
    have X := oom_part (E := E) (Φ := Φ) (os := os) (pm := pm) hcfg hrip hpm
    rw [h4c, show sp - 16 - 128 = sp - 144 by bv_omega] at X
    iapply X $$ Ht HR Hs Hos HS HΦ
  rw [if_neg (by rw [h02, show (v == 0) = false by simpa using hv]; decide)] at hrip
  xstep Hc
  xstep Hc with Hra (v := ra)
  · rw [h42, show sp - 16 + 8 + 8#64 = sp by bv_omega]; exact hdat.load8 hfit
  · rw [h42, show sp - 16 + 8 + 8#64 = sp by bv_omega]
    simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h42]
      bv_omega
    · intro i hi
      rw [← gk i hi, hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  have r0 : (f2 .GPR)[0]! = v := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h02]
  iapply K $$ %f2 %hret [HRR HA Hs Hs4 H0 Hs3 Hos HS He] Hra
  dsimp only
  rw [r0]
  iframe HA Hos HS He
  isplitl [HRR]
  · icases HRR with (⟨(%h | %h), Hold⟩ | Hn)
    · exact absurd h hv
    · ileft; isplitl []
      · ipureintro; exact h
      · iexact Hold
    · iright; iexact Hn
  ihave Hs := slots_cat 8 8 (by bv_omega) $$ Hs Hs4
  ihave Hs := slots_cat 16 1 (by bv_omega) $$ Hs H0
  iapply (slots_cat 17 1 (by bv_omega)) $$ Hs Hs3


end SafeJIT.X86.Sep
