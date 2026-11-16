import SafeJITX86.Sep.Intf.Value
import SafeJITX86.Sep.MathBase

set_option linter.unusedSectionVars false
/-! The value helpers in separation logic: `type_name`, `rt_truthy` and `rt_get_length`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def typeNameCode : List Byte :=
  [0x48, 0x89, 0xfa, 0xb8, 0x49, 0x24, 0x41, 0x00, 0x48, 0xc1, 0xea, 0x30, 0x48, 0x81, 0xfa, 0xf9,
   0xff, 0x00, 0x00, 0x76, 0x6d, 0x48, 0xba, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0xb8,
   0x50, 0x24, 0x41, 0x00, 0x48, 0x01, 0xfa, 0x48, 0x83, 0xfa, 0x01, 0x76, 0x55, 0x48, 0xba, 0x02,
   0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0xb8, 0xf5, 0x20, 0x41, 0x00, 0x48, 0x39, 0xd7, 0x74,
   0x41, 0x48, 0x83, 0xc2, 0x01, 0xb8, 0xfa, 0x20, 0x41, 0x00, 0x48, 0x39, 0xd7, 0x74, 0x33, 0x48,
   0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x48, 0x21, 0xc7, 0xb8, 0x27, 0x20, 0x41,
   0x00, 0x8b, 0x17, 0x85, 0xd2, 0x74, 0x1b, 0xb8, 0xb0, 0x24, 0x41, 0x00, 0x83, 0xfa, 0x01, 0x74,
   0x11, 0x83, 0xfa, 0x04, 0xb8, 0x1d, 0x21, 0x41, 0x00, 0xba, 0x58, 0x24, 0x41, 0x00, 0x48, 0x0f,
   0x44, 0xc2, 0xc3]

def rtTruthyCode : List Byte :=
  [0x48, 0x89, 0xfa, 0x48, 0xc1, 0xea, 0x30, 0x48, 0x81, 0xfa, 0xf9, 0xff, 0x00, 0x00, 0x74, 0x78,
   0x48, 0x81, 0xfa, 0xf8, 0xff, 0x00, 0x00, 0x76, 0x47, 0x48, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x00,
   0x00, 0xfa, 0xff, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x48, 0x39, 0xcf, 0x74, 0x2b, 0x48, 0xb9, 0xfe,
   0xff, 0xff, 0xff, 0xff, 0xff, 0x05, 0x00, 0x48, 0x01, 0xf9, 0x48, 0x83, 0xf9, 0x01, 0x76, 0x70,
   0x48, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xfa, 0xff, 0x48, 0x39, 0xcf, 0x74, 0x61, 0x48,
   0x81, 0xfa, 0xfc, 0xff, 0x00, 0x00, 0x74, 0x38, 0xc3, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x66, 0x48, 0x0f, 0x6e, 0xc7, 0x66, 0x0f, 0xef, 0xc9, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x66, 0x0f,
   0x2e, 0xc0, 0x0f, 0x9b, 0xc0, 0x66, 0x0f, 0x2e, 0xc1, 0x0f, 0x9a, 0xc2, 0x0f, 0x45, 0xd1, 0x21,
   0xd0, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x85, 0xff, 0x0f, 0x95, 0xc0, 0xc3, 0x66, 0x90,
   0x48, 0xba, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x48, 0x21, 0xd7, 0x8b, 0x17, 0x85,
   0xd2, 0x75, 0xb5, 0x8b, 0x47, 0x04, 0x85, 0xc0, 0x0f, 0x95, 0xc0, 0xc3, 0x0f, 0x1f, 0x40, 0x00,
   0x31, 0xc0, 0xc3]

variable [G : EngineGS]

theorem type_name_code : textCode ⊢ codeAt 0x406cf0#64 typeNameCode := textCode_code (by decide +kernel)
theorem rt_truthy_code : textCode ⊢ codeAt 0x407250#64 rtTruthyCode := textCode_code (by decide +kernel)

/-- A type name in `.rodata`. -/
theorem tyName_ro {pm : Perm} {a : Addr} (s : String)
    (h : RoHas a (sb s ++ [0]) ∧ 0 ∉ sb s ∧ 37 ∉ sb s ∧ a ≠ 0 ∧ (sb s).length < 2 ^ 32) :
    roImg pm ⊢ tyName pm a := by
  refine (roImg_bytes h.1).trans ?_
  unfold tyName cstrQ
  iintro #H
  iexists sb s
  isplitr; · ipureintro; exact ⟨h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩
  isplitr; · ipureintro; exact h.2.1
  iexact H

theorem leBytes_bytesOf4 (w : BitVec 32) : leBytes 4 (fun j => (bytesOf 4 w).getD j 0) = w := by
  simp [bytesOf, leBytes]
  bv_decide

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option hygiene false in
/-- Return from a leaf at a `ret` (RSP and the callee-saved registers untouched). -/
macro "vret" : tactic => `(tactic| (
  xstep Hc with Hra (v := ra)
  · simp (disch := decide) only [vector_set!_getElem!_ne, hsp]; exact hdat.load8 hfit
  · simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
    simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword])
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply K $$ %f %hret [HW] Hra
  dsimp only
  rw [hgpr]
  simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]))

set_option hygiene false in
macro "tyexit" : tactic => `(tactic| (
  vret
  try split
  all_goals
    iframe HW
    first
    | iapply tyName_ro "number" (by decide +kernel) $$ Hro
    | iapply tyName_ro "boolean" (by decide +kernel) $$ Hro
    | iapply tyName_ro "null" (by decide +kernel) $$ Hro
    | iapply tyName_ro "undefined" (by decide +kernel) $$ Hro
    | iapply tyName_ro "string" (by decide +kernel) $$ Hro
    | iapply tyName_ro "array" (by decide +kernel) $$ Hro
    | iapply tyName_ro "function" (by decide +kernel) $$ Hro
    | iapply tyName_ro "object" (by decide +kernel) $$ Hro))

set_option hygiene false in
/-- Load the 4-byte word `v` held by `H` at `(RDI &&& ptrMask) + off`. -/
macro "ld4 " H:ident v:term:max : tactic => `(tactic| (
  xstep Hc with $H (v := $v)
  · simpa [ptrMask] using (huser 0 (by simp [bytesOf])).canonical
  · have := hdat.load hfit (n := 4) (off := 0) (by simp [bytesOf])
    simp only [Nat.zero_add] at this
    rw [leBytes_bytesOf4] at this
    simpa [ptrMask] using this
  · simpa [ptrMask] using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])))

set_option hygiene false in
/-- Resolve the `gpr32` reads of earlier states in `hgpr` and `hzf`. -/
macro "gfix" : tactic => `(tactic| (
  try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
  try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hzf))

set_option hygiene false in
/-- One step of `rt_truthy`, including its SSE instructions, stopping at its `ret`s. -/
macro "tstep" : tactic => `(tactic| first
  | split at hrip
  | ((fail_if_success first
        | guard_hyp hrip : f .RIP = 0x4072a8#64 | guard_hyp hrip : f .RIP = 0x4072d1#64
        | guard_hyp hrip : f .RIP = 0x4072dd#64 | guard_hyp hrip : f .RIP = 0x4072fb#64
        | guard_hyp hrip : f .RIP = 0x407302#64 | guard_hyp hrip : f .RIP = 0x4072ed#64
        | guard_hyp hrip : f .RIP = 0x4072f3#64)
     first
       | (xstep Hc; all_goals fail_if_success show Mem.load _ _ _ = some _)
       | (xstep Hc (b := (0 : BitVec 8) + (0xc7 : BitVec 8))
          all_goals fail_if_success show Mem.load _ _ _ = some _)
       | (xstep Hc (b := (0 : BitVec 8) + (0xc9 : BitVec 8))
          all_goals fail_if_success show Mem.load _ _ _ = some _)
       | (xstep Hc (b := (0 : BitVec 8) + (0xc0 : BitVec 8))
          all_goals fail_if_success show Mem.load _ _ _ = some _)
       | (xstep Hc (b := (0 : BitVec 8) + (0xc1 : BitVec 8))
          all_goals fail_if_success show Mem.load _ _ _ = some _)
     gfix))

set_option hygiene false in
macro "tfalse" : tactic => `(tactic| (exfalso; generalize Gr[7]! = v at *; bv_decide))

set_option hygiene false in
macro "truexit" : tactic => `(tactic| (
  try simp (disch := decide) only [gpr32, *, vector_set!_getElem!_self, vector_set!_getElem!_ne] at hgpr
  vret
  iframe HW
  ipureintro
  generalize Gr[7]! = v at *
  bv_decide))

set_option maxHeartbeats 4000000 in
spec_holds type_name_spec := by
  replace hrip : f .RIP = 0x406cf0#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #Hv HW Hra K
  unfold rtCtx
  icases HC with ⟨%hpm, #Ht, #Hro⟩
  ihave #Hc := type_name_code $$ Ht
  unfold valOk
  icases Hv with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · repeat' (first | xstep Hc | split at hrip)
    all_goals first
      | tyexit
      | (exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide)
  · replace hs : IsSpecial Gr[7]! := hs
    obtain ⟨hs1, hs2⟩ := hs
    have hs2' : Gr[7]! &&& 0xFFFFFFFFFFFF#64 ≤ 3#64 := by unfold ptrMask at hs2; bv_omega
    clear hs2
    repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x406d51#64); xstep Hc)
    all_goals first
      | tyexit
      | (exfalso; generalize Gr[7]! = v at *; bv_decide)
  · replace ht : Gr[7]! >>> 48 = 0xFFFC#64 := ht
    ihave ⟨%dq, Hty, Hret⟩ := rtWorld_ty $$ HW Ho
    rw [ptsN_eq_bytes 4]
    repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x406d51#64); xstep Hc)
    all_goals try (exfalso; generalize Gr[7]! = v at *; bv_decide)
    xstep Hc with Hty (v := k.code)
    · simpa [ptrMask] using (huser 0 (by simp [bytesOf])).canonical
    · have := hdat.load hfit (n := 4) (off := 0) (by simp [bytesOf])
      simp only [Nat.zero_add] at this
      rw [leBytes_bytesOf4] at this
      simpa [ptrMask] using this
    · simpa [ptrMask] using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf])
    ihave HW := Hret $$ Hty
    cases k <;> simp only [Kind.code] at hgpr <;>
      repeat' (first | split at hrip | xstep Hc)
    all_goals first
      | (exfalso; generalize Gr[7]! = v at *; bv_decide)
      | tyexit


set_option maxHeartbeats 16000000 in
spec_holds rt_truthy_spec := by
  replace hrip : f .RIP = 0x407250#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HC #Hv HW Hra K
  unfold rtCtx
  icases HC with ⟨%hpm, #Ht, #Hro⟩
  ihave #Hc := rt_truthy_code $$ Ht
  unfold valOk
  icases Hv with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · repeat' tstep
    all_goals first
      | (exfalso; unfold IsNum at hn; generalize Gr[7]! = v at *; rcases hn with h | h <;> bv_decide)
      | truexit
  · obtain ⟨hs1, hs2⟩ := hs
    have hs2' : Gr[7]! &&& 0xFFFFFFFFFFFF#64 ≤ 3#64 := by unfold ptrMask at hs2; bv_omega
    clear hs2
    repeat' tstep
    all_goals first
      | tfalse
      | truexit
  · replace ht : Gr[7]! >>> 48 = 0xFFFC#64 := ht
    by_cases hk : ∃ cs, k = .str cs
    · obtain ⟨cs, rfl⟩ := hk
      ihave ⟨%dq, Hty, Hl, Hb, Hret⟩ := rtWorld_str $$ HW Ho
      rw [ptsN_eq_bytes 4, ptsN_eq_bytes 4]
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x4072ed#64); tstep)
      all_goals try tfalse
      ld4 Hty 0
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x4072f3#64); tstep)
      all_goals try tfalse
      ld4 Hl (BitVec.ofNat 32 cs.length)
      ihave HW := Hret $$ Hty Hl Hb
      repeat' tstep
      all_goals first
        | tfalse
        | truexit
    · ihave ⟨%dq, Hty, Hret⟩ := rtWorld_ty $$ HW Ho
      rw [ptsN_eq_bytes 4]
      repeat' (first | split at hrip | (fail_if_success guard_hyp hrip : f .RIP = 0x4072ed#64); tstep)
      all_goals try tfalse
      ld4 Hty k.code
      ihave HW := Hret $$ Hty
      rcases k with cs | _ | fi | _ | _
      · exact (hk ⟨cs, rfl⟩).elim
      all_goals
        simp only [Kind.code] at hgpr
        repeat' tstep
        all_goals first
          | tfalse
          | truexit

end heap
end SafeJIT.X86.Sep
