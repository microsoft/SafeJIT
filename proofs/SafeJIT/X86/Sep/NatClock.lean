/-
`nat_clock` (at `0x406270`) in the separation logic, on top of `clock_gettime_spec` and
`mk_number_spec`.
-/
import SafeJIT.X86.Sep.NatBase
import SafeJIT.X86.Sep.Intf.LibcSys

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `nat_clock`, `0x406270`–`0x4062b3`. -/
def clkCode : List Byte :=
  [0x48, 0x83, 0xec, 0x18, 0xbf, 0x01, 0x00, 0x00, 0x00, 0x48, 0x89, 0xe6, 0xe8, 0x4f, 0x55, 0x00,
   0x00, 0x66, 0x0f, 0xef, 0xc0, 0x66, 0x0f, 0xef, 0xc9, 0xf2, 0x48, 0x0f, 0x2a, 0x04, 0x24, 0xf2,
   0x0f, 0x59, 0x05, 0x59, 0x32, 0x01, 0x00, 0xf2, 0x48, 0x0f, 0x2a, 0x4c, 0x24, 0x08, 0xf2, 0x0f,
   0x5e, 0x0d, 0x52, 0x32, 0x01, 0x00, 0x48, 0x83, 0xc4, 0x18, 0xf2, 0x0f, 0x58, 0xc1, 0xe9, 0x2d,
   0xff, 0xff, 0xff]

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds clock_gettime_spec.Stmt] [SafeJIT.Holds mk_number_spec.Stmt]

theorem nat_clock_code : textCode ⊢ codeAt 0x406270#64 clkCode := textCode_code (by decide +kernel)

theorem clk_ms {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x4194f0#64 .discard pm (qword 0x408f400000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

theorem clk_ns {pm : Perm} :
    rtCtx pm ⊢ bytesQ 0x4194f8#64 .discard pm (qword 0x412e848000000000#64) :=
  rtCtx_ro.trans (roImg_bytes (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem nat_clock_ns : NatSpec Layout.natClock := by
  intro HG E Φ ra dq' pm' f nj pm ps dq vs hcfg hrip hpr' hal hsl hnj hlen h6 h7 hps
  replace hrip : f .RIP = 0x406270#64 := hrip
  iintro #HC #HΦ #Hvs Ha Hs HW HJ Hra K
  ihave #Ht := rtCtx_text $$ HC
  ihave #Hc := nat_clock_code $$ Ht
  ihave #HM := rtCtx_mk $$ HC
  ihave #H1 := clk_ms $$ HC
  ihave #H2 := clk_ns $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  ihave ⟨R, S⟩ := (nat_top (sp := sp) (b := sp - 32) 4 (by rfl) (by unfold natWx; omega)).1 $$ Hs
  ihave ⟨S0, S⟩ := (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).1 $$ S
  ihave ⟨S1, S⟩ := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).1 $$ S
  ihave ⟨S2, S3⟩ := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).1 $$ S
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S0
  ihave ⟨⟨%w1, S1⟩, -⟩ := slots_succ.1 $$ S1
  ihave ⟨⟨%w2, S2⟩, -⟩ := slots_succ.1 $$ S2
  ihave S12 : ptsN (sp - 24) (.own 1) rwPerm 16 (w2 ++ w1) $$ [S1 S2]
  · iapply nat_ptsN_8_8; iframe S1; rw [show sp - 24 + 8 = sp - 16 by bv_omega]; iexact S2
  ihave ⟨%os, Hos, He, HWc⟩ := nat_world_os $$ HW
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  xstep Hc; xstep Hc; xstep Hc
  have h4c : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, hsp]
    bv_omega
  have h6c : (f .GPR)[6]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]
    bv_omega
  have hk0 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]
    simp [calleeSaved] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  have hs8 : (f .GPR)[4]! - 8 = sp - 32 := by rw [h4c]; bv_omega
  generalize hF1 : f .GPR = F1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x406281#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals nat_noniris (try (rw [hs8]))
  all_goals nat_noniris (try (subst hra1; mside))
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have g : ∀ i, i ≠ 4 → (f .GPR)[i]! = F1[i]! := by
    intro i h0; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have h6d := (g 6 (by decide)).trans h6c
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [g i (by simp [calleeSaved] at hi; omega)]; exact hk0 i hi
  have M := clock_gettime_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (os := os) (p := rwPerm) (w := w2 ++ w1) hcfg hrip rfl rfl
  rw [h4d, h6d] at M
  iapply M $$ Ht Hos He S12 S0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨%w', %-, S12, Hos, He⟩ S0
  ihave HW := HWc $$ Hos He
  ihave S0 := nat_slot $$ S0
  ihave ⟨S1, S2⟩ := (nat_ptsN_16 w').1 $$ S12
  rw [show sp - 32 + 8 = sp - 24 by bv_omega] at h43
  subst hra1
  rw [ptsN_eq_bytes 8 (sp - 24), bytesOf_qword, ptsN_eq_bytes 8 (sp - 24 + 8), bytesOf_qword]
  generalize hF3 : f3 .GPR = F3 at *
  xstep Hc; xstep Hc
  xstep Hc with S1 (v := w'.extractLsb' 0 64)
  all_goals nat_noniris (try (rw [h43]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  xstep Hc with H1 (v := 0x408f400000000000#64)
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  xstep Hc with S2 (v := w'.extractLsb' 64 64)
  all_goals nat_noniris (try (rw [h43]))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  all_goals nat_noniris (try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (simpa using (huser 0 (by simp [qword])).canonical))
  xstep Hc with H2 (v := 0x412e848000000000#64)
  all_goals nat_noniris (try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword])))
  all_goals nat_noniris (try (exact hdat.load8 hfit))
  xstep Hc; xstep Hc; xstep Hc
  have q4 : (f3 .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h43]; bv_omega
  have g : ∀ i, i ≠ 4 → (f3 .GPR)[i]! = F3[i]! := by
    intro i h; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have hk' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [g i (by simp [calleeSaved] at hi; omega), hk3 i hi]; exact hk1 i hi
  ihave S1 := nat_slot $$ S1
  ihave S2 := nat_slot $$ S2
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  have M := mk_number_spec (E := E) (Φ := Φ) (ra := ra) (dq' := dq') (pm' := pm') (pm := pm)
    hcfg hrip hpr' hpm
  rw [q4] at M
  iapply M $$ Ht HM Hra
  iintro %f' %hr %hn Hra
  ihave #Hv := isNum_valOk hn
  iapply K $$ %f' %(hr.mono hk') [-Hra] Hra
  isplitr; · iexact Hv
  iframe Ha HW HJ
  ihave S := (slots_split (a := sp - 16) (b := sp - 8) 1 1 (by bv_omega)).2 $$ [S2 S3]
  · iframe S2; iexact S3
  ihave S := (slots_split (a := sp - 24) (b := sp - 16) 1 2 (by bv_omega)).2 $$ [S1 S]
  · iframe S1; iexact S
  ihave S := (slots_split (a := sp - 32) (b := sp - 24) 1 3 (by bv_omega)).2 $$ [S0 S]
  · iframe S0; iexact S
  iapply (nat_top (sp := sp) (b := sp - 32) 4 (by rfl) (by unfold natWx; omega)).2
  iframe R; iexact S
