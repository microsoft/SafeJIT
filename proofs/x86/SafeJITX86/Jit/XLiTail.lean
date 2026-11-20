/-
`LI` (`0x40c2d0`, `src/x86_64/jit.c`): the shared epilogue at `0x40c343`.
-/
import SafeJITX86.Jit.XLiCode

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

theorem xli_arith (sp : BitVec 64) :
    (sp - 40 + 8#64 = sp - 32) ∧ (sp - 32 + 8#64 = sp - 24) ∧ (sp - 24 + 8#64 = sp - 16) ∧
    (sp - 16 + 8#64 = sp - 8) ∧ (sp - 8 + 8#64 = sp) ∧
    (sp - 304 + BitVec.ofNat 64 (8 * 14) = sp - 40 - 152) ∧
    (sp - 40 = sp - 304 + BitVec.ofNat 64 (8 * 33)) ∧
    (sp - 32 = sp - 304 + BitVec.ofNat 64 (8 * 34)) ∧
    (sp - 24 = sp - 304 + BitVec.ofNat 64 (8 * 35)) ∧
    (sp - 16 = sp - 304 + BitVec.ofNat 64 (8 * 36)) ∧
    (sp - 8 = sp - 304 + BitVec.ofNat 64 (8 * 37)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_omega

theorem xli_e8 (sp a : BitVec 64) (ha : a = 8) : sp - 40 + a = sp - 32 := by subst ha; bv_omega
theorem xli_e16 (sp a b : BitVec 64) (ha : a = 8) (hb : b = 8) : sp - 40 + a + b = sp - 24 := by
  subst ha hb; bv_omega
theorem xli_e24 (sp a b c : BitVec 64) (ha : a = 8) (hb : b = 8) (hc : c = 8) :
    sp - 40 + a + b + c = sp - 16 := by subst ha hb hc; bv_omega
theorem xli_e32 (sp a b c d : BitVec 64) (ha : a = 8) (hb : b = 8) (hc : c = 8) (hd : d = 8) :
    sp - 40 + a + b + c + d = sp - 8 := by subst ha hb hc hd; bv_omega
theorem xli_e40 (sp a b c d e : BitVec 64) (ha : a = 8) (hb : b = 8) (hc : c = 8) (hd : d = 8) (he : e = 8) :
    sp - 40 + a + b + c + d + e = sp := by subst ha hb hc hd he; bv_omega
theorem xli_e48 (sp a b c d e g : BitVec 64) (ha : a = 8) (hb : b = 8) (hc : c = 8) (hd : d = 8) (he : e = 8)
    (hg : g = 8) : sp - 40 + a + b + c + d + e + g = sp + 8 := by subst ha hb hc hd he hg; bv_omega

theorem xli_f16 (sp : BitVec 64) : sp - 40 + 8#64 + 8 = sp - 24 := by bv_omega
theorem xli_f24 (sp : BitVec 64) : sp - 40 + 8#64 + 8 + 8 = sp - 16 := by bv_omega
theorem xli_f32 (sp : BitVec 64) : sp - 40 + 8#64 + 8 + 8 + 8 = sp - 8 := by bv_omega
theorem xli_f40 (sp : BitVec 64) : sp - 40 + 8#64 + 8 + 8 + 8 + 8 = sp := by bv_omega
theorem xli_f48 (sp : BitVec 64) : sp - 40 + 8#64 + 8 + 8 + 8 + 8 + 8 = sp + 8 := by bv_omega

set_option maxHeartbeats 8000000 in
/-- From `0x40c343` (`add rsp, 8`) to `ret`. -/
theorem xli_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j : Addr} {bs : List Byte}
    {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c343#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40c2d0#64 xliCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 304) 14 -∗
      slots (sp - 40 - 152) 19 -∗ slots (sp - 40) 1 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗
      xjOs os -∗ xjBuf j bs -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 304) 38 ∗ xjOs os ∗ xjBuf j bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨xe1, xe2, xe3, xe4, xe5, xc1, xc2, xc3, xc4, xc5, xc6⟩ := xli_arith sp
  iintro #Hc #HR #HΦ Hs0 Hs Hsub S3 S5 S12 S13 HW HB Hra K
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  have h4a : (f .GPR)[4]! = sp - 32 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]
    first | exact xe1 | (apply xli_e8 <;> rfl)
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[3]!, ptsN_eq_bytes 8 (sp - 24) Gr[5]!, ptsN_eq_bytes 8 (sp - 16) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 8) Gr[13]!]
  xstep Hc with S3 (v := Gr[3]!)
  all_goals try (rw [h4a])
  all_goals try (rw [h4, xe1])
  all_goals try (rw [h4, xli_e8 sp _ rfl])
  all_goals try mside
  have h4b : (f .GPR)[4]! = sp - 24 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4, h4a]
    first | exact xe2 | (apply xli_e16 <;> rfl) | exact xli_f16 sp
  xstep Hc with S5 (v := Gr[5]!)
  all_goals try (rw [h4b])
  all_goals try (rw [h4, xli_f16])
  all_goals try mside
  have h4c : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4, h4b]
    first | exact xe3 | (apply xli_e24 <;> rfl) | exact xli_f24 sp
  xstep Hc with S12 (v := Gr[12]!)
  all_goals try (rw [h4c])
  all_goals try (rw [h4, xli_f24])
  all_goals try mside
  have h4d : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4, h4c]
    first | exact xe4 | (apply xli_e32 <;> rfl) | exact xli_f32 sp
  xstep Hc with S13 (v := Gr[13]!)
  all_goals try (rw [h4d])
  all_goals try (rw [h4, xli_f32])
  all_goals try mside
  have h4e : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4, h4d]
    first | exact xe5 | (apply xli_e40 <;> rfl) | exact xli_f40 sp
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4e])
  all_goals try (rw [h4, xli_f40])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]
      first | (apply xli_e48 <;> rfl) | exact xli_f48 sp | rfl | bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h14, h15]
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S5 := ptsN_of_bytes $$ S5
  ihave S5 := slots_of_ptsN $$ S5
  ihave S12 := ptsN_of_bytes $$ S12
  ihave S12 := slots_of_ptsN $$ S12
  ihave S13 := ptsN_of_bytes $$ S13
  ihave S13 := slots_of_ptsN $$ S13
  ihave Hl := slots_cat 14 19 xc1.symm $$ Hs0 Hs
  ihave Hl := slots_cat 33 1 xc2 $$ Hl Hsub
  ihave Hl := slots_cat 34 1 xc3 $$ Hl S3
  ihave Hl := slots_cat 35 1 xc4 $$ Hl S5
  ihave Hl := slots_cat 36 1 xc5 $$ Hl S12
  ihave Hs := slots_cat 37 1 xc6 $$ Hl S13
  iapply K $$ %f %hret [Hs HW HB] Hra
  isplitl [Hs]
  · iexact Hs
  isplitl [HW]
  · iexact HW
  iexact HB

end SafeJIT.X86.Sep
