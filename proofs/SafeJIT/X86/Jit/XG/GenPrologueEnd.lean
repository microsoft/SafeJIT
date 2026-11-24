/-
`gen_prologue`, `0x40df63`–`0x40df6b`: the pops of the callee-saved registers and `ret`.
-/
import SafeJIT.X86.Jit.XG.GenPrologueBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xpr_end {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40df63#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40dcc0#64 xprCode -∗
      bytesQ (sp - 40) (.own 1) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesQ (sp - 32) (.own 1) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesQ (sp - 24) (.own 1) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesQ (sp - 16) (.own 1) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesQ (sp - 8) (.own 1) rwPerm (bytesOf 8 Gr[14]!) -∗
      bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 40) 5 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  iintro #Hc S4 S3 S2 S1 S0 Hra K
  xstep Hc with S4 (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try mside
  have e1 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 32 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  xstep Hc with S3 (v := Gr[5]!)
  all_goals try (rw [g2])
  all_goals try mside
  have e2 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g3 : G3[4]! = sp - 24 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  xstep Hc with S2 (v := Gr[12]!)
  all_goals try (rw [g3])
  all_goals try mside
  have e3 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4 : G4[4]! = sp - 16 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
  xstep Hc with S1 (v := Gr[13]!)
  all_goals try (rw [g4])
  all_goals try mside
  have e4 := hgpr
  generalize hG5 : f .GPR = G5 at *
  have g5 : G5[4]! = sp - 8 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]; bv_omega
  xstep Hc with S0 (v := Gr[14]!)
  all_goals try (rw [g5])
  all_goals try mside
  have e5 := hgpr
  generalize hG6 : f .GPR = G6 at *
  have g6 : G6[4]! = sp := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g5]; bv_omega
  xstep Hc with Hra (v := ra)
  all_goals try (rw [g6])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g6]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e5, e4, e3, e2, e1,
          h15]
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  iapply K $$ %f %hret [S0 S1 S2 S3 S4] Hra
  rw [show sp - 8 = sp - 40 + 8 + 8 + 8 + 8 by bv_omega, show sp - 16 = sp - 40 + 8 + 8 + 8 by bv_omega,
    show sp - 24 = sp - 40 + 8 + 8 by bv_omega, show sp - 32 = sp - 40 + 8 by bv_omega]
  iapply slots_succ.2
  isplitl [S4]
  · iexists _; iexact S4
  iapply slots_succ.2
  isplitl [S3]
  · iexists _; iexact S3
  iapply slots_succ.2
  isplitl [S2]
  · iexists _; iexact S2
  iapply slots_succ.2
  isplitl [S1]
  · iexists _; iexact S1
  iapply slots_succ.2
  isplitl [S0]
  · iexists _; iexact S0
  rw [show (slots (sp - 40 + 8 + 8 + 8 + 8 + 8) 0) = iprop(emp) from rfl]; iempintro

end SafeJIT.X86.Sep
