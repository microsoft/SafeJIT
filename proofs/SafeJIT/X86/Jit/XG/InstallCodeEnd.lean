/-
`install_code`, `0x40bbff`–`0x40bc2b`: the two epilogues (success: the `JitCode` in `rax`;
failure: `NULL`).
-/
import SafeJIT.X86.Jit.XG.InstallCodeS1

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
theorem xic_end_ok {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra R : Addr} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bbff#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h13 : (f .GPR)[13]! = R)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40bb40#64 xicCode -∗ xicFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f' ∧ (f' .GPR)[0]! = R⌝ -∗ slots (sp - 32) 4 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  unfold xicFr
  iintro #Hc ⟨S1, S2, S3, S4⟩ Hra K
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[13]!, ptsN_eq_bytes 8 (sp - 16) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 24) Gr[5]!, ptsN_eq_bytes 8 (sp - 32) Gr[3]!]
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 32 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have g20 : G2[0]! = R := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h13]
  xstep Hc with S4 (v := Gr[3]!)
  all_goals try (rw [g2])
  all_goals try mside
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g3 : G3[4]! = sp - 24 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  xstep Hc with S3 (v := Gr[5]!)
  all_goals try (rw [g3])
  all_goals try mside
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4 : G4[4]! = sp - 16 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
  xstep Hc with S2 (v := Gr[12]!)
  all_goals try (rw [g4])
  all_goals try mside
  have e5 := hgpr
  generalize hG5 : f .GPR = G5 at *
  have g5 : G5[4]! = sp - 8 := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]; bv_omega
  xstep Hc with S1 (v := Gr[13]!)
  all_goals try (rw [g5])
  all_goals try mside
  have e6 := hgpr
  generalize hG6 : f .GPR = G6 at *
  have g6 : G6[4]! = sp := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g5]; bv_omega
  xstep Hc with Hra (v := ra)
  all_goals try (rw [g6])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f ∧ (f .GPR)[0]! = R := by
    refine ⟨⟨hcfg, hrip, ?_, ?_⟩, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g6]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e6, e5, e4, e3, e1,
          h14, h15]
    · rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e6, e5, e4, e3, g20]
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  iapply K $$ %f %hret [S1 S2 S3 S4] Hra
  rw [show sp - 8 = sp - 32 + 8 + 8 + 8 by bv_omega, show sp - 16 = sp - 32 + 8 + 8 by bv_omega,
    show sp - 24 = sp - 32 + 8 by bv_omega]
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
  rw [show (slots (sp - 32 + 8 + 8 + 8 + 8) 0) = iprop(emp) from rfl]; iempintro

set_option maxHeartbeats 8000000 in
theorem xic_end_fail {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40bc1b#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40bb40#64 xicCode -∗ xicFr sp Gr -∗ bytesQ sp dq' pm' (qword ra) -∗
      (∀ f', ⌜XRet Gr sp ra f' ∧ (f' .GPR)[0]! = 0#64⌝ -∗ slots (sp - 32) 4 -∗ bytesQ sp dq' pm' (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G1 at *
  unfold xicFr
  iintro #Hc ⟨S1, S2, S3, S4⟩ Hra K
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[13]!, ptsN_eq_bytes 8 (sp - 16) Gr[12]!,
    ptsN_eq_bytes 8 (sp - 24) Gr[5]!, ptsN_eq_bytes 8 (sp - 32) Gr[3]!]
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 32 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  have g213 : G2[13]! = 0#64 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
  xstep Hc with S4 (v := Gr[3]!)
  all_goals try (rw [g2])
  all_goals try mside
  xstep Hc
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g3 : G3[4]! = sp - 24 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  have g30 : G3[0]! = 0#64 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g213]
  xstep Hc with S3 (v := Gr[5]!)
  all_goals try (rw [g3])
  all_goals try mside
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4 : G4[4]! = sp - 16 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
  xstep Hc with S2 (v := Gr[12]!)
  all_goals try (rw [g4])
  all_goals try mside
  have e5 := hgpr
  generalize hG5 : f .GPR = G5 at *
  have g5 : G5[4]! = sp - 8 := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]; bv_omega
  xstep Hc with S1 (v := Gr[13]!)
  all_goals try (rw [g5])
  all_goals try mside
  have e6 := hgpr
  generalize hG6 : f .GPR = G6 at *
  have g6 : G6[4]! = sp := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g5]; bv_omega
  xstep Hc with Hra (v := ra)
  all_goals try (rw [g6])
  all_goals try exact hdat.load8 hfit
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f ∧ (f .GPR)[0]! = 0#64 := by
    refine ⟨⟨hcfg, hrip, ?_, ?_⟩, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g6]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e6, e5, e4, e3, e1,
          h14, h15]
    · rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e6, e5, e4, g30]
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  iapply K $$ %f %hret [S1 S2 S3 S4] Hra
  rw [show sp - 8 = sp - 32 + 8 + 8 + 8 by bv_omega, show sp - 16 = sp - 32 + 8 + 8 by bv_omega,
    show sp - 24 = sp - 32 + 8 by bv_omega]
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
  rw [show (slots (sp - 32 + 8 + 8 + 8 + 8) 0) = iprop(emp) from rfl]; iempintro

end SafeJIT.X86.Sep
