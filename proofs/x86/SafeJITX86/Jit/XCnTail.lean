/-
`canon_nan.constprop.0` (`0x4090f0`, `src/x86_64/jit.c`): the epilogue at `0x4091ad`.
-/
import SafeJITX86.Jit.XCnMid

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xcn_bytes (bs : List Byte) :
    bs ++ SafeJIT.X86.Jit.emitB 0 1 0x39 14 false 0 0 ++ [0xf#8] ++ [0x82#8] ++ Jit.le32 10#32 ++
      Jit.liB 0 Jit.CANON_NAN.toInt = bs ++ Jit.canonNanB Jit.RAX := by
  unfold Jit.canonNanB
  rw [show Jit.RAX = 0 from rfl, xcn_liLen]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
/-- From `0x4091ad` (`pop rbx`) to `ret`. -/
theorem xcn_tail {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {sp ra j : Addr} {bs : List Byte}
    {dq' : DFrac} {pm' : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4091ad#64) (h4 : (f .GPR)[4]! = sp - 24)
    (h13 : (f .GPR)[13]! = Gr[13]!) (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hpr' : pm'.r = true) :
    ⊢ codeAt 0x4090f0#64 xcnCode -∗ slots (sp - 336) 39 -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[3]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[5]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[12]! -∗
      xjOs os -∗ xjBuf j bs -∗ bytesQ sp dq' pm' (qword ra) -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 336) 42 ∗ xjOs os ∗ xjBuf j bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs S3 S5 S12 HW HB Hra K
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[3]!, ptsN_eq_bytes 8 (sp - 16) Gr[5]!, ptsN_eq_bytes 8 (sp - 8) Gr[12]!]
  xstep Hc with S3 (v := Gr[3]!)
  all_goals try (rw [h4])
  all_goals try mside
  have h4b : (f .GPR)[4]! = sp - 16 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4]; bv_omega
  xstep Hc with S5 (v := Gr[5]!)
  all_goals try (rw [h4b])
  all_goals try (rw [h4, show sp - 24 + 8 = sp - 16 by bv_omega])
  all_goals try mside
  have h4c : (f .GPR)[4]! = sp - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4, h4b]; bv_omega
  xstep Hc with S12 (v := Gr[12]!)
  all_goals try (rw [h4c])
  all_goals try (rw [h4, show sp - 24 + 8 + 8 = sp - 8 by bv_omega])
  all_goals try mside
  have h4d : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4, h4b, h4c]; bv_omega
  xstep Hc with Hra (v := ra)
  all_goals try (rw [h4d])
  all_goals try (rw [h4, show sp - 24 + 8 + 8 + 8 = sp by bv_omega])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, h4d]
      rw [h4]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13, h14, h15]
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S5 := ptsN_of_bytes $$ S5
  ihave S5 := slots_of_ptsN $$ S5
  ihave S12 := ptsN_of_bytes $$ S12
  ihave S12 := slots_of_ptsN $$ S12
  ihave Hl := slots_cat 39 1 (by bv_omega) $$ Hs S3
  ihave Hl := slots_cat 40 1 (by bv_omega) $$ Hl S5
  ihave Hs := slots_cat 41 1 (by bv_omega) $$ Hl S12
  iapply K $$ %f %hret [Hs HW HB] Hra
  isplitl [Hs]
  · iexact Hs
  isplitl [HW]
  · iexact HW
  iexact HB

end SafeJIT.X86.Sep
