/-
`gen_binop`: the epilogue (`0x40a50f`, `0x40a5ff`), the tail call of `jump_to_pc_if`
(`0x40a72a`), and generic `call` sites of the body.
-/
import SafeJITX86.Jit.XhGenBinopP

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

/-- The final continuation of a body path, with the compiler state `s`. -/
abbrev xgboK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (j p : Addr) (dq : DFrac) (os : OS) (pmp : Addr) (s : Jit.JS) : IP :=
  retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 432) 54 ∗ ptsN j dq rwPerm 8 p ∗ xjOs os ∗
    xjSt j pmp s))

/-- The frame of the body: the saved registers, the pad slot and the return address. -/
def xgboFr (sp : Addr) (Gr : Vector (BitVec 64) 16) (ra : Addr) (dq' : DFrac) (pm' : Perm) : IP :=
  iprop(xgboSv sp Gr ∗ slots (sp - 56) 1 ∗ bytesQ sp dq' pm' (qword ra))

set_option maxHeartbeats 8000000 in
/-- The epilogues: `add rsp, 8; pop rbx; pop rbp; pop r12; pop r13; pop r14; pop r15; ret`. -/
theorem xgbo_end {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm}
    {os : OS} {s : Jit.JS}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a50f#64 ∨ f .RIP = 0x40a5ff#64) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ xgboF sp j p pmp dq os [] s -∗ xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp s -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, -⟩ := hR
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.sub_zero] at h4
  generalize hG : f .GPR = G0 at *
  unfold xgboF xgboFr xgboSv
  iintro #Hc ⟨Hp, Pj, Hos, HS⟩ ⟨⟨S0, S1, S2, S3, S4, S5⟩, Pd, Hra⟩ K
  rcases hrip with hrip | hrip <;> (
  xstep Hc
  have e0 := hgpr
  generalize hGa : f .GPR = Ga at *
  have g0 : Ga[4]! = sp - 48 := by
    rw [e0]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  xstep Hc with S5 (v := Gr[3]!)
  all_goals try (rw [g0])
  all_goals try mside
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have g1 : G1[4]! = sp - 40 := by
    rw [e1]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g0]; bv_omega
  xstep Hc with S4 (v := Gr[5]!)
  all_goals try (rw [g1])
  all_goals try mside
  have e2 := hgpr
  generalize hG2 : f .GPR = G2 at *
  have g2 : G2[4]! = sp - 32 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g1]; bv_omega
  xstep Hc with S3 (v := Gr[12]!)
  all_goals try (rw [g2])
  all_goals try mside
  have e3 := hgpr
  generalize hG3 : f .GPR = G3 at *
  have g3 : G3[4]! = sp - 24 := by
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g2]; bv_omega
  xstep Hc with S2 (v := Gr[13]!)
  all_goals try (rw [g3])
  all_goals try mside
  have e4 := hgpr
  generalize hG4 : f .GPR = G4 at *
  have g4 : G4[4]! = sp - 16 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g3]; bv_omega
  xstep Hc with S1 (v := Gr[14]!)
  all_goals try (rw [g4])
  all_goals try mside
  have e5 := hgpr
  generalize hG5 : f .GPR = G5 at *
  have g5 : G5[4]! = sp - 8 := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g4]; bv_omega
  xstep Hc with S0 (v := Gr[15]!)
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
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g6]
    · intro i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e6, e5, e4, e3, e2, e1, e0]
  ihave S0 := ptsN_of_bytes $$ S0
  ihave S0 := slots_of_ptsN $$ S0
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S1 := slots_of_ptsN $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  ihave S2 := slots_of_ptsN $$ S2
  ihave S3 := ptsN_of_bytes $$ S3
  ihave S3 := slots_of_ptsN $$ S3
  ihave S4 := ptsN_of_bytes $$ S4
  ihave S4 := slots_of_ptsN $$ S4
  ihave S5 := ptsN_of_bytes $$ S5
  ihave S5 := slots_of_ptsN $$ S5
  ihave Hp := (xgbo_pool_nil sp).1 $$ Hp
  ihave S := slots_cat 47 1 (b := sp - 56) (by bv_omega) $$ Hp Pd
  ihave S := slots_cat 48 1 (b := sp - 48) (by bv_omega) $$ S S5
  ihave S := slots_cat 49 1 (b := sp - 40) (by bv_omega) $$ S S4
  ihave S := slots_cat 50 1 (b := sp - 32) (by bv_omega) $$ S S3
  ihave S := slots_cat 51 1 (b := sp - 24) (by bv_omega) $$ S S2
  ihave S := slots_cat 52 1 (b := sp - 16) (by bv_omega) $$ S S1
  ihave S := slots_cat 53 1 (b := sp - 8) (by bv_omega) $$ S S0
  iapply K $$ %f %hret [S Pj Hos HS] Hra
  simp only []
  iframe)

end SafeJIT.X86.Sep
