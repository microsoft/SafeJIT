import SafeJIT.X86.Jit.XG.JitCompileA
import SafeJIT.X86.BridgeStack

/-! # `jit_compile` (`0x411bc0`): the exit (`0x411c75`: free `lf` and `nf`, restore, return). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

macro "xjts" : tactic => `(tactic| (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

variable [G : EngineGS] [SafeJIT.Holds free_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xjt_exit {E : CoPset} {Φ : Byte → IP} {g : Regs} {Gr0 : Vector (BitVec 64) 16} {S0 ra : Addr}
    {dq : DFrac} {pm : Perm} {R lfp nfp : Addr} {n1 n2 : Nat} {b1 b2 : List Byte} (hpm : pm.r = true)
    (hcfg : Cfg g) (hrip : g .RIP = 0x411c75#64) (h4 : (g .GPR)[4]! = S0 - 40) (h5 : (g .GPR)[5]! = lfp)
    (h12 : (g .GPR)[12]! = nfp) (h14 : (g .GPR)[14]! = R) (h15 : (g .GPR)[15]! = Gr0[15]!)
    (hS : Gr0[4]! = S0) (hs : 48 ≤ S0.toNat) :
    ⊢ codeAt 0x411bc0#64 xjtCode -∗ textCode -∗ allocInv -∗ mblock lfp n1 b1 -∗ mblock nfp n2 b2 -∗
      slots (S0 - 48) 1 -∗
      ptsN (S0 - 40) (.own 1) rwPerm 8 Gr0[3]! -∗ ptsN (S0 - 32) (.own 1) rwPerm 8 Gr0[5]! -∗
      ptsN (S0 - 24) (.own 1) rwPerm 8 Gr0[12]! -∗ ptsN (S0 - 16) (.own 1) rwPerm 8 Gr0[13]! -∗
      ptsN (S0 - 8) (.own 1) rwPerm 8 Gr0[14]! -∗ bytesQ S0 dq pm (qword ra) -∗
      (∀ f', ⌜XRet Gr0 S0 ra f' ∧ (f' .GPR)[0]! = R⌝ -∗ allocInv -∗ slots (S0 - 48) 6 -∗
        bytesQ S0 dq pm (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HA Hl Hn Hs P3 P5 P12 P13 P14 Hr K
  generalize hG : g .GPR = Gr at *
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs
  -- mov %rbp,%rdi; call free
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x411c7d#64 := ⟨_, rfl⟩
  have hs1 : G1[4]! - 8 = S0 - 48 := by rw [e1]; xjts; rw [h4]; bv_omega
  rw [ptsN_eq_bytes 8 _ w0]
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs1])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have M := free_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (n := n1) (bs := b1) rfl hcfg hrip
  have m4 : (f .GPR)[4]! = S0 - 48 := by rw [hgpr]; xjts; exact hs1
  have m7 : (f .GPR)[7]! = lfp := by rw [hgpr, e1]; xjts; exact h5
  rw [m4, m7] at M
  iapply M $$ Ht HA [Hl] H0
  · iright; iexact Hl
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ HA H0
  rw [hra1] at hr2
  have q4 : (f2 .GPR)[4]! = S0 - 40 := by rw [h42, m4]; bv_omega
  have q12 : (f2 .GPR)[12]! = nfp := by
    rw [hk2 12 (by decide) (by decide) (by decide) (by decide), hgpr, e1]; xjts; exact h12
  have q14 : (f2 .GPR)[14]! = R := by
    rw [hk2 14 (by decide) (by decide) (by decide) (by decide), hgpr, e1]; xjts; exact h14
  have q15 : (f2 .GPR)[15]! = Gr0[15]! := by
    rw [hk2 15 (by decide) (by decide) (by decide) (by decide), hgpr, e1]; xjts; exact h15
  clear hk2 h42 M m4 m7 hgpr e1 hs1
  generalize hG2 : f2 .GPR = G2 at *
  -- mov %r12,%rdi; call free
  xstep Hc
  have e1 := hgpr
  generalize hG3 : f .GPR = G3 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x411c85#64 := ⟨_, rfl⟩
  have hs1 : G3[4]! - 8 = S0 - 48 := by rw [e1]; xjts; rw [q4]; bv_omega
  rw [← bytesOf_qword ra1]
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs1])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have M := free_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (n := n2) (bs := b2) rfl hcfg hrip
  have m4 : (f .GPR)[4]! = S0 - 48 := by rw [hgpr]; xjts; exact hs1
  have m7 : (f .GPR)[7]! = nfp := by rw [hgpr, e1]; xjts; exact q12
  rw [m4, m7] at M
  iapply M $$ Ht HA [Hn] H0
  · iright; iexact Hn
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ HA H0
  rw [hra2] at hr2
  have r4 : (f2 .GPR)[4]! = S0 - 40 := by rw [h42, m4]; bv_omega
  have r14 : (f2 .GPR)[14]! = R := by
    rw [hk2 14 (by decide) (by decide) (by decide) (by decide), hgpr, e1]; xjts; exact q14
  have r15 : (f2 .GPR)[15]! = Gr0[15]! := by
    rw [hk2 15 (by decide) (by decide) (by decide) (by decide), hgpr, e1]; xjts; exact q15
  clear hk2 h42 M m4 m7 hgpr e1 hs1
  generalize hG4 : f2 .GPR = G4 at *
  -- pop %rbx; mov %r14,%rax; pop %rbp; pop %r12; pop %r13; pop %r14; ret
  rw [ptsN_eq_bytes 8 (S0 - 40) Gr0[3]!, ptsN_eq_bytes 8 (S0 - 32) Gr0[5]!, ptsN_eq_bytes 8 (S0 - 24) Gr0[12]!,
    ptsN_eq_bytes 8 (S0 - 16) Gr0[13]!, ptsN_eq_bytes 8 (S0 - 8) Gr0[14]!]
  have hp1 : S0 - 40 + 8 = S0 - 32 := by bv_omega
  have hp2 : S0 - 32 + 8 = S0 - 24 := by bv_omega
  have hp3 : S0 - 24 + 8 = S0 - 16 := by bv_omega
  have hp4 : S0 - 16 + 8 = S0 - 8 := by bv_omega
  have hp5 : S0 - 8 + 8 = S0 := by bv_omega
  xstep Hc with P3 (v := Gr0[3]!)
  all_goals try (simp only [r4])
  all_goals try mside
  xstep Hc
  xstep Hc with P5 (v := Gr0[5]!)
  all_goals try (simp only [r4, hp1])
  all_goals try mside
  xstep Hc with P12 (v := Gr0[12]!)
  all_goals try (simp only [r4, hp1, hp2])
  all_goals try mside
  xstep Hc with P13 (v := Gr0[13]!)
  all_goals try (simp only [r4, hp1, hp2, hp3])
  all_goals try mside
  xstep Hc with P14 (v := Gr0[14]!)
  all_goals try (simp only [r4, hp1, hp2, hp3, hp4])
  all_goals try mside
  xstep Hc with Hr (v := ra)
  all_goals try (simp only [r4, hp1, hp2, hp3, hp4, hp5])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr0 S0 ra f ∧ (f .GPR)[0]! = R := by
    refine ⟨⟨hcfg, hrip, ?_, ?_⟩, ?_⟩
    · rw [hgpr]; xjts; rw [r4]; bv_omega
    · intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjts
      exact r15
    · rw [hgpr]; xjts; exact r14
  rw [← bytesOf_qword ra2]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  ihave H0 := ptsN_of_bytes $$ H0
  iapply K $$ %f %hret HA [H0 P3 P5 P12 P13 P14] Hr
  iapply slots_succ.2
  isplitl [H0]
  · iexists _; iexact H0
  rw [show S0 - 48 + 8 = S0 - 40 by bv_omega]
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [hp1]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [hp2]
  iapply slots_succ.2
  isplitl [P12]
  · iexists _; iexact P12
  rw [hp3]
  iapply slots_succ.2
  isplitl [P13]
  · iexists _; iexact P13
  rw [hp4]
  iapply slots_succ.2
  isplitl [P14]
  · iexists _; iexact P14
  iapply slots_zero

end SafeJIT.X86.Sep
