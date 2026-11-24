import SafeJIT.X86.Jit.XG.FlushBelowA

/-! `flush_below`: the tail (`0x40cfef`: `pb := d` if `pb < d`) and the epilogue (`0x40cffb`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxHeartbeats 16000000 in
/-- `add $8,%rsp; pop %rbx; pop %rbp; pop %r12; pop %r13; ret`. -/
theorem xfb_epi {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {Gr : Vector (BitVec 64) 16}
    {sp ra : Addr} {dq : DFrac} {pm : Perm} {T : Jit.JS} (hpm : pm.r = true) (hn : 50 ≤ n)
    (hn8 : 8 * n ≤ sp.toNat) (f : Regs) (hcfg : Cfg f) (hrip : f .RIP = 0x40cffb#64)
    (h4 : (f .GPR)[4]! = sp - 40)
    (hk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]!) :
    ⊢ gP e Φ -∗ xgW e (n - 5) (sp - 40) T -∗ (∃ w : BitVec (8 * 8), ptsN (sp - 40) (.own 1) rwPerm 8 w) -∗
      ptsN (sp - 32) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 24) (.own 1) rwPerm 8 Gr[5]! -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[12]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[13]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp T)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HP HW Hs1 P3 P5 P12 P13 Hr Hk
  ihave #Hc := (gP_text.trans xfbCode_code) $$ HP
  xstep Hc
  have v4 : (f .GPR)[4]! = sp - 32 := by xreg; rw [h4]; bv_omega
  have vk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → i ≠ 12 → i ≠ 13 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi a b c d
    have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hk i hi a b c d
  clear hgpr h4 hk
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [v4])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (rw [show G1[4]! + 8 = sp - 24 by rw [v4]; bv_omega])
  all_goals try (rw [v4])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (rw [show G1[4]! + 8 + 8 = sp - 16 by rw [v4]; bv_omega])
  all_goals try (rw [v4])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (rw [show G1[4]! + 8 + 8 + 8 = sp - 8 by rw [v4]; bv_omega])
  all_goals try (rw [v4])
  all_goals try mside
  have w4 : (f .GPR)[4]! = sp := by xreg; rw [v4]; bv_omega
  have wk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    by_cases a : i = 3
    · subst a; xreg
    by_cases b : i = 5
    · subst b; xreg
    by_cases c : i = 12
    · subst c; xreg
    by_cases d : i = 13
    · subst d; xreg
    have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact vk i hi a b c d
  clear hgpr v4 vk
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [w4])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, w4]
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), wk i hi]
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  iapply Hk $$ %f %hret [HW Hs1 P3 P5 P12 P13] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 5 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  iframe HW
  iapply slots_succ.2
  isplitl [Hs1]
  · iexact Hs1
  rw [show sp - 40 + 8 = sp - 32 by bv_omega]
  iapply slots_succ.2
  isplitl [P3]
  · iexists _; iexact P3
  rw [show sp - 32 + 8 = sp - 24 by bv_omega]
  iapply slots_succ.2
  isplitl [P5]
  · iexists _; iexact P5
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2
  isplitl [P12]
  · iexists _; iexact P12
  rw [show sp - 16 + 8 = sp - 8 by bv_omega]
  iapply slots_succ.2
  isplitl [P13]
  · iexists _; iexact P13
  iapply slots_zero

end SafeJIT.X86.Sep
