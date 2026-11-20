import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhStrategy

/-! `strategy.isra.0` for `gen_binop`: `xh_strategy_spec` plus "`r8` is preserved" (the caller's
integer path reads `fn` from `r8` after the call). -/
set_option linter.unusedSectionVars false
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option hygiene false in
macro "xgbo_sret" : tactic => `(tactic| (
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
  iapply K $$ %f %hret [Hcd Hfb] Hra
  isplitr
  · ipureintro
    refine ⟨?_, ?_⟩
    · rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne]
      rw [xh_strategy_bv, hb]
      try rw [hc]
      generalize i.fc.code.getD pc 0 = c at *
      unfold xhStratBV
      clear hb hx h2 hG
      bv_decide
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  · isplitl [Hcd]
    · iexact Hcd
    · iexact Hfb))

set_option maxHeartbeats 8000000 in
theorem xgbo_strat {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {dqc dqf : DFrac} {i : Jit.JIn} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b9b0#64) (hpr' : pm'.r = true)
    (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc)
    (hpc : pc < i.fc.code.length) (hpf : pc < i.fb.length) (hpc' : pc < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ bytesQ (f .GPR)[7]! dqc rwPerm i.fc.code -∗ bytesQ (f .GPR)[6]! dqf rwPerm i.fb -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (Jit.strategy i pc) ∧ (f' .GPR)[8]! = (f .GPR)[8]!⌝ ∗
        bytesQ (f .GPR)[7]! dqc rwPerm i.fc.code ∗ bytesQ (f .GPR)[6]! dqf rwPerm i.fb)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  iintro #HR #HΦ Hcd Hfb Hra K
  ihave #Hc := (rtCtx_text.trans xh_strat_code) $$ HR
  have hx : BitVec.signExtend 64 (gpr32 f 2) = BitVec.ofNat 64 pc := by
    simp only [gpr32, hG, h2]
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [BitVec.msb_eq_decide]; simp; omega
  have hpF : pc < i.fb.length := hpf
  clear hpf
  xstep Hc
  rw [hx] at hgpr
  xstep Hc with Hfb (v := i.fb.getD pc 0)
  · exact (huser pc hpF).canonical
  · exact hdat.load1 hpF
  · exact hdat.readable hfit rfl (n := 1) (off := pc) (by omega)
  generalize hb : i.fb.getD pc 0 = b at *
  repeat' xhs_step
  rotate_left
  · xstep Hc with Hcd (v := i.fc.code.getD pc 0)
    · exact (huser pc hpc).canonical
    · exact hdat.load1 hpc
    · exact hdat.readable hfit rfl (n := 1) (off := pc) (by omega)
    generalize hc : i.fc.code.getD pc 0 = c at *
    xhs_fix
    repeat' xhs_step
    all_goals xgbo_sret
  · xgbo_sret

end SafeJIT.X86.Sep
