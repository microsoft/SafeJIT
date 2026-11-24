import SafeJIT.X86.Jit.XG.LoadStackA

/-! `load_stack`: the `P_REG` branch `0x40eaf8` (`MOV(j, rd, preg(k))`, then the epilogue). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xls_reg {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n rd : Nat} {k : Int} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 40 ≤ n) (hn8 : 8 * n ≤ sp.toNat) (hal : sp.toNat % 16 = 8) (hrd : rd < 16)
    (hk0 : 0 ≤ k) (hk : k < 2 ^ 27) (hl : s.buf.length + 128 < 2 ^ 29)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40eaf8#64) (h4 : (f .GPR)[4]! = sp - 8) (h7 : (f .GPR)[7]! = e.j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 rd) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 k)
    (hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ gP e Φ -∗ xgW e n sp s -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.emit 0 1 0x89 (Jit.preg k.toNat) false rd 0) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hmsb : (BitVec.ofInt 32 k).msb = false := by rw [xmt_ofInt k hk0]; exact xmt_msb _ (by omega)
  have y2 : gpr32 f 2 = BitVec.ofInt 32 k := h2
  generalize hG : f .GPR = G0 at *
  iintro #HP HW Hr Hk
  ihave #Hc := (gP_text.trans xlsCode_code) $$ HP
  ihave #HC := gP_ctx $$ HP
  ihave %hpr := rtCtx_pm $$ HC
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 by rfl, show sp - 24 - 8 = sp - 32 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega]
  -- mov %edx,%ecx
  xstep Hc
  rw [y2] at hgpr
  have z1 : gpr32 f 1 = BitVec.ofInt 32 k := by unfold gpr32; xreg; simp
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 16) w2]
  xstep Hc with P2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [show G0[4]! - 8 = sp - 16 from by rw [h4]; bv_omega])
  all_goals try mside
  -- xor %r9d,%r9d; sar $31,%ecx
  xstep Hc
  have z1' : gpr32 f 1 = BitVec.ofInt 32 k := by unfold gpr32; xreg; simp
  xstep Hc
  rw [z1'] at hgpr
  have z2 : gpr32 f 1 = 0#32 := by unfold gpr32; xreg; exact xmt_sar _ hmsb
  -- push %rsi
  have k6 : (f .GPR)[6]! = G0[6]! := by xreg
  rw [ptsN_eq_bytes 8 (sp - 24) w1]
  xstep Hc with P1 writes (bytesOf 8 G0[6]!)
  all_goals try (rw [k6])
  all_goals try (rw [show G0[4]! - 8 - 8 = sp - 24 from by rw [h4]; bv_omega])
  all_goals try mside
  -- xor %esi,%esi; shr $30,%ecx
  xstep Hc
  have z2' : gpr32 f 1 = 0#32 := by unfold gpr32; xreg; exact xmt_sar _ hmsb
  xstep Hc
  rw [z2'] at hgpr
  have z3 : gpr32 f 1 = 0#32 := by unfold gpr32; xreg; decide
  -- lea (%rdx,%rcx,1),%eax
  have z2d : gpr32 f 2 = BitVec.ofInt 32 k := by unfold gpr32; xreg; exact h2
  xstep Hc
  have z4 : gpr32 f 0 = BitVec.ofInt 32 k := by
    unfold gpr32; xreg
    first | rw [xmt_lea0 _ _ rfl] | rw [xmt_lea0 _ _ z2'] | rw [xmt_lea0 _ _ z3]
    exact h2
  have w4 : gpr32 f 1 = 0#32 := by unfold gpr32; xreg; decide
  -- mov $1,%edx; and $3,%eax; sub %ecx,%eax
  xstep Hc
  have z4' : gpr32 f 0 = BitVec.ofInt 32 k := by unfold gpr32; xreg; rw [xmt_lea0 _ _ rfl]; exact h2
  have w4' : gpr32 f 1 = 0#32 := by unfold gpr32; xreg; decide
  xstep Hc
  have z5 : gpr32 f 0 = BitVec.ofInt 32 k &&& 3#32 := by unfold gpr32; xreg; rw [z4']; simp
  have w5 : gpr32 f 1 = 0#32 := by unfold gpr32; xreg; decide
  xstep Hc
  have z6 : gpr32 f 0 = BitVec.ofInt 32 k &&& 3#32 := by unfold gpr32; xreg; rw [z5, w5]; simp
  -- mov $0x89,%ecx; cltq
  xstep Hc
  have z6' : gpr32 f 0 = BitVec.ofInt 32 k &&& 3#32 := by unfold gpr32; xreg; rw [z5, w5]; simp
  xstep Hc
  have r0 : (f .GPR)[0]! = BitVec.signExtend 64 (BitVec.ofInt 32 k &&& 3#32) := by xreg; rw [z6']
  have p4 : (f .GPR)[4]! = sp - 24 := by xreg; rw [h4]; bv_omega
  have pk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 9 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hcs i hi
  have p7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have p6 : (f .GPR)[6]!.setWidth 32 = 0#32 := by xreg; rfl
  have p2 : (f .GPR)[2]!.setWidth 32 = 1#32 := by xreg; rfl
  have p1 : (f .GPR)[1]!.setWidth 32 = 0x89#32 := by xreg; rfl
  have p9 : (f .GPR)[9]!.setWidth 8 = 0#8 := by xreg; rfl
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov 0x419dd0(,%rax,4),%r8d
  have hk4 : k.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
  ihave #Hj := vscore_pool_ro (pm := e.pm) hk4 $$ HC
  xstep Hc with Hj (v := BitVec.ofNat 32 (Jit.pool.getD (k.toNat % 4) 0))
  all_goals try (rw [r0])
  all_goals try (rw [xmt_preg_addr k hk0])
  all_goals try (simpa using (huser 0 (by simp [bytesOf])).canonical)
  all_goals try (rw [BitVec.add_zero]; exact hdat.load4 hfit)
  all_goals try (simpa using hdat.readable hfit hpr (n := 4) (off := 0) (by simp [bytesOf]))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (simpa using hdat.load4 hfit)
  -- call emit
  rw [ptsN_eq_bytes 8 (sp - 32) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40eb29#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [show G1[4]! - 8 = sp - 32 from by rw [p4]; bv_omega])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [p4]
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 4 ∧ i ≠ 8 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact pk i hi
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact p7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := s) (va := G0[6]!) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := Jit.preg k.toNat) (rm := rd) (mem := false) (disp := 0) hce (by omega)
    (by xreg; exact p6) (by xreg; exact p2) (by xreg; exact p1) (by xreg; simp [Jit.preg, Jit.NPOOL])
    (by xreg; exact p9)
    h6 (by decide) (by decide) (by decide) (by decide) (vscore_preg_lt _) hrd (by omega) (by omega)
    (by omega))
  ihave HM := M
  rw [show sp - 32 = sp - 24 - 8 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [P1 P2] P0
  · unfold emitArgs
    rw [h4d, show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
    ihave P1 := ptsN_of_bytes $$ P1
    ihave P2 := ptsN_of_bytes $$ P2
    iframe P1 P2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨P1, P2⟩ HW
  rw [h4d, show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
  have gk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := fun i hi => by rw [hk2 i hi, hfk i hi]
  clear hgpr hcfg hrip M hce hfk hk2
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x89 (Jit.preg k.toNat) false rd 0) e.i s).2 = s1 at *
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rax; pop %rdx; jmp; add $8,%rsp; ret
  rw [ptsN_eq_bytes 8 (sp - 24) G0[6]!, ptsN_eq_bytes 8 (sp - 16) 0]
  xstep Hc with P1 (v := G0[6]!)
  all_goals try (rw [h42])
  all_goals try mside
  have q4 : (f2 .GPR)[4]! = sp - 16 := by xreg; rw [h42]; bv_omega
  have qk : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 0 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi
  clear hgpr
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc with P2 (v := 0)
  all_goals try (rw [q4])
  all_goals try mside
  have q4' : (f2 .GPR)[4]! = sp - 8 := by xreg; rw [q4]; bv_omega
  have qk' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 2 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi
  clear hgpr
  generalize hG4 : f2 .GPR = G4 at *
  xstep Hc
  xstep Hc
  have q4'' : (f2 .GPR)[4]! = sp := by xreg; rw [q4']; bv_omega
  have qk'' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi
    have hx : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk' i hi
  clear hgpr
  generalize hG5 : f2 .GPR = G5 at *
  xstep Hc with Hr (v := ra)
  all_goals try (rw [q4''])
  all_goals try (exact hdat.load8 hfit)
  all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
  have hret : XRet Gr sp ra f2 := by
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4'']
    · intro i hi
      have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), qk'' i hi]
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  iapply Hk $$ %f2 %hret [HW Hf P1 P2] Hr
  isplitr
  · ipureintro; trivial
  iapply (xgW_pop (e := e) 3 (by omega) (by omega))
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl, show n - 3 = n - 4 + 1 by omega]
  iframe HW
  iapply slots_succ.2
  isplitl [P1]
  · iexists _; iexact P1
  rw [show sp - 24 + 8 = sp - 16 by bv_omega]
  iapply slots_succ.2
  isplitl [P2]
  · iexists _; iexact P2
  iexact Hf

end SafeJIT.X86.Sep
