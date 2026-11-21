import SafeJITX86.Jit.XG.CompilePassE

/-! # `compile_pass`: the allocations of `stype`, `ssrc`, `ltype` (`0x411342` → `0x41138a`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep.XCp
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xcp_cm (n : Nat) (hn : n ≤ 65535) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (if BitVec.ofBool (BitVec.ofNat 32 n == 0) = 1#1 then 1#32 else BitVec.ofNat 32 n))) =
    BitVec.ofNat 64 (max n 1) := by
  by_cases h : n = 0
  · subst h; decide
  · have h1 : (BitVec.ofNat 32 n == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h2
      have := congrArg BitVec.toNat h2; simp at this; omega
    rw [h1, if_neg (by decide), BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq,
      xjt_sx _ (by omega), show max n 1 = n by omega]

theorem xcp_e1 (S : Addr) : S + 40#64 - 176 = S - 136#64 := by bv_omega
theorem xcp_e2 (S : Addr) : S + 40#64 - 48 = S - 8#64 := by bv_omega
theorem xcp_e3 (S : Addr) : S - 8#64 = S + 40#64 - 48 := by bv_omega
theorem xcp_e4 (S : Addr) : S + 40#64 - 40 = S := by bv_omega
theorem xcp_e5 (S : Addr) : S - 8#64 + 8 = S := by bv_omega

section
variable [HG : HeapGS] [SafeJIT.Holds xmalloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- The allocations of `stype`, `ssrc` and `ltype`, `0x411342` → `0x41138a`. -/
theorem xcp_a2 {E : CoPset} {Φ : Byte → IP} {g : Regs} {S p R13 : Addr} {os : OS} {pm : Perm}
    {fi : FnInfo} (hcfg : Cfg g) (hrip : g .RIP = 0x411342#64) (h4 : (g .GPR)[4]! = S)
    (h5 : (g .GPR)[5]! = p) (h12 : (g .GPR)[12]! = S + 0x30#64) (h13 : (g .GPR)[13]! = R13)
    (hms1 : 1 ≤ fi.fc.maxStack) (hms : fi.fc.maxStack ≤ 30001) (hnl : fi.fc.nlocals ≤ 65535) :
    ⊢ codeAt 0x4112c0#64 xcpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      ptsN (S + 0x30#64 + 320#64) (.own 1) rwPerm 8 0 -∗ ptsN (S + 0x30#64 + 328#64) (.own 1) rwPerm 8 0 -∗
      ptsN (S + 0x30#64 + 336#64) (.own 1) rwPerm 8 0 -∗
      (∀ g' ps pq pl, ⌜Cfg g' ∧ g' .RIP = 0x41138a#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[5]! = p ∧
          (g' .GPR)[12]! = S + 0x30#64 ∧ (g' .GPR)[7]! = S + 0x30#64 ∧ (g' .GPR)[3]! = 0#64 ∧
          (g' .GPR)[13]! = R13⌝ -∗
        slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
        ptsN (S + 0x30#64 + 320#64) (.own 1) rwPerm 8 ps -∗ mblock ps fi.fc.maxStack (List.replicate fi.fc.maxStack 0) -∗
        ptsN (S + 0x30#64 + 328#64) (.own 1) rwPerm 8 pq -∗
        mblock pq (4 * fi.fc.maxStack) (List.replicate (4 * fi.fc.maxStack) 0) -∗
        ptsN (S + 0x30#64 + 336#64) (.own 1) rwPerm 8 pl -∗
        mblock pl (max fi.fc.nlocals 1) (List.replicate (max fi.fc.nlocals 1) 0) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hfn Hm Hr Hos Hst Her HA P320 P328 P336 K
  ihave #Hms := xcp_fnms $$ Hfn
  ihave #Hnl := xcp_fnnl $$ Hfn
  generalize hG : g .GPR = G0 at *
  -- movslq 0x18(%rbp),%rdi; call xmalloc (stype)
  rw [ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  xstep Hc with Hms (v := BitVec.ofNat 32 fi.fc.maxStack)
  xside (rw [h5]; pside)
  rw [← ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  have a7 : (f .GPR)[7]! = BitVec.ofNat 64 fi.fc.maxStack := by xreg; exact xjt_sx _ (by omega)
  have a4 : (f .GPR)[4]! = S := by xk h4
  have a5 : (f .GPR)[5]! = p := by xk h5
  have a12 : (f .GPR)[12]! = S + 0x30#64 := by xk h12
  have a13 : (f .GPR)[13]! = R13 := by xk h13
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  clear hgpr
  ihave ⟨⟨%w8, HW⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (S - 8#64) w8]
  obtain ⟨ra1, hra⟩ : ∃ v : BitVec 64, v = 0x41134b#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  xside (rw [show G1[4]! - 8 = S - 8#64 by rw [a4]; rfl])
  xmsr
  have M := xjt_xm (E := E) (Φ := Φ) (S := S + 40#64) (ra := ra1) (os := os) (pm := pm) (n := fi.fc.maxStack)
    hcfg (by rw [hrip]) (by xreg; rw [a4]; exact xcp_e3 S) (by xreg; exact a7) (by omega) (by omega)
  rw [xcp_e1, xcp_e2] at M
  iapply M $$ HC HΦ Hm Hos Hst Her HA HW
  iintro %g1 %⟨hc1, hr1, h41, hk1⟩ Hps Hm Hos Hst Her HA HW
  have b4 : (g1 .GPR)[4]! = S := by rw [h41]; exact xcp_e4 S
  have b5 : (g1 .GPR)[5]! = p := (hk1 5 (by decide)).trans (by xk a5)
  have b12 : (g1 .GPR)[12]! = S + 0x30#64 := (hk1 12 (by decide)).trans (by xk a12)
  have b13 : (g1 .GPR)[13]! = R13 := (hk1 13 (by decide)).trans (by xk a13)
  subst hra
  clear hk1 h41 hcfg hrip hgpr M hzf hsf hpf hcf hof hzmm
  generalize hG2 : g1 .GPR = G2 at *
  generalize hps : G2[0]! = ps at *
  -- movslq 0x18(%rbp),%rdi; mov %rax,0x170(%rsp); shl $2,%rdi; call xmalloc (ssrc)
  rw [ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  xstep Hc with Hms (v := BitVec.ofNat 32 fi.fc.maxStack)
  xside (rw [b5]; pside)
  rw [← ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  rw [ptsN_eq_bytes 8 (S + 0x30#64 + 320#64) 0]
  xstep Hc with P320 writes (bytesOf 8 ps)
  xside (rw [show G2[4]! + 368#64 = S + 0x30#64 + 320#64 by rw [b4, BitVec.add_assoc]; rfl])
  xside (rw [hps])
  xms
  xstep Hc
  have c7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * fi.fc.maxStack) := by xreg; exact xcp_sh4 _ (by omega)
  have c4 : (f .GPR)[4]! = S := by xk b4
  have c5 : (f .GPR)[5]! = p := by xk b5
  have c12 : (f .GPR)[12]! = S + 0x30#64 := by xk b12
  have c13 : (f .GPR)[13]! = R13 := by xk b13
  clear hzf hsf hpf hcf hof hzmm
  generalize hG3 : f .GPR = G3 at *
  clear hgpr
  ihave ⟨%w9, HW⟩ : ∃ w : BitVec (8 * 8), ptsN (S - 8#64) (.own 1) rwPerm 8 w $$ [HW]
  · iexists _; iexact HW
  rw [ptsN_eq_bytes 8 (S - 8#64) w9]
  obtain ⟨ra2, hra⟩ : ∃ v : BitVec 64, v = 0x411360#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra2)
  xside (rw [show G3[4]! - 8 = S - 8#64 by rw [c4]; rfl])
  xmsr
  have M := xjt_xm (E := E) (Φ := Φ) (S := S + 40#64) (ra := ra2) (os := os) (pm := pm) (n := 4 * fi.fc.maxStack)
    hcfg (by rw [hrip]) (by xreg; rw [c4]; exact xcp_e3 S) (by xreg; exact c7) (by omega) (by omega)
  rw [xcp_e1, xcp_e2] at M
  iapply M $$ HC HΦ Hm Hos Hst Her HA HW
  iintro %g2 %⟨hc2, hr2, h42, hk2⟩ Hpq Hm Hos Hst Her HA HW
  have d4 : (g2 .GPR)[4]! = S := by rw [h42]; exact xcp_e4 S
  have d5 : (g2 .GPR)[5]! = p := (hk2 5 (by decide)).trans (by xk c5)
  have d12 : (g2 .GPR)[12]! = S + 0x30#64 := (hk2 12 (by decide)).trans (by xk c12)
  have d13 : (g2 .GPR)[13]! = R13 := (hk2 13 (by decide)).trans (by xk c13)
  subst hra
  clear hk2 h42 hcfg hrip hgpr M hzf hsf hpf hcf hof hzmm
  generalize hG4 : g2 .GPR = G4 at *
  generalize hpq : G4[0]! = pq at *
  -- mov $1,%edx; mov %rax,0x178(%rsp); mov 0x14(%rbp),%eax; test; cmove %edx,%eax; xor %ebx,%ebx;
  -- movslq %eax,%rdi; call xmalloc (ltype)
  xstep Hc
  have e2 : (f .GPR)[2]! = 1#64 := by xreg; try rfl
  have e0 : (f .GPR)[0]! = pq := by xk hpq
  have e4 : (f .GPR)[4]! = S := by xk d4
  have e5 : (f .GPR)[5]! = p := by xk d5
  have e12 : (f .GPR)[12]! = S + 0x30#64 := by xk d12
  have e13 : (f .GPR)[13]! = R13 := by xk d13
  clear hzf hsf hpf hcf hof hzmm
  generalize hG5 : f .GPR = G5 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S + 0x30#64 + 328#64) 0]
  xstep Hc with P328 writes (bytesOf 8 pq)
  xside (rw [show G5[4]! + 376#64 = S + 0x30#64 + 328#64 by rw [e4, BitVec.add_assoc]; rfl])
  xside (rw [e0])
  xms
  rw [ptsN_eq_bytes 4 (p + 20#64) (BitVec.ofNat 32 fi.fc.nlocals)]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  xside (rw [e5]; pside)
  rw [← ptsN_eq_bytes 4 (p + 20#64) (BitVec.ofNat 32 fi.fc.nlocals)]
  have t0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.nlocals := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp
  have t2 : gpr32 f 2 = 1#32 := by unfold gpr32; xreg; rw [e2]; rfl
  have t4 : (f .GPR)[4]! = S := by xk e4
  have t5 : (f .GPR)[5]! = p := by xk e5
  have t12 : (f .GPR)[12]! = S + 0x30#64 := by xk e12
  have t13 : (f .GPR)[13]! = R13 := by xk e13
  clear hzf hsf hpf hcf hof hzmm
  generalize hG6 : f .GPR = G6 at *
  clear hgpr
  xstep Hc
  have u0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.nlocals := by
    unfold gpr32 at t0 ⊢; rw [hG6] at t0; xk t0
  have u2 : gpr32 f 2 = 1#32 := by
    unfold gpr32 at t2 ⊢; rw [hG6] at t2; xk t2
  xstep Hc
  have v0 : (f .GPR)[0]! = BitVec.setWidth 64 (if BitVec.ofBool (BitVec.ofNat 32 fi.fc.nlocals == 0) = 1#1
      then 1#32 else BitVec.ofNat 32 fi.fc.nlocals) := by
    xreg; rw [t0, u0, u2]
  have v4 : (f .GPR)[4]! = S := by xk t4
  have v5 : (f .GPR)[5]! = p := by xk t5
  have v12 : (f .GPR)[12]! = S + 0x30#64 := by xk t12
  have v13 : (f .GPR)[13]! = R13 := by xk t13
  clear hzf hsf hpf hcf hof hzmm u0 u2 t0 t2
  generalize hG7 : f .GPR = G7 at *
  clear hgpr
  xstep Hc
  have x0 : (f .GPR)[0]! = BitVec.setWidth 64 (if BitVec.ofBool (BitVec.ofNat 32 fi.fc.nlocals == 0) = 1#1
      then 1#32 else BitVec.ofNat 32 fi.fc.nlocals) := by xk v0
  xstep Hc
  have w7 : (f .GPR)[7]! = BitVec.ofNat 64 (max fi.fc.nlocals 1) := by
    xreg; unfold gpr32; rw [x0]; exact xcp_cm _ hnl
  have w3 : (f .GPR)[3]! = 0#64 := by xreg; try rfl
  have w4 : (f .GPR)[4]! = S := by xk v4
  have w5 : (f .GPR)[5]! = p := by xk v5
  have w12 : (f .GPR)[12]! = S + 0x30#64 := by xk v12
  have w13 : (f .GPR)[13]! = R13 := by xk v13
  clear hzf hsf hpf hcf hof hzmm x0 v0
  generalize hG8 : f .GPR = G8 at *
  clear hgpr
  ihave ⟨%w10, HW⟩ : ∃ w : BitVec (8 * 8), ptsN (S - 8#64) (.own 1) rwPerm 8 w $$ [HW]
  · iexists _; iexact HW
  rw [ptsN_eq_bytes 8 (S - 8#64) w10]
  obtain ⟨ra3, hra⟩ : ∃ v : BitVec 64, v = 0x41137f#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra3)
  xside (rw [show G8[4]! - 8 = S - 8#64 by rw [w4]; rfl])
  xmsr
  have q4 : (f .GPR)[4]! = S + 40#64 - 48 := by xreg; rw [w4]; exact xcp_e3 S
  have q7 : (f .GPR)[7]! = BitVec.ofNat 64 (max fi.fc.nlocals 1) := by xreg; exact w7
  have qn1 : 1 ≤ max fi.fc.nlocals 1 := Nat.le_max_right _ _
  have qn2 : max fi.fc.nlocals 1 < 2 ^ 32 := by rw [Nat.max_def]; split <;> omega
  have M := xjt_xm (E := E) (Φ := Φ) (S := S + 40#64) (ra := ra3) (os := os) (pm := pm)
    (n := max fi.fc.nlocals 1) hcfg (by rw [hrip]) q4 q7 qn1 qn2
  rw [xcp_e1, xcp_e2] at M
  iapply M $$ HC HΦ Hm Hos Hst Her HA HW
  iintro %g3 %⟨hc3, hr3, h43, hk3⟩ Hpl Hm Hos Hst Her HA HW
  have y4 : (g3 .GPR)[4]! = S := by rw [h43]; exact xcp_e4 S
  have y3 : (g3 .GPR)[3]! = 0#64 := (hk3 3 (by decide)).trans (by xk w3)
  have y5 : (g3 .GPR)[5]! = p := (hk3 5 (by decide)).trans (by xk w5)
  have y12 : (g3 .GPR)[12]! = S + 0x30#64 := (hk3 12 (by decide)).trans (by xk w12)
  have y13 : (g3 .GPR)[13]! = R13 := (hk3 13 (by decide)).trans (by xk w13)
  subst hra
  clear hk3 h43 hcfg hrip hgpr M hzf hsf hpf hcf hof hzmm
  generalize hG9 : g3 .GPR = G9 at *
  generalize hpl : G9[0]! = pl at *
  -- mov %r12,%rdi; mov %rax,0x180(%rsp)
  xstep Hc
  have z7 : (f .GPR)[7]! = S + 0x30#64 := by xk y12
  have z0 : (f .GPR)[0]! = pl := by xk hpl
  have z3 : (f .GPR)[3]! = 0#64 := by xk y3
  have z4 : (f .GPR)[4]! = S := by xk y4
  have z5 : (f .GPR)[5]! = p := by xk y5
  have z12 : (f .GPR)[12]! = S + 0x30#64 := by xk y12
  have z13 : (f .GPR)[13]! = R13 := by xk y13
  clear hzf hsf hpf hcf hof hzmm
  generalize hG10 : f .GPR = G10 at *
  clear hgpr
  rw [ptsN_eq_bytes 8 (S + 0x30#64 + 336#64) 0]
  xstep Hc with P336 writes (bytesOf 8 pl)
  xside (rw [show G10[4]! + 384#64 = S + 0x30#64 + 336#64 by rw [z4, BitVec.add_assoc]; rfl])
  xside (rw [z0])
  xms
  ihave Hr := slots_of_ptsN $$ HW
  ihave P320 : ptsN (S + 0x30#64 + 320#64) (.own 1) rwPerm 8 ps $$ [P320]
  · rw [ptsN_eq_bytes 8 (S + 0x30#64 + 320#64) ps]; iexact P320
  ihave P328 : ptsN (S + 0x30#64 + 328#64) (.own 1) rwPerm 8 pq $$ [P328]
  · rw [ptsN_eq_bytes 8 (S + 0x30#64 + 328#64) pq]; iexact P328
  ihave P336 : ptsN (S + 0x30#64 + 336#64) (.own 1) rwPerm 8 pl $$ [P336]
  · rw [ptsN_eq_bytes 8 (S + 0x30#64 + 336#64) pl]; iexact P336
  iapply K $$ %f %ps %pq %pl %⟨hcfg, hrip, by xk z4, by xk z5, by xk z12, by xk z7, by xk z3, by xk z13⟩
    Hm Hr Hos Hst Her HA P320 Hps P328 Hpq P336 Hpl

end

end SafeJIT.X86.Sep.XCp
