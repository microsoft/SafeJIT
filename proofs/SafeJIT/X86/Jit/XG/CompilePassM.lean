import SafeJIT.X86.Jit.XG.CompilePassG

/-! # `compile_pass`: the allocations of `pkind`, `parg` and their `memset`s (`0x41172b` → `0x4117a0`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep.XCp
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xcp_lo (x : BitVec 32) : BitVec.setWidth 32 (BitVec.signExtend 64 x) = x := by bv_decide

theorem xcp_sh8 (N : Nat) (hN : N ≤ 65535) :
    BitVec.signExtend 64 (BitVec.ofNat 32 N) <<< (3#8 &&& 63#8) = BitVec.ofNat 64 (8 * N) := by
  have h0 : ∀ b : BitVec 32, b < 65536#32 →
      BitVec.signExtend 64 b <<< (3#8 &&& 63#8) = BitVec.setWidth 64 b * 8#64 := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

theorem xcp_cm8 (n : Nat) (h1 : 1 ≤ n) (hn : n ≤ 65535) (r x : BitVec 64) (hx : x = BitVec.ofNat 64 (8 * n)) :
    (if BitVec.ofBool (BitVec.ofNat 32 n == 0) = 1#1 then r else x) = BitVec.ofNat 64 (8 * max n 1) := by
  have h : (BitVec.ofNat 32 n == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h2
    have := congrArg BitVec.toNat h2; simp at this; omega
  rw [h, if_neg (by decide), hx, show max n 1 = n by omega]

section
variable [HG : HeapGS] [SafeJIT.Holds xmalloc_spec.Stmt] [SafeJIT.Holds memset_spec.Stmt]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- The allocations of `pkind` and `parg` and their `memset`s, `0x41172b` → `0x4117a0`. -/
theorem xcp_a3 {E : CoPset} {Φ : Byte → IP} {g : Regs} {S p R13 : Addr} {os : OS} {pm : Perm}
    {fi : FnInfo} (hcfg : Cfg g) (hrip : g .RIP = 0x41172b#64) (h4 : (g .GPR)[4]! = S)
    (h5 : (g .GPR)[5]! = p) (h12 : (g .GPR)[12]! = S + 0x30#64) (h13 : (g .GPR)[13]! = R13)
    (h3 : (g .GPR)[3]! = 1#64) (h14 : (g .GPR)[14]! = 8#64) (hms1 : 1 ≤ fi.fc.maxStack)
    (hms : fi.fc.maxStack ≤ 30001) :
    ⊢ codeAt 0x411660#64 xcpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      ptsN (S + 0x30#64 + 384#64) (.own 1) rwPerm 8 0 -∗ ptsN (S + 0x30#64 + 392#64) (.own 1) rwPerm 8 0 -∗
      (∀ g' pk pa, ⌜Cfg g' ∧ g' .RIP = 0x4117a0#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[5]! = p ∧
          (g' .GPR)[12]! = S + 0x30#64 ∧ (g' .GPR)[7]! = S + 0x30#64 ∧ (g' .GPR)[3]! = 0#64 ∧
          (g' .GPR)[13]! = R13⌝ -∗
        slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
        ptsN (S + 0x30#64 + 384#64) (.own 1) rwPerm 8 pk -∗
        mblock pk (max fi.fc.maxStack 1) (List.replicate (max fi.fc.maxStack 1) 0) -∗
        ptsN (S + 0x30#64 + 392#64) (.own 1) rwPerm 8 pa -∗
        mblock pa (8 * max fi.fc.maxStack 1) (List.replicate (8 * max fi.fc.maxStack 1) 0) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hfn Hm Hr Hos Hst Her HA P384 P392 K
  ihave #Hms := xcp_fnms $$ Hfn
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HC
  generalize hG : g .GPR = G0 at *
  -- mov 0x18(%rbp),%eax; test %eax,%eax; cmove %ebx,%eax; movslq %eax,%rdi; call xmalloc (pkind)
  rw [ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  xstep Hc with Hms (v := BitVec.ofNat 32 fi.fc.maxStack)
  xside (rw [h5]; pside)
  rw [← ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  have t0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.maxStack := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp
  have t2 : gpr32 f 3 = 1#32 := by unfold gpr32; xreg; rw [h3]; rfl
  have t3 : (f .GPR)[3]! = 1#64 := by xk h3
  have t4 : (f .GPR)[4]! = S := by xk h4
  have t5 : (f .GPR)[5]! = p := by xk h5
  have t12 : (f .GPR)[12]! = S + 0x30#64 := by xk h12
  have t13 : (f .GPR)[13]! = R13 := by xk h13
  have t14 : (f .GPR)[14]! = 8#64 := by xk h14
  clear hzf hsf hpf hcf hof hzmm
  generalize hG6 : f .GPR = G6 at *
  clear hgpr
  xstep Hc
  have u0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.maxStack := by
    unfold gpr32 at t0 ⊢; rw [hG6] at t0; xk t0
  have u2 : gpr32 f 3 = 1#32 := by
    unfold gpr32 at t2 ⊢; rw [hG6] at t2; xk t2
  xstep Hc
  have v0 : (f .GPR)[0]! = BitVec.setWidth 64 (if BitVec.ofBool (BitVec.ofNat 32 fi.fc.maxStack == 0) = 1#1
      then 1#32 else BitVec.ofNat 32 fi.fc.maxStack) := by
    xreg; rw [t0, u0, u2]
  have v3 : (f .GPR)[3]! = 1#64 := by xk t3
  have v4 : (f .GPR)[4]! = S := by xk t4
  have v5 : (f .GPR)[5]! = p := by xk t5
  have v12 : (f .GPR)[12]! = S + 0x30#64 := by xk t12
  have v13 : (f .GPR)[13]! = R13 := by xk t13
  have v14 : (f .GPR)[14]! = 8#64 := by xk t14
  clear hzf hsf hpf hcf hof hzmm u0 u2 t0 t2
  generalize hG7 : f .GPR = G7 at *
  clear hgpr
  xstep Hc
  have w7 : (f .GPR)[7]! = BitVec.ofNat 64 (max fi.fc.maxStack 1) := by
    xreg; unfold gpr32; first | rw [v0] | rw [hG7, v0] | (simp only [hG7]; rw [v0])
    exact xcp_cm _ (by omega)
  have w3 : (f .GPR)[3]! = 1#64 := by xk v3
  have w4 : (f .GPR)[4]! = S := by xk v4
  have w5 : (f .GPR)[5]! = p := by xk v5
  have w12 : (f .GPR)[12]! = S + 0x30#64 := by xk v12
  have w13 : (f .GPR)[13]! = R13 := by xk v13
  have w14 : (f .GPR)[14]! = 8#64 := by xk v14
  clear hzf hsf hpf hcf hof hzmm v0
  generalize hG8 : f .GPR = G8 at *
  clear hgpr
  ihave ⟨⟨%w8, HW⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (S - 8#64) w8]
  obtain ⟨ra1, hra⟩ : ∃ v : BitVec 64, v = 0x41173b#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  xside (rw [show G8[4]! - 8 = S - 8#64 by rw [w4]; rfl])
  xmsr
  have q4 : (f .GPR)[4]! = S + 40#64 - 48 := by xreg; rw [w4]; exact xcp_e3 S
  have q7 : (f .GPR)[7]! = BitVec.ofNat 64 (max fi.fc.maxStack 1) := by xreg; exact w7
  have qn1 : 1 ≤ max fi.fc.maxStack 1 := Nat.le_max_right _ _
  have qn2 : max fi.fc.maxStack 1 < 2 ^ 32 := by rw [Nat.max_def]; split <;> omega
  have M := xjt_xm (E := E) (Φ := Φ) (S := S + 40#64) (ra := ra1) (os := os) (pm := pm)
    (n := max fi.fc.maxStack 1) hcfg (by rw [hrip]) q4 q7 qn1 qn2
  rw [xcp_e1, xcp_e2] at M
  iapply M $$ HC HΦ Hm Hos Hst Her HA HW
  iintro %g1 %⟨hc1, hr1, h41, hk1⟩ Hpk Hm Hos Hst Her HA HW
  have y4 : (g1 .GPR)[4]! = S := by rw [h41]; exact xcp_e4 S
  have y3 : (g1 .GPR)[3]! = 1#64 := (hk1 3 (by decide)).trans (by xk w3)
  have y5 : (g1 .GPR)[5]! = p := (hk1 5 (by decide)).trans (by xk w5)
  have y12 : (g1 .GPR)[12]! = S + 0x30#64 := (hk1 12 (by decide)).trans (by xk w12)
  have y13 : (g1 .GPR)[13]! = R13 := (hk1 13 (by decide)).trans (by xk w13)
  have y14 : (g1 .GPR)[14]! = 8#64 := (hk1 14 (by decide)).trans (by xk w14)
  subst hra
  clear hk1 h41 hcfg hrip hgpr M hzf hsf hpf hcf hof hzmm
  generalize hG9 : g1 .GPR = G9 at *
  generalize hpk : G9[0]! = pk at *
  -- movslq 0x18(%rbp),%rdi; mov %rax,0x1b0(%rsp); mov %rdi,%rax; shl $3,%rdi
  rw [ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  xstep Hc with Hms (v := BitVec.ofNat 32 fi.fc.maxStack)
  xside (rw [y5]; pside)
  rw [← ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  rw [ptsN_eq_bytes 8 (S + 0x30#64 + 384#64) 0]
  xstep Hc with P384 writes (bytesOf 8 pk)
  xside (rw [show G9[4]! + 432#64 = S + 0x30#64 + 384#64 by rw [y4, BitVec.add_assoc]; rfl])
  xside (rw [hpk])
  xms
  xstep Hc
  xstep Hc
  have k0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.maxStack := by unfold gpr32; xreg; exact xcp_lo _
  have k7 : (f .GPR)[7]! = BitVec.ofNat 64 (8 * fi.fc.maxStack) := by xreg; exact xcp_sh8 _ (by omega)
  have k3 : (f .GPR)[3]! = 1#64 := by xk y3
  have k4 : (f .GPR)[4]! = S := by xk y4
  have k5 : (f .GPR)[5]! = p := by xk y5
  have k12 : (f .GPR)[12]! = S + 0x30#64 := by xk y12
  have k13 : (f .GPR)[13]! = R13 := by xk y13
  have k14 : (f .GPR)[14]! = 8#64 := by xk y14
  clear hzf hsf hpf hcf hof hzmm
  generalize hGa : f .GPR = Ga at *
  clear hgpr
  -- test %eax,%eax; cmove %r14,%rdi
  xstep Hc
  have l7 : (f .GPR)[7]! = BitVec.ofNat 64 (8 * fi.fc.maxStack) := by xk k7
  have l14 : (f .GPR)[14]! = 8#64 := by xk k14
  xstep Hc
  have m7 : (f .GPR)[7]! = BitVec.ofNat 64 (8 * max fi.fc.maxStack 1) := by
    xreg; rw [k0]; first | rw [l7, l14] | (rw [hGa] at l7 l14; rw [l7, l14]) | skip
    exact xcp_cm8 _ hms1 (by omega) _ _ k7
  have m3 : (f .GPR)[3]! = 1#64 := by xk k3
  have m4 : (f .GPR)[4]! = S := by xk k4
  have m5 : (f .GPR)[5]! = p := by xk k5
  have m12 : (f .GPR)[12]! = S + 0x30#64 := by xk k12
  have m13 : (f .GPR)[13]! = R13 := by xk k13
  have m14 : (f .GPR)[14]! = 8#64 := by xk k14
  clear hzf hsf hpf hcf hof hzmm l7 l14 k0 k7
  generalize hGb : f .GPR = Gb at *
  clear hgpr
  -- call xmalloc (parg)
  ihave ⟨%w9, HW⟩ : ∃ w : BitVec (8 * 8), ptsN (S - 8#64) (.own 1) rwPerm 8 w $$ [HW]
  · iexists _; iexact HW
  rw [ptsN_eq_bytes 8 (S - 8#64) w9]
  obtain ⟨ra2, hra⟩ : ∃ v : BitVec 64, v = 0x411759#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra2)
  xside (rw [show Gb[4]! - 8 = S - 8#64 by rw [m4]; rfl])
  xmsr
  have M := xjt_xm (E := E) (Φ := Φ) (S := S + 40#64) (ra := ra2) (os := os) (pm := pm)
    (n := 8 * max fi.fc.maxStack 1)
    hcfg (by rw [hrip]) (by xreg; rw [m4]; exact xcp_e3 S) (by xreg; exact m7) (by omega)
    (by rw [Nat.max_def]; split <;> omega)
  rw [xcp_e1, xcp_e2] at M
  iapply M $$ HC HΦ Hm Hos Hst Her HA HW
  iintro %g2 %⟨hc2, hr2, h42, hk2⟩ Hpa Hm Hos Hst Her HA HW
  have d4 : (g2 .GPR)[4]! = S := by rw [h42]; exact xcp_e4 S
  have d3 : (g2 .GPR)[3]! = 1#64 := (hk2 3 (by decide)).trans (by xk m3)
  have d5 : (g2 .GPR)[5]! = p := (hk2 5 (by decide)).trans (by xk m5)
  have d12 : (g2 .GPR)[12]! = S + 0x30#64 := (hk2 12 (by decide)).trans (by xk m12)
  have d13 : (g2 .GPR)[13]! = R13 := (hk2 13 (by decide)).trans (by xk m13)
  have d14 : (g2 .GPR)[14]! = 8#64 := (hk2 14 (by decide)).trans (by xk m14)
  subst hra
  clear hk2 h42 hcfg hrip hgpr M hzf hsf hpf hcf hof hzmm
  generalize hGc : g2 .GPR = Gc at *
  generalize hpa : Gc[0]! = pa at *
  -- mov 0x1b0(%rsp),%rdi; mov %rax,0x1b8(%rsp)
  xstep Hc with P384 (v := pk)
  xside (rw [show Gc[4]! + 432#64 = S + 0x30#64 + 384#64 by rw [d4, BitVec.add_assoc]; rfl]; pside)
  rw [ptsN_eq_bytes 8 (S + 0x30#64 + 392#64) 0]
  xstep Hc with P392 writes (bytesOf 8 pa)
  xside (rw [show Gc[4]! + 440#64 = S + 0x30#64 + 392#64 by rw [d4, BitVec.add_assoc]; rfl])
  xside (rw [hpa])
  xms
  have n7 : (f .GPR)[7]! = pk := by xreg <;> first | rfl | simp
  have n3 : (f .GPR)[3]! = 1#64 := by xk d3
  have n4 : (f .GPR)[4]! = S := by xk d4
  have n5 : (f .GPR)[5]! = p := by xk d5
  have n12 : (f .GPR)[12]! = S + 0x30#64 := by xk d12
  have n13 : (f .GPR)[13]! = R13 := by xk d13
  have n14 : (f .GPR)[14]! = 8#64 := by xk d14
  clear hzf hsf hpf hcf hof hzmm
  generalize hGd : f .GPR = Gd at *
  clear hgpr
  -- mov 0x18(%rbp),%eax; test %eax,%eax; cmove %ebx,%eax; xor %esi,%esi; movslq %eax,%rdx
  rw [ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  xstep Hc with Hms (v := BitVec.ofNat 32 fi.fc.maxStack)
  xside (rw [n5]; pside)
  rw [← ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  have o0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.maxStack := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp
  have o2 : gpr32 f 3 = 1#32 := by unfold gpr32; xreg; rw [n3]; rfl
  have o3 : (f .GPR)[3]! = 1#64 := by xk n3
  have o4 : (f .GPR)[4]! = S := by xk n4
  have o5 : (f .GPR)[5]! = p := by xk n5
  have o7 : (f .GPR)[7]! = pk := by xk n7
  have o12 : (f .GPR)[12]! = S + 0x30#64 := by xk n12
  have o13 : (f .GPR)[13]! = R13 := by xk n13
  have o14 : (f .GPR)[14]! = 8#64 := by xk n14
  clear hzf hsf hpf hcf hof hzmm
  generalize hGe : f .GPR = Ge at *
  clear hgpr
  xstep Hc
  have p0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.maxStack := by
    unfold gpr32 at o0 ⊢; rw [hGe] at o0; xk o0
  have p2 : gpr32 f 3 = 1#32 := by
    unfold gpr32 at o2 ⊢; rw [hGe] at o2; xk o2
  xstep Hc
  have r0 : (f .GPR)[0]! = BitVec.setWidth 64 (if BitVec.ofBool (BitVec.ofNat 32 fi.fc.maxStack == 0) = 1#1
      then 1#32 else BitVec.ofNat 32 fi.fc.maxStack) := by
    xreg; rw [o0, p0, p2]
  have r3 : (f .GPR)[3]! = 1#64 := by xk o3
  have r4 : (f .GPR)[4]! = S := by xk o4
  have r5 : (f .GPR)[5]! = p := by xk o5
  have r7 : (f .GPR)[7]! = pk := by xk o7
  have r12 : (f .GPR)[12]! = S + 0x30#64 := by xk o12
  have r13 : (f .GPR)[13]! = R13 := by xk o13
  have r14 : (f .GPR)[14]! = 8#64 := by xk o14
  clear hzf hsf hpf hcf hof hzmm p0 p2 o0 o2
  generalize hGf : f .GPR = Gf at *
  clear hgpr
  xstep Hc
  have r0' : (f .GPR)[0]! = BitVec.setWidth 64 (if BitVec.ofBool (BitVec.ofNat 32 fi.fc.maxStack == 0) = 1#1
      then 1#32 else BitVec.ofNat 32 fi.fc.maxStack) := by xk r0
  have s6 : (f .GPR)[6]! = 0#64 := by xreg <;> first | rfl | simp | bv_decide
  have r3' : (f .GPR)[3]! = 1#64 := by xk r3
  have r4' : (f .GPR)[4]! = S := by xk r4
  have r5' : (f .GPR)[5]! = p := by xk r5
  have r7' : (f .GPR)[7]! = pk := by xk r7
  have r12' : (f .GPR)[12]! = S + 0x30#64 := by xk r12
  have r13' : (f .GPR)[13]! = R13 := by xk r13
  have r14' : (f .GPR)[14]! = 8#64 := by xk r14
  clear hzf hsf hpf hcf hof hzmm r0 r3 r4 r5 r7 r12 r13 r14
  generalize hGf' : f .GPR = Gf' at *
  clear hgpr
  xstep Hc
  have s2 : (f .GPR)[2]! = BitVec.ofNat 64 (max fi.fc.maxStack 1) := by
    xreg; unfold gpr32; first | rw [r0'] | rw [hGf', r0'] | (simp only [hGf']; rw [r0'])
    exact xcp_cm _ (by omega)
  have s6' : (f .GPR)[6]! = 0#64 := by xk s6
  have s3 : (f .GPR)[3]! = 1#64 := by xk r3'
  have s4 : (f .GPR)[4]! = S := by xk r4'
  have s5 : (f .GPR)[5]! = p := by xk r5'
  have s7 : (f .GPR)[7]! = pk := by xk r7'
  have s12 : (f .GPR)[12]! = S + 0x30#64 := by xk r12'
  have s13 : (f .GPR)[13]! = R13 := by xk r13'
  have s14 : (f .GPR)[14]! = 8#64 := by xk r14'
  clear s6
  clear hzf hsf hpf hcf hof hzmm r0'
  generalize hGg : f .GPR = Gg at *
  clear hgpr
  -- call memset (pkind)
  ihave ⟨%w10, HW⟩ : ∃ w : BitVec (8 * 8), ptsN (S - 8#64) (.own 1) rwPerm 8 w $$ [HW]
  · iexists _; iexact HW
  rw [ptsN_eq_bytes 8 (S - 8#64) w10]
  obtain ⟨ra3, hra⟩ : ∃ v : BitVec 64, v = 0x41177b#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra3)
  xside (rw [show Gg[4]! - 8 = S - 8#64 by rw [s4]; rfl])
  xmsr
  have M := xcp_ms (E := E) (Φ := Φ) (T := S - 8#64) (ra := ra3) (q := pk) (n := max fi.fc.maxStack 1)
    (bs := List.replicate (max fi.fc.maxStack 1) 0)
    hcfg (by rw [hrip]) (by xreg; rw [s4]; rfl) (by xk s7) (by xk s2) (by rw [Nat.max_def]; split <;> omega)
  iapply M $$ Ht Hpk HW
  iintro %g3 %⟨hc3, hr3, q1, q2, q7, q8, hg3⟩ Hpk HW
  have f6 : (f .GPR)[6]! = 0#64 := by xk s6'
  rw [f6, show BitVec.extractLsb' 0 8 (0#64) = (0 : Byte) from rfl]
  have x3 : (g3 .GPR)[3]! = 1#64 := by rw [hg3]; xjns; xk s3
  have x4 : (g3 .GPR)[4]! = S := by rw [hg3]; xjns; try exact xcp_e5 S
  have x5 : (g3 .GPR)[5]! = p := by rw [hg3]; xjns; xk s5
  have x12 : (g3 .GPR)[12]! = S + 0x30#64 := by rw [hg3]; xjns; xk s12
  have x13 : (g3 .GPR)[13]! = R13 := by rw [hg3]; xjns; xk s13
  have x14 : (g3 .GPR)[14]! = 8#64 := by rw [hg3]; xjns; xk s14
  subst hra
  clear hcfg hrip hgpr M hzf hsf hpf hcf hof hzmm hg3 f6
  generalize hGh : g3 .GPR = Gh at *
  -- movslq 0x18(%rbp),%rdx; mov 0x1b8(%rsp),%rdi; mov %rdx,%rax; shl $3,%rdx
  rw [ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  xstep Hc with Hms (v := BitVec.ofNat 32 fi.fc.maxStack)
  xside (rw [x5]; pside)
  rw [← ptsN_eq_bytes 4 (p + 24#64) (BitVec.ofNat 32 fi.fc.maxStack)]
  xstep Hc with P392 (v := pa)
  xside (rw [show Gh[4]! + 440#64 = S + 0x30#64 + 392#64 by rw [x4, BitVec.add_assoc]; rfl]; pside)
  xstep Hc
  xstep Hc
  have z0 : gpr32 f 0 = BitVec.ofNat 32 fi.fc.maxStack := by unfold gpr32; xreg; exact xcp_lo _
  have z2 : (f .GPR)[2]! = BitVec.ofNat 64 (8 * fi.fc.maxStack) := by xreg; exact xcp_sh8 _ (by omega)
  have z7 : (f .GPR)[7]! = pa := by xreg <;> first | rfl | simp
  have z3 : (f .GPR)[3]! = 1#64 := by xk x3
  have z4 : (f .GPR)[4]! = S := by xk x4
  have z5 : (f .GPR)[5]! = p := by xk x5
  have z12 : (f .GPR)[12]! = S + 0x30#64 := by xk x12
  have z13 : (f .GPR)[13]! = R13 := by xk x13
  have z14 : (f .GPR)[14]! = 8#64 := by xk x14
  clear hzf hsf hpf hcf hof hzmm
  generalize hGi : f .GPR = Gi at *
  clear hgpr
  -- test %eax,%eax; cmove %r14,%rdx; xor %esi,%esi; xor %ebx,%ebx
  xstep Hc
  have l2 : (f .GPR)[2]! = BitVec.ofNat 64 (8 * fi.fc.maxStack) := by xk z2
  have l14 : (f .GPR)[14]! = 8#64 := by xk z14
  xstep Hc
  have m2 : (f .GPR)[2]! = BitVec.ofNat 64 (8 * max fi.fc.maxStack 1) := by
    xreg; rw [z0]; first | rw [l2, l14] | (rw [hGi] at l2 l14; rw [l2, l14]) | skip
    exact xcp_cm8 _ hms1 (by omega) _ _ z2
  have m4 : (f .GPR)[4]! = S := by xk z4
  have m5 : (f .GPR)[5]! = p := by xk z5
  have m7 : (f .GPR)[7]! = pa := by xk z7
  have m12 : (f .GPR)[12]! = S + 0x30#64 := by xk z12
  have m13 : (f .GPR)[13]! = R13 := by xk z13
  clear hzf hsf hpf hcf hof hzmm l2 l14 z0 z2
  generalize hGj : f .GPR = Gj at *
  clear hgpr
  xstep Hc
  xstep Hc
  have e2 : (f .GPR)[2]! = BitVec.ofNat 64 (8 * max fi.fc.maxStack 1) := by xk m2
  have e3 : (f .GPR)[3]! = 0#64 := by xreg <;> first | rfl | simp | bv_decide
  have e6 : (f .GPR)[6]! = 0#64 := by xreg <;> first | rfl | simp | bv_decide
  have e4 : (f .GPR)[4]! = S := by xk m4
  have e5 : (f .GPR)[5]! = p := by xk m5
  have e7 : (f .GPR)[7]! = pa := by xk m7
  have e12 : (f .GPR)[12]! = S + 0x30#64 := by xk m12
  have e13 : (f .GPR)[13]! = R13 := by xk m13
  clear hzf hsf hpf hcf hof hzmm
  generalize hGk : f .GPR = Gk at *
  clear hgpr
  -- call memset (parg)
  ihave ⟨%w11, HW⟩ : ∃ w : BitVec (8 * 8), ptsN (S - 8#64) (.own 1) rwPerm 8 w $$ [HW]
  · iexists _; iexact HW
  rw [ptsN_eq_bytes 8 (S - 8#64) w11]
  obtain ⟨ra4, hra⟩ : ∃ v : BitVec 64, v = 0x41179d#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra4)
  xside (rw [show Gk[4]! - 8 = S - 8#64 by rw [e4]; rfl])
  xmsr
  have M := xcp_ms (E := E) (Φ := Φ) (T := S - 8#64) (ra := ra4) (q := pa) (n := 8 * max fi.fc.maxStack 1)
    (bs := List.replicate (8 * max fi.fc.maxStack 1) 0)
    hcfg (by rw [hrip]) (by xreg; rw [e4]; rfl) (by xk e7) (by xk e2) (by rw [Nat.max_def]; split <;> omega)
  iapply M $$ Ht Hpa HW
  iintro %g4 %⟨hc4, hr4, q1, q2, q7, q8, hg4⟩ Hpa HW
  have f6 : (f .GPR)[6]! = 0#64 := by xk e6
  rw [f6, show BitVec.extractLsb' 0 8 (0#64) = (0 : Byte) from rfl]
  have a3 : (g4 .GPR)[3]! = 0#64 := by rw [hg4]; xjns; xk e3
  have a4 : (g4 .GPR)[4]! = S := by rw [hg4]; xjns; try exact xcp_e5 S
  have a5 : (g4 .GPR)[5]! = p := by rw [hg4]; xjns; xk e5
  have a12 : (g4 .GPR)[12]! = S + 0x30#64 := by rw [hg4]; xjns; xk e12
  have a13 : (g4 .GPR)[13]! = R13 := by rw [hg4]; xjns; xk e13
  subst hra
  clear hcfg hrip hgpr M hzf hsf hpf hcf hof hzmm hg4 f6
  generalize hGl : g4 .GPR = Gl at *
  -- mov %r12,%rdi
  xstep Hc
  ihave Hr := slots_of_ptsN $$ HW
  ihave P384 : ptsN (S + 0x30#64 + 384#64) (.own 1) rwPerm 8 pk $$ [P384]
  · rw [ptsN_eq_bytes 8 (S + 0x30#64 + 384#64) pk]; iexact P384
  ihave P392 : ptsN (S + 0x30#64 + 392#64) (.own 1) rwPerm 8 pa $$ [P392]
  · rw [ptsN_eq_bytes 8 (S + 0x30#64 + 392#64) pa]; iexact P392
  iapply K $$ %f %pk %pa %⟨hcfg, hrip, by xk a4, by xk a5, by xk a12, by xreg; exact a12, by xk a3,
      by xk a13⟩ Hm Hr Hos Hst Her HA P384 Hpk P392 Hpa

end

end SafeJIT.X86.Sep.XCp
