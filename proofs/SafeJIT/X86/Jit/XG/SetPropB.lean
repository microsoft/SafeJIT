import SafeJIT.X86.Jit.XG.SetPropA

/-! `gen_set_prop` (`src/x86_64/jit.c`), part B: the `emit`s after `gen_ic_check`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x40fc81`–`0x40fccd`: `r14 = 3` (the miss count), the `emit`s of `LOAD32 RCX RSI 0x14` and
`LOAD T1 T0 0x10`, then `add $0x20,%rsp`. -/
theorem xsp_e1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 33 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fc81#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, i ≠ 14 → (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h14 : G0[14]! = 3#64) (h0 : (f .GPR)[0]!.setWidth 32 = 3#32)
    (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40fc00#64 vsobj_xspCode -∗ gP e Φ -∗ xgW e m c s -∗
      xiccKP e Φ E m c G0 c 0x40fccd#64 (Jit.jexec (Jit.emit 0 1 0x8b 10 true 11 0x10) e.i
        (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) e.i s).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide) (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 from rfl, show c - 16 + 8 = c - 8 by bv_omega,
    show m - 2 = m - 3 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  -- push $0x14; mov $1,%r9d; xor %edx,%edx; push $0x6
  rw [ptsN_eq_bytes 8 (c - 8) q2]
  xstep Hc with Q2 writes (bytesOf 8 (0x14 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 16) q1, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (6 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  -- mov $1,%r8d; mov $0x8b,%ecx; xor %esi,%esi; mov %rbx,%rdi; movslq %eax,%r14
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e0 : gpr32 f 0 = 3#32 := by unfold gpr32; xreg; exact h0
  xstep Hc
  rw [e0] at hgpr
  rw [ptsN_eq_bytes 8 (c - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fca5#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 16 - 8 := by xreg; rw [h4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (s := s) (va := 6) (vd := 0x14)
    (pfx := 0) (w := 0) (opc := 0x8b) (reg := 1) (rm := 6) (mem := true)
    (disp := 0x14) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by rfl) (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · exact hk 3 (by decide) (by decide)
    · exact hk 5 (by decide) (by decide)
    · exact hk 12 (by decide) (by decide)
    · exact hk 13 (by decide) (by decide)
    · rw [h14]
    · exact hk 15 (by decide) (by decide)
  ihave HM := M
  rw [show c - 8 - 8 - 8 = c - 16 - 8 by bv_omega, show c - 8 - 8 = c - 16 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] P0
  · unfold emitArgs
    rw [h4d, show c - 16 - 8 + 8#64 = c - 16 by bv_omega, show c - 16 - 8 + 16#64 = c - 8 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show c - 16 - 8 + 8#64 = c - 16 by bv_omega, show c - 16 - 8 + 16#64 = c - 8 by bv_omega]
  clear hk
  have hk : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := fun i hi => (hk5 i hi).trans (hkc i hi)
  clear hgpr hcfg hrip hce hkc hk5 h4d M
  subst hra1
  have hle := Sep.xg_emit_len 0 0 0x8b 1 true 6 0x14 e.i s
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) e.i s).2 = s2 at *
  replace h45 : (f5 .GPR)[4]! = c - 16 := by rw [h45]; bv_omega
  have g3 : (f5 .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG5 : f5 .GPR = G5 at *
  -- push $0x10; mov $1,%r9d; xor %esi,%esi; push $0xb; mov $0xa,%r8d; mov $0x8b,%ecx;
  -- mov %rbx,%rdi; mov $1,%edx; call emit
  ihave ⟨%hn8'', HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%q3, Q3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q4, Q4⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - 16 - BitVec.ofNat 64 (8 * 2) = c - 32 by bv_omega, show c - 32 + 8 = c - 24 by bv_omega,
    show m - 3 + 1 - 2 = m - 5 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 24) q4, show c - 24 = c - 16 - 8 by bv_omega]
  xstep Hc with Q4 writes (bytesOf 8 (0x10 : BitVec 64))
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 32) q3, show c - 32 = c - 16 - 8 - 8 by bv_omega]
  xstep Hc with Q3 writes (bytesOf 8 (0xb : BitVec 64))
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 16 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fcc9#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f5 .GPR)[4]! = c - 32 - 8 := by xreg; rw [h45]; bv_omega
  have hce : XGC e f5 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 5) (s := s2) (va := 0xb) (vd := 0x10)
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := 10) (rm := 11) (mem := true)
    (disp := 0x10) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by rfl) (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  have hkc : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HM := M
  rw [show c - 16 - 8 - 8 - 8 = c - 32 - 8 by bv_omega, show c - 16 - 8 - 8 = c - 32 by bv_omega,
    show c - 16 - 8 = c - 24 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [Q3 Q4] P0
  · unfold emitArgs
    rw [h4d, show c - 32 - 8 + 8#64 = c - 32 by bv_omega, show c - 32 - 8 + 16#64 = c - 24 by bv_omega]
    ihave Q3 := ptsN_of_bytes $$ Q3
    ihave Q4 := ptsN_of_bytes $$ Q4
    iframe Q3 Q4
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ ⟨Q3, Q4⟩ HW
  rw [h4d, show c - 32 - 8 + 8#64 = c - 32 by bv_omega, show c - 32 - 8 + 16#64 = c - 24 by bv_omega]
  subst hra1
  rw [show m - 5 + 1 = m - 4 by omega]
  ihave HW := xgW_pop (e := e) (sp := c) (n := m) 4 (by omega) (by omega) $$ [HW Q1 Q2 Q3 Q4]
  · rw [show c - BitVec.ofNat 64 (8 * 4) = c - 32 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [Q3]
    · iexists _; iexact Q3
    rw [show c - 32 + 8 = c - 24 by bv_omega]
    iapply slots_succ.2
    isplitl [Q4]
    · iexists _; iexact Q4
    rw [show c - 24 + 8 = c - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show c - 16 + 8 = c - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  have hkc6 : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = G0[i]! := fun i hi => (hk6 i hi).trans (hkc i hi)
  clear hk6 hkc hgpr hcfg hrip hce M h4d hk
  have hk := hkc6
  clear hkc6
  generalize hG6 : f6 .GPR = G6 at *
  -- add $0x20,%rsp
  xstep Hc
  iapply K $$ %f6 %⟨hcfg, hrip, by xreg; rw [h46]; bv_omega, by xq6_ck⟩ HW

set_option maxHeartbeats 32000000 in
/-- `0x40fccd`–`0x40fcef`: the `emit` of `SHIFTI SHL 1 RCX 3`, then `pop %rdi`. -/
theorem xsp_e2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 31 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fccd#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40fc00#64 vsobj_xspCode -∗ gP e Φ -∗ xgW e m c s -∗
      xiccKP e Φ E m c G0 (c - 8) 0x40fcef#64 (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  -- mov $1,%edx; xor %esi,%esi
  xstep Hc
  xstep Hc
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 from rfl, show c - 16 + 8 = c - 8 by bv_omega,
    show m - 2 = m - 3 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  -- push $0; mov $4,%r8d; mov %rbx,%rdi; xor %r9d,%r9d; push $1; mov $0xc1,%ecx; call emit
  rw [ptsN_eq_bytes 8 (c - 8) q2]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 16) q1, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fcee#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 16 - 8 := by xreg; rw [h4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (s := s) (va := 1) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0xc1) (reg := 4) (rm := 1) (mem := false)
    (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by rfl) (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HM := M
  rw [show c - 8 - 8 - 8 = c - 16 - 8 by bv_omega, show c - 8 - 8 = c - 16 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] P0
  · unfold emitArgs
    rw [h4d, show c - 16 - 8 + 8#64 = c - 16 by bv_omega, show c - 16 - 8 + 16#64 = c - 8 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show c - 16 - 8 + 8#64 = c - 16 by bv_omega, show c - 16 - 8 + 16#64 = c - 8 by bv_omega]
  clear hk
  have hk : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := fun i hi => (hk5 i hi).trans (hkc i hi)
  clear hgpr hcfg hrip hce hkc hk5 h4d M
  subst hra1
  replace h45 : (f5 .GPR)[4]! = c - 16 := by rw [h45]; bv_omega
  generalize hG5 : f5 .GPR = G5 at *
  -- pop %rdi
  rw [ptsN_eq_bytes 8 (c - 16) (1 : BitVec 64)]
  xstep Hc with Q1 (v := (1 : BitVec 64))
  all_goals try (rw [h45])
  all_goals try mside
  ihave Q1 := ptsN_of_bytes $$ Q1
  rw [show m - 3 + 1 = m - 2 by omega]
  ihave HW := xgW_pop (e := e) (sp := c) (n := m) 2 (by omega) (by omega) $$ [HW Q1 Q2]
  · rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show c - 16 + 8 = c - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  have hP : xiccP G0 (c - 8) 0x40fcef#64 f5 := ⟨hcfg, hrip, by xreg; rw [h45]; bv_omega, by xq6_ck⟩
  iapply K $$ %f5 %hP HW

set_option maxHeartbeats 32000000 in
/-- `0x40fd24`–`0x40fd55`: the `emit`s of `ALU ADD 1 T1 RCX` and `STORE T1 0 RDX`, then
`add $0x20,%rsp`. -/
theorem xsp_e4 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 33 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fd24#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j) (hR : xgpR e.j f)
    (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40fc00#64 vsobj_xspCode -∗ gP e Φ -∗ xgW e m c s -∗
      xiccKP e Φ E m c G0 c 0x40fd55#64 (Jit.jexec (Jit.emit 0 1 0x89 2 true 10 0) e.i
        (Jit.jexec (Jit.emit 0 1 1 1 false 10 0) e.i s).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  obtain ⟨r7, r6, r2, r1, r8, r9⟩ := hR
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 from rfl, show c - 16 + 8 = c - 8 by bv_omega,
    show m - 2 = m - 3 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  -- push $0; push $0xa; call emit
  rw [ptsN_eq_bytes 8 (c - 8) q2]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 16) q1, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0xa : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fd2d#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 16 - 8 := by xreg; rw [h4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact r7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (s := s) (va := 0xa) (vd := 0)
    (pfx := 0) (w := 1) (opc := 1) (reg := 1) (rm := 10) (mem := false)
    (disp := 0) hce (by omega)
    (by xreg; exact r6) (by xreg; exact r2) (by xreg; exact r1) (by xreg; exact r8) (by xreg; exact r9) (by rfl) (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HM := M
  rw [show c - 8 - 8 - 8 = c - 16 - 8 by bv_omega, show c - 8 - 8 = c - 16 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] P0
  · unfold emitArgs
    rw [h4d, show c - 16 - 8 + 8#64 = c - 16 by bv_omega, show c - 16 - 8 + 16#64 = c - 8 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show c - 16 - 8 + 8#64 = c - 16 by bv_omega, show c - 16 - 8 + 16#64 = c - 8 by bv_omega]
  clear hk
  have hk : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := fun i hi => (hk5 i hi).trans (hkc i hi)
  clear hgpr hcfg hrip hce hkc hk5 h4d M
  subst hra1
  have hle := Sep.xg_emit_len 0 1 1 1 false 10 0 e.i s
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 1 1 false 10 0) e.i s).2 = s2 at *
  replace h45 : (f5 .GPR)[4]! = c - 16 := by rw [h45]; bv_omega
  have g3 : (f5 .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG5 : f5 .GPR = G5 at *
  -- push $0; mov $1,%r9d; xor %esi,%esi; push $0xa; mov $2,%r8d; mov $0x89,%ecx; mov %rbx,%rdi;
  -- mov $1,%edx; call emit
  ihave ⟨%hn8'', HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%q3, Q3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q4, Q4⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - 16 - BitVec.ofNat 64 (8 * 2) = c - 32 by bv_omega, show c - 32 + 8 = c - 24 by bv_omega,
    show m - 3 + 1 - 2 = m - 5 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 24) q4, show c - 24 = c - 16 - 8 by bv_omega]
  xstep Hc with Q4 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 32) q3, show c - 32 = c - 16 - 8 - 8 by bv_omega]
  xstep Hc with Q3 writes (bytesOf 8 (0xa : BitVec 64))
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 16 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fd51#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f5 .GPR)[4]! = c - 32 - 8 := by xreg; rw [h45]; bv_omega
  have hce : XGC e f5 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 5) (s := s2) (va := 0xa) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := 2) (rm := 10) (mem := true)
    (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by rfl) (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  have hkc : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HM := M
  rw [show c - 16 - 8 - 8 - 8 = c - 32 - 8 by bv_omega, show c - 16 - 8 - 8 = c - 32 by bv_omega,
    show c - 16 - 8 = c - 24 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [Q3 Q4] P0
  · unfold emitArgs
    rw [h4d, show c - 32 - 8 + 8#64 = c - 32 by bv_omega, show c - 32 - 8 + 16#64 = c - 24 by bv_omega]
    ihave Q3 := ptsN_of_bytes $$ Q3
    ihave Q4 := ptsN_of_bytes $$ Q4
    iframe Q3 Q4
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ ⟨Q3, Q4⟩ HW
  rw [h4d, show c - 32 - 8 + 8#64 = c - 32 by bv_omega, show c - 32 - 8 + 16#64 = c - 24 by bv_omega]
  subst hra1
  rw [show m - 5 + 1 = m - 4 by omega]
  ihave HW := xgW_pop (e := e) (sp := c) (n := m) 4 (by omega) (by omega) $$ [HW Q1 Q2 Q3 Q4]
  · rw [show c - BitVec.ofNat 64 (8 * 4) = c - 32 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [Q3]
    · iexists _; iexact Q3
    rw [show c - 32 + 8 = c - 24 by bv_omega]
    iapply slots_succ.2
    isplitl [Q4]
    · iexists _; iexact Q4
    rw [show c - 24 + 8 = c - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show c - 16 + 8 = c - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  have hkc6 : ∀ i ∈ calleeSaved, (f6 .GPR)[i]! = G0[i]! := fun i hi => (hk6 i hi).trans (hkc i hi)
  clear hk6 hkc hgpr hcfg hrip hce M h4d hk
  have hk := hkc6
  clear hkc6
  generalize hG6 : f6 .GPR = G6 at *
  -- add $0x20,%rsp
  xstep Hc
  iapply K $$ %f6 %⟨hcfg, hrip, by xreg; rw [h46]; bv_omega, by xq6_ck⟩ HW

end SafeJIT.X86.Sep
