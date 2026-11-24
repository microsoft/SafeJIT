import SafeJIT.X86.Jit.XG.IcCheckD

/-! `gen_ic_check` (`src/x86_64/jit.c`), part E: from the second `branch_fwd` to the third. -/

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

set_option maxHeartbeats 16000000 in
/-- `0x40e229`–`0x40e255`: `branch_fwd` (stored to `miss[1]`) and the `emit` of `LOAD T1 T0 8`. -/
theorem xicc_c5 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c miss : Addr} {wm : BitVec 32} {G0 : Vector (BitVec 64) 16} (hm : 31 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e229#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j) (h5 : G0[5]! = miss)
    (hR : xiccR3 e.j f) (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ gP e Φ -∗ xgW e m c s -∗ ptsN (miss + 4#64) (.own 1) rwPerm 4 wm -∗
      (∀ f', ⌜xiccP G0 (c - 16) 0x40e255#64 f'⌝ -∗
        ptsN (miss + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (Jit.jexec (Jit.branchFwd (some 5)) e.i s).1) -∗
        xgW e m c (Jit.jexec (Jit.emit 0 1 0x8b 10 true 11 8) e.i (Jit.jexec (Jit.branchFwd (some 5)) e.i s).2).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hm K
  obtain ⟨r7, r6⟩ := hR
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  -- call branch_fwd
  rw [show m = m - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e22e#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 8 := by xreg; rw [h4]
  have hce : XGC e f &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact r7⟩
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := m - 1) (f := f) (s := s) (cc := some 5)
    hce (by omega) (by xreg; exact r6) (by intro c hc; cases hc; decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, hr4⟩ HW
  clear hk
  have hk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4 i hi).trans (hkc i hi)
  clear hgpr hcfg hrip hce hkc hk4 h4d
  subst hra1
  have hlb := Jit.xgrow_branchFwd (some 5) e.i s
  obtain ⟨r1, hr1⟩ : ∃ r, (Jit.jexec (Jit.branchFwd (some 5)) e.i s).1 = r := ⟨_, rfl⟩
  generalize hs1 : (Jit.jexec (Jit.branchFwd (some 5)) e.i s).2 = s1 at *
  rw [hr1] at hr4 ⊢
  replace h44 : (f4 .GPR)[4]! = c := by rw [h44]; bv_omega
  rw [show m - 1 + 1 = m by omega]
  have g3 : (f4 .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  have g5 : (f4 .GPR)[5]! = miss := by rw [hk 5 (by decide), h5]
  have g0 : (f4 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 r1 := hr4
  generalize hG4 : f4 .GPR = G4 at *
  -- mov %rbx,%rdi; mov $1,%r9d; xor %esi,%esi
  xstep Hc
  xstep Hc
  xstep Hc
  have g0' : gpr32 f 0 = BitVec.ofNat 32 r1 := by unfold gpr32; xreg; exact g0
  -- mov %eax,0x4(%rbp)
  rw [ptsN_eq_bytes 4 (miss + 4#64) wm]
  xstep Hc with Hm writes (bytesOf 4 (BitVec.ofNat 32 r1))
  all_goals try (first | rw [g5] | (xreg; rw [g5]))
  all_goals try (rw [g0'])
  all_goals try pside
  -- mov $0xa,%r8d; mov $0x8b,%ecx; mov $1,%edx
  xstep Hc
  xstep Hc
  xstep Hc
  -- push $8; push $0xb; call emit
  ihave ⟨%hn8', HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 from rfl, show c - 16 + 8 = c - 8 by bv_omega,
    show m - 2 = m - 3 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) q2]
  xstep Hc with Q2 writes (bytesOf 8 (8 : BitVec 64))
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 16) q1, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0xb : BitVec 64))
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e255#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 16 - 8 := by xreg; rw [h44]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (s := s1) (va := 0xb) (vd := 8)
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := 10) (rm := 11) (mem := true)
    (disp := 8) hce (by omega)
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
  subst hra1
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
  ihave Hm := ptsN_of_bytes $$ Hm
  iapply K $$ %f5 %⟨hcfg5, hrip5, by rw [h45]; bv_omega, fun i hi => (hk5 i hi).trans (hkc i hi)⟩ Hm HW

set_option maxHeartbeats 16000000 in
/-- `0x40e255`–`0x40e280`: the `emit` of `LOAD RCX ic IC_SHAPE` (`ic` read back from the frame). -/
theorem xicc_c6 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {ic : Nat} {G0 : Vector (BitVec 64) 16} (hm : 33 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e255#64) (h4 : (f .GPR)[4]! = c - 16) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j) (hic : ic < 16)
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ gP e Φ -∗ xgW e m c s -∗
      ptsN (c + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ic) -∗
      (∀ f', ⌜xiccP G0 c 0x40e280#64 f'⌝ -∗ ptsN (c + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ic) -∗
        xgW e m c (Jit.jexec (Jit.emit 0 1 0x8b 1 true ic 0) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hic K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 4 (by omega) $$ HW
  ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q2, Q2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q3, Q3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q4, Q4⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 4) = c - 32 from rfl, show c - 32 + 8 = c - 24 by bv_omega,
    show c - 24 + 8 = c - 16 by bv_omega, show c - 16 + 8 = c - 8 by bv_omega,
    show m - 4 = m - 5 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  -- push $0
  rw [ptsN_eq_bytes 8 (c - 24) q2, show c - 24 = c - 16 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  -- mov 0x24(%rsp),%eax
  rw [ptsN_eq_bytes 4 (c + 12#64) _]
  xstep Hc with Hic (v := BitVec.ofNat 32 ic)
  all_goals try (first | (rw [h4]) | (xreg; rw [h4]))
  all_goals try (rw [show c - 16 - 8 + 36#64 = c + 12#64 by bv_omega])
  all_goals try pside
  -- mov %rbx,%rdi; mov $1,%r9d; mov $1,%r8d; mov $0x8b,%ecx; xor %esi,%esi
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  -- push %rax
  rw [ptsN_eq_bytes 8 (c - 32) q1, show c - 32 = c - 16 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 ((BitVec.ofNat 32 ic).setWidth 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (xreg; done)
  all_goals try mside
  -- mov $1,%edx; call emit
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 16 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e27c#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 32 - 8 := by xreg; rw [h4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 5) (s := s) (va := (BitVec.ofNat 32 ic).setWidth 64)
    (vd := 0) (pfx := 0) (w := 1) (opc := 0x8b) (reg := 1) (rm := ic) (mem := true)
    (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by generalize BitVec.ofNat 32 ic = x; bv_omega) (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by decide) (by decide)
    (by omega))
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HM := M
  rw [show c - 16 - 8 - 8 - 8 = c - 32 - 8 by bv_omega, show c - 16 - 8 - 8 = c - 32 by bv_omega,
    show c - 16 - 8 = c - 24 by bv_omega]
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] P0
  · unfold emitArgs
    rw [h4d, show c - 32 - 8 + 8#64 = c - 32 by bv_omega, show c - 32 - 8 + 16#64 = c - 24 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show c - 32 - 8 + 8#64 = c - 32 by bv_omega, show c - 32 - 8 + 16#64 = c - 24 by bv_omega]
  clear hk
  have hk : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := fun i hi => (hk5 i hi).trans (hkc i hi)
  clear hgpr hcfg hrip hce hkc hk5 h4d M
  subst hra1
  replace h45 : (f5 .GPR)[4]! = c - 32 := by rw [h45]; bv_omega
  generalize hG5 : f5 .GPR = G5 at *
  -- add $0x20,%rsp
  xstep Hc
  rw [show m - 5 + 1 = m - 4 by omega]
  ihave HW := xgW_pop (e := e) (sp := c) (n := m) 4 (by omega) (by omega) $$ [HW Q1 Q2 Q3 Q4]
  · rw [show c - BitVec.ofNat 64 (8 * 4) = c - 32 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show c - 32 + 8 = c - 24 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    rw [show c - 24 + 8 = c - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [Q3]
    · iexists _; iexact Q3
    rw [show c - 16 + 8 = c - 8 by bv_omega]
    iapply slots_succ.2
    isplitl [Q4]
    · iexists _; iexact Q4
    iapply slots_zero
  have hP : xiccP G0 c 0x40e280#64 f := ⟨hcfg, hrip, by xreg; rw [h45]; bv_omega, by xq6_ck⟩
  iapply K $$ %f %hP Hic HW

set_option maxHeartbeats 16000000 in
/-- `0x40e280`–`0x40e2ae`: the `emit` of `ALU CMP` and the third `branch_fwd`. -/
theorem xicc_c7 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 31 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40e280#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40e0a0#64 xiccCode -∗ gP e Φ -∗ xgW e m c s -∗
      (∀ f', ⌜xiccP G0 (c - 16) 0x40e2ae#64 f' ∧
          eaxRes (Jit.jexec (Jit.branchFwd (some 5)) e.i (Jit.jexec (Jit.emit 0 1 0x39 1 false 10 0) e.i s).2).1 f'⌝ -∗
        xgW e m c (Jit.jexec (Jit.branchFwd (some 5)) e.i (Jit.jexec (Jit.emit 0 1 0x39 1 false 10 0) e.i s).2).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 from rfl, show c - 16 + 8 = c - 8 by bv_omega,
    show m - 2 = m - 3 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  -- mov %rbx,%rdi; xor %r9d,%r9d; push $0
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 8) q2]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  -- mov $1,%r8d; mov $0x39,%ecx; xor %esi,%esi; push $0xa
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 16) q1, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0xa : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  -- mov $1,%edx; call emit
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e2a1#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 16 - 8 := by xreg; rw [h4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (s := s) (va := 0xa) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x39) (reg := 1) (rm := 10) (mem := false)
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
  have hle := Sep.xg_emit_len 0 1 0x39 1 false 10 0 e.i s
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x39 1 false 10 0) e.i s).2 = s1 at *
  replace h45 : (f5 .GPR)[4]! = c - 16 := by rw [h45]; bv_omega
  have g3 : (f5 .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG5 : f5 .GPR = G5 at *
  -- mov %rbx,%rdi; mov $5,%esi; call branch_fwd
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 16 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e2ae#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 16 - 8 := by xreg; rw [h45]
  have hce : XGC e f &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (f := f) (s := s1) (cc := some 5)
    hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f6 %⟨⟨hcfg6, hrip6, h46, hk6⟩, hr6⟩ HW
  subst hra1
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
  iapply K $$ %f6 %⟨⟨hcfg6, hrip6, by rw [h46]; bv_omega, fun i hi => (hk6 i hi).trans (hkc i hi)⟩, hr6⟩ HW

end SafeJIT.X86.Sep
