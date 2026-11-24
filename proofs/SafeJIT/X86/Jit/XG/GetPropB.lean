import SafeJIT.X86.Jit.XG.IcCheckD
import SafeJIT.X86.Jit.XG.PropCode

/-! `gen_get_prop` (`src/x86_64/jit.c`), part B: the `emit`s after `gen_ic_check`. -/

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
/-- `0x40f9fc`–`0x40fa4b`: `r13 = r14 = 3` (the miss count), the `emit`s of `LOAD RCX RSI 8` and
`TEST 1 RCX RCX`, then `add $0x20,%rsp`. -/
theorem xgp_e1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 33 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f9fc#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, i ≠ 13 → i ≠ 14 → (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (h13 : G0[13]! = 3#64) (h14 : G0[14]! = 3#64) (h0 : (f .GPR)[0]!.setWidth 32 = 3#32)
    (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40f9a0#64 xgpCode -∗ gP e Φ -∗ xgW e m c s -∗
      xiccKP e Φ E m c G0 c 0x40fa4b#64 (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) e.i
        (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) e.i s).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide) (by decide) (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 from rfl, show c - 16 + 8 = c - 8 by bv_omega,
    show m - 2 = m - 3 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  -- push $0x8; mov $1,%r9d; xor %esi,%esi; push $0x6
  rw [ptsN_eq_bytes 8 (c - 8) q2]
  xstep Hc with Q2 writes (bytesOf 8 (8 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 16) q1, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (6 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  -- mov $1,%r8d; mov $0x8b,%ecx; mov %rbx,%rdi; mov $1,%edx; movslq %eax,%r13; mov %r13,%r14
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e0 : gpr32 f 0 = 3#32 := by unfold gpr32; xreg; exact h0
  xstep Hc
  rw [e0] at hgpr
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fa26#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 16 - 8 := by xreg; rw [h4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (s := s) (va := 6) (vd := 8)
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := 1) (rm := 6) (mem := true)
    (disp := 8) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by rfl) (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · exact hk 3 (by decide) (by decide) (by decide)
    · exact hk 5 (by decide) (by decide) (by decide)
    · exact hk 12 (by decide) (by decide) (by decide)
    · rw [h13]
    · rw [h14]
    · exact hk 15 (by decide) (by decide) (by decide)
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
  have hle := Sep.xg_emit_len 0 1 0x8b 1 true 6 8 e.i s
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) e.i s).2 = s2 at *
  replace h45 : (f5 .GPR)[4]! = c - 16 := by rw [h45]; bv_omega
  have g3 : (f5 .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG5 : f5 .GPR = G5 at *
  -- push $0; xor %r9d,%r9d; mov $1,%r8d; push $1; mov $0x85,%ecx; mov $1,%edx; xor %esi,%esi;
  -- mov %rbx,%rdi; call emit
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
  xstep Hc with Q3 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 16 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fa47#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f5 .GPR)[4]! = c - 32 - 8 := by xreg; rw [h45]; bv_omega
  have hce : XGC e f5 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 5) (s := s2) (va := 1) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x85) (reg := 1) (rm := 1) (mem := false)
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

set_option maxHeartbeats 32000000 in
/-- `0x40fa4b`–`0x40faa5`: `m4 = branch_fwd(CC_NE)` (stored to `c + 12`), the `emit`s of
`LOAD32 RCX RSI 0x14` and `LOAD T0 T0 0x10`, then `add $0x20,%rsp`. -/
theorem xgp_e2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {wm : BitVec 32} {G0 : Vector (BitVec 64) 16} (hm : 33 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fa4b#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j) (h13 : G0[13]! = 3#64)
    (hl : s.buf.length + 48 < 2 ^ 29) :
    ⊢ codeAt 0x40f9a0#64 xgpCode -∗ gP e Φ -∗ xgW e m c s -∗ ptsN (c + 12#64) (.own 1) rwPerm 4 wm -∗
      (∀ f', ⌜xiccP G0 c 0x40faa5#64 f'⌝ -∗
        ptsN (c + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (Jit.jexec (Jit.branchFwd (some 5)) e.i s).1) -∗
        xgW e m c (Jit.jexec (Jit.emit 0 1 0x8b 11 true 11 0x10) e.i
          (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) e.i (Jit.jexec (Jit.branchFwd (some 5)) e.i s).2).2).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hm K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  -- mov $5,%esi; mov %rbx,%rdi; call branch_fwd
  xstep Hc
  xstep Hc
  rw [show m = m - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fa58#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 8 := by xreg; rw [h4]
  have hce : XGC e f &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := m - 1) (f := f) (s := s) (cc := some 5)
    hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; decide) (by omega)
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
  have g13 : (f4 .GPR)[13]! = 3#64 := by rw [hk 13 (by decide), h13]
  have g0 : (f4 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 r1 := hr4
  generalize hG4 : f4 .GPR = G4 at *
  -- mov $1,%r9d; xor %edx,%edx; xor %esi,%esi
  xstep Hc
  xstep Hc
  xstep Hc
  have g0' : gpr32 f 0 = BitVec.ofNat 32 r1 := by unfold gpr32; xreg; exact g0
  -- mov %eax,(%rsp,%r13,4)
  rw [ptsN_eq_bytes 4 (c + 12#64) wm]
  xstep Hc with Hm writes (bytesOf 4 (BitVec.ofNat 32 r1))
  all_goals try (first | (rw [h44, g13]; rfl) | (xreg; rw [h44, g13]; rfl) | (rw [h44, g13]) | (xreg; rw [h44, g13]))
  all_goals try (rw [g0'])
  all_goals try pside
  -- mov $1,%r8d; mov $0x8b,%ecx; mov %rbx,%rdi
  xstep Hc
  xstep Hc
  xstep Hc
  -- push $0x14; push $0x6; call emit
  ihave ⟨%hn8', HW⟩ := xgW_sp $$ HW
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 from rfl, show c - 16 + 8 = c - 8 by bv_omega,
    show m - 2 = m - 3 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) q2]
  xstep Hc with Q2 writes (bytesOf 8 (0x14 : BitVec 64))
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 16) q1, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (6 : BitVec 64))
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fa7d#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 16 - 8 := by xreg; rw [h44]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (s := s1) (va := 6) (vd := 0x14)
    (pfx := 0) (w := 0) (opc := 0x8b) (reg := 1) (rm := 6) (mem := true)
    (disp := 0x14) hce (by omega)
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
  have hle := Sep.xg_emit_len 0 0 0x8b 1 true 6 0x14 e.i s1
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 0x14) e.i s1).2 = s2 at *
  replace h45 : (f5 .GPR)[4]! = c - 16 := by rw [h45]; bv_omega
  have g3 : (f5 .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG5 : f5 .GPR = G5 at *
  -- push $0x10; mov $1,%r9d; xor %esi,%esi; push $0xb; mov $0xb,%r8d; mov $0x8b,%ecx;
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40faa1#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 32 - 8 := by xreg; rw [h45]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 5) (s := s2) (va := 0xb) (vd := 0x10)
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := 11) (rm := 11) (mem := true)
    (disp := 0x10) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by rfl) (by rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  have hkc : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by xq6_ck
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
  ihave Hm := ptsN_of_bytes $$ Hm
  iapply K $$ %f %⟨hcfg, hrip, by xreg; rw [h46]; bv_omega, by xq6_ck⟩ Hm HW

set_option maxHeartbeats 32000000 in
/-- `0x40faa5`–`0x40fac7`: the `emit` of `SHIFTI SHL 1 RCX 3`, then `pop %rax`. -/
theorem xgp_e3 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 31 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40faa5#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j)
    (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x40f9a0#64 xgpCode -∗ gP e Φ -∗ xgW e m c s -∗
      xiccKP e Φ E m c G0 (c - 8) 0x40fac7#64 (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  -- mov $0xc1,%ecx; xor %esi,%esi
  xstep Hc
  xstep Hc
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%q1, Q1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%q2, Q2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show c - BitVec.ofNat 64 (8 * 2) = c - 16 from rfl, show c - 16 + 8 = c - 8 by bv_omega,
    show m - 2 = m - 3 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  -- push $0; mov $1,%edx; xor %r9d,%r9d; mov $4,%r8d; push $1; mov %rbx,%rdi; call emit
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
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fac6#64 := ⟨_, rfl⟩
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
  -- pop %rax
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
  have hP : xiccP G0 (c - 8) 0x40fac7#64 f5 := ⟨hcfg, hrip, by xreg; rw [h45]; bv_omega, by xq6_ck⟩
  iapply K $$ %f5 %hP HW

/-- The `emit` arguments set by the inlined `put8` of `gen_get_prop` (at `0x40fafb`). -/
def xgpR (j : Addr) (f : Regs) : Prop :=
  (f .GPR)[7]! = j ∧ (f .GPR)[6]!.setWidth 32 = 0#32 ∧ (f .GPR)[2]!.setWidth 32 = 1#32 ∧
    (f .GPR)[1]!.setWidth 32 = 1#32 ∧ (f .GPR)[8]!.setWidth 32 = 1#32 ∧ (f .GPR)[9]!.setWidth 8 = 0#8

set_option maxHeartbeats 32000000 in
/-- `0x40fafb`–`0x40fb29`: the `emit`s of `ALU ADD 1 T0 RCX` and `LOAD RAX T0 0`, then
`add $0x20,%rsp`. -/
theorem xgp_e4 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 33 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fafb#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j) (hR : xgpR e.j f)
    (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40f9a0#64 xgpCode -∗ gP e Φ -∗ xgW e m c s -∗
      xiccKP e Φ E m c G0 c 0x40fb29#64 (Jit.jexec (Jit.emit 0 1 0x8b 0 true 11 0) e.i
        (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) e.i s).2).2 -∗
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
  -- push $0; push $0xb; call emit
  rw [ptsN_eq_bytes 8 (c - 8) q2]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 16) q1, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0xb : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (c - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fb04#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 16 - 8 := by xreg; rw [h4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact r7⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (s := s) (va := 0xb) (vd := 0)
    (pfx := 0) (w := 1) (opc := 1) (reg := 1) (rm := 11) (mem := false)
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
  have hle := Sep.xg_emit_len 0 1 1 1 false 11 0 e.i s
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) e.i s).2 = s2 at *
  replace h45 : (f5 .GPR)[4]! = c - 16 := by rw [h45]; bv_omega
  have g3 : (f5 .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG5 : f5 .GPR = G5 at *
  -- push $0; mov $1,%r9d; xor %r8d,%r8d; push $0xb; mov $0x8b,%ecx; mov $1,%edx; xor %esi,%esi;
  -- mov %rbx,%rdi; call emit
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
  xstep Hc with Q3 writes (bytesOf 8 (0xb : BitVec 64))
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 16 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fb25#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f5 .GPR)[4]! = c - 32 - 8 := by xreg; rw [h45]; bv_omega
  have hce : XGC e f5 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 5) (s := s2) (va := 0xb) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := 0) (rm := 11) (mem := true)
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
