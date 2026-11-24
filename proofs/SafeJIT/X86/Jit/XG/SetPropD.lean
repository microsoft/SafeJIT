import SafeJIT.X86.Jit.XG.SetPropC
import SafeJIT.X86.Jit.XG.GetPropD

/-! `gen_set_prop` (`src/x86_64/jit.c`), part D: `MOV RAX RDX; done = jumpFwd`, the patch loop
over the miss branches, and `callHelper H_SET_PROP; patchHere done`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x40fdfa`–`0x40fe32`: the `emit` of `MOV RAX RDX`, `done = branch_fwd(-1)` (to `r13`),
`test %r14d,%r14d; jle`. -/
theorem xsp_e7 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} (hm : 33 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fdfa#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j) (h14 : G0[14]! = 3#64)
    (hl : s.buf.length + 32 < 2 ^ 29) :
    ⊢ codeAt 0x40fc00#64 vsobj_xspCode -∗ gP e Φ -∗ xgW e m c s -∗
      xiccKP e Φ E m c (G0.set! 13 (BitVec.ofNat 64 (Jit.jexec (Jit.branchFwd none) e.i
          (Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) e.i s).2).1)) c 0x40fe32#64
        (Jit.jexec (Jit.branchFwd none) e.i (Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) e.i s).2).2 -∗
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
  -- push $0; mov $1,%edx; xor %r9d,%r9d; mov $2,%r8d; push $0; mov $0x89,%ecx; xor %esi,%esi;
  -- mov %rbx,%rdi; call emit
  rw [ptsN_eq_bytes 8 (c - 8) q2]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 16) q1, show c - 16 = c - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (c - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fe1b#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 16 - 8 := by xreg; rw [h4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (s := s) (va := 0) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := 2) (rm := 0) (mem := false)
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
  have hle := Sep.xg_emit_len 0 1 0x89 2 false 0 0 e.i s
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) e.i s).2 = s2 at *
  replace h45 : (f5 .GPR)[4]! = c - 16 := by rw [h45]; bv_omega
  have g3 : (f5 .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG5 : f5 .GPR = G5 at *
  -- mov $-1,%esi; mov %rbx,%rdi; call branch_fwd
  xstep Hc
  xstep Hc
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 16 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fe28#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h45] | (xreg; rw [h45]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f5 .GPR)[4]! = c - 16 - 8 := by xreg; rw [h45]
  have hce : XGC e f5 &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have hkc : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := by xq6_ck
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := m - 3) (f := f5) (s := s2) (cc := none)
    hce (by omega) (by xreg; rfl) (by intro c hc; cases hc) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, hr4⟩ HW
  clear hk
  have hk : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4 i hi).trans (hkc i hi)
  clear hgpr hcfg hrip hce hkc hk4 h4d
  subst hra1
  have hpos := Jit.xbf_pos none e.i s2
  have hlb := Jit.xgrow_branchFwd none e.i s2
  obtain ⟨r1, hr1⟩ : ∃ r, (Jit.jexec (Jit.branchFwd none) e.i s2).1 = r := ⟨_, rfl⟩
  generalize hs1 : (Jit.jexec (Jit.branchFwd none) e.i s2).2 = s1 at *
  rw [hr1] at hr4 hpos ⊢
  replace h44 : (f4 .GPR)[4]! = c - 16 := by rw [h44]; bv_omega
  have g14 : (f4 .GPR)[14]! = 3#64 := by rw [hk 14 (by decide), h14]
  have g0 : gpr32 f4 0 = BitVec.ofNat 32 r1 := by unfold gpr32; exact hr4
  generalize hG4 : f4 .GPR = G4 at *
  -- mov %eax,%r13d
  xstep Hc
  rw [g0] at hgpr
  -- pop %rax; pop %rdx
  rw [ptsN_eq_bytes 8 (c - 16) (0 : BitVec 64)]
  xstep Hc with Q1 (v := (0 : BitVec 64))
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  have hq : c - 16 + 8 = c - 8 := by bv_omega
  rw [ptsN_eq_bytes 8 (c - 8) (0 : BitVec 64)]
  xstep Hc with Q2 (v := (0 : BitVec 64))
  all_goals try (first | rw [h44, hq] | (xreg; rw [h44, hq]))
  all_goals try mside
  ihave Q1 := ptsN_of_bytes $$ Q1
  ihave Q2 := ptsN_of_bytes $$ Q2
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
  -- test %r14d,%r14d; jle
  have e14 : gpr32 f4 14 = 3#32 := by unfold gpr32; xreg; rw [g14]; rfl
  xstep Hc
  rw [e14] at hzf hsf
  xstep Hc
  iapply K $$ %f4 %⟨hcfg, ?_, by xreg; rw [h44, hq]; bv_omega, ?_⟩ HW
  · rw [hrip]; decide
  · intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals first | exact hk _ (by decide) | skip
    apply BitVec.eq_of_toNat_eq; simp; omega

end

set_option maxHeartbeats 32000000 in
/-- `0x40fe3b`–`0x40fe69`: one iteration of the loop patching the miss branches. -/
theorem xsp_oit {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c b : Addr} {g k : Nat} (hk4 : k < 3)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fe3b#64) (h3 : (f .GPR)[3]! = e.j)
    (h8 : (f .GPR)[8]! = b + BitVec.ofNat 64 (4 * k)) (h9 : (f .GPR)[9]! = b + 12#64)
    (hg : g + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x40fc00#64 vsobj_xspCode -∗ ptsN (b + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g) -∗
      xgW e m c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if k + 1 < 3 then 0x40fe3b#64 else 0x40fe69#64) ∧
          (f' .GPR)[8]! = b + BitVec.ofNat 64 (4 * (k + 1)) ∧ ∀ i ∈ xpKeep, i ≠ 8 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (b + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g) -∗
        xgW e m c (Jit.jexec (Jit.patchHere g) e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hm HW K
  ihave ⟨%hL, Hlen, Cl⟩ := xgW_len $$ HW
  generalize hG : f .GPR = G0 at *
  -- movslq (%r8),%rax
  rw [ptsN_eq_bytes 4 (b + BitVec.ofNat 64 (4 * k)) (BitVec.ofNat 32 g)]
  xstep Hc with Hm (v := BitVec.ofNat 32 g)
  all_goals try (first | rw [h8] | (xreg; rw [h8]))
  all_goals try pside
  rw [cs_sext_ofNat (by omega)] at hgpr
  -- mov 0x10(%rbx),%edi
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  -- xor %ecx,%ecx; lea 0x4(%rax),%edx; sub %edx,%edi
  xstep Hc
  xstep Hc
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 (g + 4) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have hx7 : gpr32 f 7 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx2, hx7] at hgpr
  ihave HW := Cl $$ Hlen
  iapply xp_patch (ca := 0x40fc00#64) (C := vsobj_xspCode) (h := 0x40fe48#64) (nz := g) (by simp [xpPH]) hcfg hrip
    (by xreg; exact h3) (by xreg) (by xreg; rfl) ?_ hg $$ Hc HW
  · simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [← xp_rel g s.buf.length hg (by omega)]
    apply BitVec.eq_of_toNat_eq; simp
  iintro %f' %⟨hcfg', hrip', hk'⟩ HW
  have h8' : (f' .GPR)[8]! = b + BitVec.ofNat 64 (4 * k) := by
    rw [hk' 8 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h8
  have h9' : (f' .GPR)[9]! = b + 12#64 := by
    rw [hk' 9 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h9
  have hkk : ∀ i ∈ xpKeep, i ≠ 8 → (f' .GPR)[i]! = G0[i]! := by
    intro i hi hi8
    rw [hk' i hi, hgpr]
    simp only [xpKeep, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hi8 | simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hk' hgpr
  rw [show (0x40fe48#64 : BitVec 64) + 24#64 = 0x40fe60#64 by rfl] at hrip'
  clear hcfg hrip
  generalize hG' : f' .GPR = G1 at *
  -- add $0x4,%r8; cmp %r8,%r9; jne
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h8', h9'] at hrip
  iapply K $$ %f %⟨hcfg, ?_, ?_, ?_⟩ Hm HW
  · have hd : b + 12#64 - (b + BitVec.ofNat 64 (4 * k) + 4#64) = BitVec.ofNat 64 (8 - 4 * k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hrip, hd]
    obtain _ | _ | _ | k := k
    all_goals first | omega | decide
  · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h8']
    apply BitVec.eq_of_toNat_eq; simp; omega
  · intro i hi hi8
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi8)]; exact hkk i hi hi8

set_option maxHeartbeats 32000000 in
/-- `0x40fe32`–`0x40fe69`: the loop patching the three miss branches (stored at `rsp + 4`). -/
theorem vsobj_xsp_loop {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {g0 g1 g2 : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fe32#64) (h3 : (f .GPR)[3]! = e.j) (h4 : (f .GPR)[4]! = c)
    (h14 : (f .GPR)[14]! = 3#64)
    (hg : ∀ g ∈ [g0, g1, g2], g + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x40fc00#64 vsobj_xspCode -∗
      ptsN (c + 4#64 + BitVec.ofNat 64 (4 * 0)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g0) -∗
      ptsN (c + 4#64 + BitVec.ofNat 64 (4 * 1)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g1) -∗
      ptsN (c + 4#64 + BitVec.ofNat 64 (4 * 2)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g2) -∗
      xgW e m c s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40fe69#64 ∧ ∀ i ∈ xgpKeep, (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        ptsN (c + 4#64 + BitVec.ofNat 64 (4 * 0)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g0) -∗
        ptsN (c + 4#64 + BitVec.ofNat 64 (4 * 1)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g1) -∗
        ptsN (c + 4#64 + BitVec.ofNat 64 (4 * 2)) (.own 1) rwPerm 4 (BitVec.ofNat 32 g2) -∗
        xgW e m c (Jit.jexec (Jit.patchAll [g0, g1, g2]) e.i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc C0 C1 C2 HW K
  simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false, forall_eq_or_imp, forall_eq] at hg
  obtain ⟨hg0, hg1, hg2⟩ := hg
  generalize hG : f .GPR = G0 at *
  -- lea 0x4(%rsp),%r8; lea (%r8,%r14,4),%r9
  xstep Hc
  xstep Hc
  have hK : ∀ i ∈ xpKeep, i ≠ 8 → i ≠ 9 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h8 h9
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h9), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h8)]
  have h3f : (f .GPR)[3]! = e.j := by xreg; exact h3
  have h9f : (f .GPR)[9]! = c + 4#64 + 12#64 := by
    xreg; rw [h4, h14, show (3#64 <<< 2#2 : BitVec 64) = 12#64 by decide]
  iapply xsp_oit (k := 0) (by omega) hcfg hrip h3f (by xreg; rw [h4]; simp) h9f hg0 $$ Hc C0 HW
  clear hgpr
  iintro %f1 %⟨hcfg1, hrip1, h81, hk1⟩ C0 HW
  have hl1 := xp_here_len g0 e.i s
  iapply xsp_oit (k := 1) (by omega) hcfg1 hrip1 (by rw [hk1 3 (by decide) (by decide)];  exact h3f) h81
    (by rw [hk1 9 (by decide) (by decide)]; exact h9f) (by omega) $$ Hc C1 HW
  iintro %f2 %⟨hcfg2, hrip2, h82, hk2⟩ C1 HW
  have hl2 := xp_here_len g1 e.i (Jit.jexec (Jit.patchHere g0) e.i s).2
  iapply xsp_oit (k := 2) (by omega) hcfg2 hrip2
    (by rw [hk2 3 (by decide) (by decide), hk1 3 (by decide) (by decide)];  exact h3f) h82
    (by rw [hk2 9 (by decide) (by decide), hk1 9 (by decide) (by decide)]; exact h9f)
    (by omega) $$ Hc C2 HW
  iintro %f3 %⟨hcfg3, hrip3, h83, hk3⟩ C2 HW
  rw [xp_all_cons, xp_all_cons, xp_all_cons,
    show ∀ s', (Jit.jexec (Jit.patchAll []) e.i s').2 = s' from fun _ => rfl]
  iapply K $$ %f3 %⟨hcfg3, by rw [hrip3]; rfl, ?_⟩ C0 C1 C2 HW
  intro i hi
  have hi' : i ∈ xpKeep ∧ i ≠ 8 ∧ i ≠ 9 := by
    simp only [xgpKeep, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hi', h8, h9⟩ := hi'
  rw [hk3 i hi' h8, hk2 i hi' h8, hk1 i hi' h8]
  exact hK i hi' h8 h9

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.call_helper_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- `0x40fe69`–`0x40fe9c`: `callHelper H_SET_PROP; patchHere done`. -/
theorem xsp_t {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {m : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {G0 : Vector (BitVec 64) 16} {dn : Nat} (hm : 45 ≤ m)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fe69#64) (h4 : (f .GPR)[4]! = c) (hal : c.toNat % 16 = 0)
    (hk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]!) (h3 : G0[3]! = e.j) (h13 : G0[13]! = BitVec.ofNat 64 dn)
    (hdn : dn + 4 ≤ s.buf.length) (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ codeAt 0x40fc00#64 vsobj_xspCode -∗ gP e Φ -∗ xgW e m c s -∗
      xq6K e Φ E m c G0 0x40fe9c#64 (Jit.jexec (Jit.patchHere dn) e.i (Jit.jexec (Jit.callHelper 10) e.i s).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW K
  have h3' : (f .GPR)[3]! = e.j := by rw [hk 3 (by decide), h3]
  generalize hG : f .GPR = Gi at *
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  -- mov %rbx,%rdi; mov $0xa,%esi; call call_helper
  xstep Hc
  xstep Hc
  rw [show m = m - 1 + 1 by omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (c - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fe76#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = c - 8 := by xreg; rw [h4]
  have hce : XGC e f &call_helper#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3'⟩
  ihave HS := call_helper_spec (e := e) (Φ := Φ) (E := E) (n := m - 1) (f := f) (s := s)
    hce (by omega) (show (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 10 by xreg; rfl) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
  have hfk : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gi[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | contradiction | simp (disch := decide) only [vector_set!_getElem!_ne]
  have hk5' : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := by
    intro i hi; rw [hk5 i hi, hfk i hi, hk i hi]
  have g3 : (f5 .GPR)[3]! = e.j := by rw [hk5' 3 (by decide), h3]
  have g13 : (f5 .GPR)[13]! = BitVec.ofNat 64 dn := by rw [hk5' 13 (by decide), h13]
  clear hgpr hcfg hrip hce hfk hk5 h4d hk
  subst hra1
  have hl3 := xq6_callHelper_len 10 e.i s
  have hl3' : s.buf.length ≤ (Jit.jexec (Jit.callHelper 10) e.i s).2.buf.length := Jit.xmono_callHelper 10 e.i s
  generalize hs3 : (Jit.jexec (Jit.callHelper 10) e.i s).2 = s3 at *
  replace h45 : (f5 .GPR)[4]! = c := by rw [h45]; bv_omega
  rw [show m - 1 + 1 = m by omega]
  ihave ⟨%hL, Hlen, Cl⟩ := xgW_len $$ HW
  generalize hG5 : f5 .GPR = G5 at *
  -- mov 0x10(%rbx),%edi
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s3.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s3.buf.length)
  all_goals try (first | rw [g3] | (xreg; rw [g3]))
  all_goals try pside
  -- lea 0x4(%r13),%eax; xor %ecx,%ecx; sub %eax,%edi; movslq %r13d,%rax
  xstep Hc
  xstep Hc
  have hx0 : gpr32 f5 0 = BitVec.ofNat 32 (dn + 4) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g13]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have hx7 : gpr32 f5 7 = BitVec.ofNat 32 s3.buf.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx0, hx7] at hgpr
  have hx13 : gpr32 f5 13 = BitVec.ofNat 32 dn := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [g13]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [hx13, cs_sext_ofNat (by omega)] at hgpr
  ihave HW := Cl $$ Hlen
  iapply xp_patch (ca := 0x40fc00#64) (C := vsobj_xspCode) (h := 0x40fe84#64) (nz := dn) (by simp [xpPH]) hcfg hrip
    (by xreg; exact g3) (by xreg) (by xreg; rfl) ?_ (by omega) $$ Hc HW
  · simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [← xp_rel dn s3.buf.length (by omega) (by omega)]
    apply BitVec.eq_of_toNat_eq; simp
  iintro %f' %⟨hcfg', hrip', hk'⟩ HW
  iapply K $$ %f' %⟨hcfg', by rw [hrip']; rfl, ?_, ?_⟩ HW
  · rw [hk' 4 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h45
  · intro i hi
    have hi' : i ∈ xpKeep := by
      simp only [calleeSaved, xpKeep, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hk' i hi', hgpr, ← hk5' i hi]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]

end

end SafeJIT.X86.Sep
