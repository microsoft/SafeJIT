import SafeJIT.X86.Jit.XG.ElemAddrPut

/-! `elem_addr` (`src/x86_64/jit.c`): proof of `elem_addr_spec`. Five `emit` calls with a
`deopt_if`, an inlined `put8` (`xea_tail`/`xea_grow`), a sixth `emit` and `ret`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ArchSem LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt]
variable [SafeJIT.Holds deopt_if_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- After the fifth `emit` (`0x40d4bb`): pop its arguments, read the buffer length and
capacity, and go to the fast or grow path of the `put8`. -/
theorem xea_site {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    {v1 v2 : BitVec 64}
    (hn : 38 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d4bb#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (hl : s.buf.length + 32 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40d400#64 xeaCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 v2 -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[3]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) e.i { s with buf := s.buf ++ [3#8] }).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW A1 A2 P1 Hr Hk
  generalize hG : f .GPR = G0 at *
  -- pop %rcx
  rw [ptsN_eq_bytes 8 (sp - 24) v1]
  xstep Hc with A1 (v := v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  -- movslq 0x10(%rbx),%rdx
  ihave ⟨Hs', Hos', HB, Cl'⟩ := xg8_open (n := n - 3) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := xg8_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl' $$ %s.buf %(le_refl _) Hs' Hos' HB
  -- pop %rsi
  have hq : G0[4]! + 8 = sp - 16 := by rw [h4]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 16) v2]
  xstep Hc with A2 (v := v2)
  all_goals try (first | rw [hq] | (xreg; rw [hq]))
  all_goals try mside
  ihave A1 := ptsN_of_bytes $$ A1
  ihave A2 := ptsN_of_bytes $$ A2
  ihave HW := xgW_pop (e := e) (sp := sp - 8) (n := n - 1) (s := s) 2 (by omega) (by bv_omega) $$ [HW A1 A2]
  · rw [show sp - 8 - BitVec.ofNat 64 (8 * 2) = sp - 24 by bv_omega, show n - 1 - 2 = n - 3 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [A1]
    · iexists _; iexact A1
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [A2]
    · iexists _; iexact A2
    iapply slots_zero
  -- the `put8` site
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := n - 1) (by omega) $$ HW
  rw [show sp - 8 - 152 = sp - 160 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  rw [hx2] at hzf
  -- je
  xstep Hc
  have hk4 : (f .GPR)[4]! = sp - 8 := by xreg; rw [hq]; bv_omega
  have hk3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := fun i hi h3' => by
    have hx : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hks i hi h3'
  clear hgpr
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx; jne
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : s.buf.length = 0
    · rw [if_neg (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx
      xstep Hc
      xstep Hc
      iapply xea_grow (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096)
        hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3)
        (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) (by omega) (by omega) hl
        (fun i hi h3' => by
          have hx : i ≠ 2 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
          rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr i hi h3')
        hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl P1 Hr Hk
    · rw [if_pos (by
        have : BitVec.ofNat 32 s.buf.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 s.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi; jmp
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f 2 = BitVec.ofNat 32 (2 * s.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp; omega
      xstep Hc
      rw [hy] at hgpr
      xstep Hc
      iapply xea_grow (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) (by omega) (by omega) hl
        (fun i hi h3' => by
          have hx : i ≠ 2 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
          rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr i hi h3')
        hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl P1 Hr Hk
  · have hne2 : (BitVec.ofNat 32 s.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    -- mov 0x8(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xea_tail (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap)
      hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3)
      (by xreg) (by xreg; exact hk2) (by omega) hc1 hl
      (fun i hi h3' => by
        have hx : i ≠ 0 := by simp [calleeSaved] at hi; omega
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr i hi h3')
      hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl P1 Hr Hk

theorem xea_jexec_modify (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (modify g : Jit.JM Unit) i s = ((), g s) := rfl

theorem xea_deopt_len (c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.deoptIf (some c)) i s).2.buf.length ≤ s.buf.length + 6 := by
  by_cases h : s.guards.length = 64
  · simp [Jit.deoptIf, Jit.jexec_bind, h, Jit.fail, xea_jexec_modify]
  · simp [Jit.deoptIf, Jit.jexec_bind, h, xea_jexec_modify, Jit.branchFwd, Jit.put8, Jit.len,
      Jit.le32]

/-- The state after `deopt_if` and the fourth and fifth `emit`. -/
abbrev xeaT (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) i (Jit.jexec (Jit.emit 0 1 0x8b 11 true 0 16) i
    (Jit.jexec (Jit.deoptIf (some 3)) i s).2).2).2

set_option maxHeartbeats 32000000 in
/-- From `0x40d465` (after the third `emit`): `deopt_if`, the fourth and fifth `emit`, then
`xea_site`. -/
theorem xea_body2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {u1 u2 : BitVec 64}
    (hn : 38 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d465#64) (h4 : (f .GPR)[4]! = sp - 24)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (hl : s.buf.length + 160 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40d400#64 xeaCode -∗ gP e Φ -∗ xgW e (n - 3) (sp - 24) s -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 u1 -∗ ptsN (sp - 16) (.own 1) rwPerm 8 u2 -∗
      ptsN (sp - 8) (.own 1) rwPerm 8 Gr[3]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) e.i { xeaT e.i s with buf := (xeaT e.i s).buf ++ [3#8] }).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW U1 U2 P1 Hr Hk
  generalize hG : f .GPR = G0 at *
  -- mov $3,%esi; mov %rbx,%rdi; call deopt_if
  xstep Hc
  xstep Hc
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d472#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4]
  have hce : XGC e f &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 4) (f := f) (s := s)
    (cc := some 3) hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3'
    have hx : i ≠ 1 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hks i hi h3'
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  have hl1 : (Jit.jexec (Jit.deoptIf (some 3)) e.i s).2.buf.length + 150 < 2 ^ 29 := by
    have := xea_deopt_len 3 e.i s; omega
  generalize hs1 : (Jit.jexec (Jit.deoptIf (some 3)) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 4 + 1 = n - 3 by omega]
  -- fourth emit: push $0x10; r9d; esi; push $7; r8d; ecx; rdi; edx; call
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 3 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%w1, Q1⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, T1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, T2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 24 - 8 - 8 by bv_omega,
    show sp - 24 - 8 - 8 + 8 = sp - 24 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) b2]
  xstep Hc with T2 writes (bytesOf 8 (16 : BitVec 64))
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d496#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 24 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3'
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3'
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s1) (va := 0#64) (vd := 16#64)
    (pfx := 0) (w := 1) (opc := 0x8b) (reg := 11) (rm := 0) (mem := true) (disp := 16) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [T1 T2] Q1
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 24 - 8 - 8 - 8 + 8#64 = sp - 24 - 8 - 8 by bv_omega,
      show sp - 24 - 8 - 8 - 8 + 16#64 = sp - 24 - 8 by bv_omega]
    ihave T1 := ptsN_of_bytes $$ T1
    ihave T2 := ptsN_of_bytes $$ T2
    iframe T1 T2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 24 - 8 - 8 - 8 + 8#64 = sp - 24 - 8 - 8 by bv_omega,
    show sp - 24 - 8 - 8 - 8 + 16#64 = sp - 24 - 8 by bv_omega]
  have g3' : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; exact q3
  have gk' : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := fun i hi h3' => by
    rw [hk3 i hi]; exact hfk i hi h3'
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by
    rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d hfk q3 M g3 gk h42
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x8b 11 true 0 16) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length + 140 < 2 ^ 29 := by
    have := xg_emit_len 0 1 0x8b 11 true 0 16 e.i s1; rw [hs2] at this; omega
  generalize hG3 : f3 .GPR = G3 at *
  rw [show n - 6 + 1 = n - 5 by omega]
  -- add $0x20,%rsp
  xstep Hc
  have h44 : (f3 .GPR)[4]! = sp - 8 := by xreg; rw [h43]; bv_omega
  have h44g : G3[4]! + 32#64 = sp - 8 := by rw [h43]; bv_omega
  ihave HW := xgW_pop (e := e) (sp := sp - 8) (n := n - 1) (s := s2) 4 (by omega) (by bv_omega)
    $$ [HW T1 T2 U1 U2]
  · rw [show sp - 8 - BitVec.ofNat 64 (8 * 4) = sp - 40 by bv_omega, show n - 1 - 4 = n - 5 by omega]
    rw [show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
    iframe HW
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    rw [show sp - 32 + 8 = sp - 24 by bv_omega]
    iapply slots_succ.2
    isplitl [U1]
    · iexists _; iexact U1
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [U2]
    · iexists _; iexact U2
    iapply slots_zero
  -- fifth emit: ecx; esi; push $0; edx; r9d; r8d; push $6; rdi; call
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 1 - 2 = n - 4 + 1 by omega]
  ihave ⟨⟨%w2, Q2⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%c1, V1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%c2, V2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 8 - BitVec.ofNat 64 (8 * 2) = sp - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 + 8 = sp - 8 - 8 by bv_omega]
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 8 - 8) c2]
  xstep Hc with V2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h44g] | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8) c1]
  xstep Hc with V1 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (first | rw [h44g] | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) w2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40d4bb#64 := ⟨_, rfl⟩
  xstep Hc with Q2 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h44g] | rw [h44] | (xreg; rw [h44]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f3 .GPR)[4]! = sp - 8 - 8 - 8 - 8 := by xreg; rw [h44g]
  have hce : XGC e f3 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3'⟩
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3'
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk' i hi h3'
  have q3 : (f3 .GPR)[3]! = e.j := by xreg; exact g3'
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := s2) (va := 1#64) (vd := 0#64)
    (pfx := 0) (w := 1) (opc := 0xc1) (reg := 4) (rm := 1) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra3) h4d (by bv_omega)) $$ HM HP HW [V1 V2] Q2
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 8 - 8 - 8 - 8 + 8#64 = sp - 8 - 8 - 8 by bv_omega,
      show sp - 8 - 8 - 8 - 8 + 16#64 = sp - 8 - 8 by bv_omega]
    ihave V1 := ptsN_of_bytes $$ V1
    ihave V2 := ptsN_of_bytes $$ V2
    iframe V1 V2
  iintro %f4 %⟨hcfg4, hrip4, h45, hk4⟩ ⟨V1, V2⟩ HW
  try rw [h4d]
  rw [show sp - 8 - 8 - 8 - 8 + 8#64 = sp - 24 by bv_omega,
    show sp - 8 - 8 - 8 - 8 + 16#64 = sp - 16 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show n - 4 + 1 = n - 3 by omega]
  subst hra3
  have hl3 : (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) e.i s2).2.buf.length + 32 < 2 ^ 29 := by
    have := xg_emit_len 0 1 0xc1 4 false 1 0 e.i s2; omega
  subst hs2 hs1
  iapply (xea_site hn hcfg4 hrip4 (by rw [h45]; (try rw [h4d]); bv_omega) hsp hal hs8
    (by rw [hk4 3 (by decide)]; exact q3) hl3
    (fun i hi h3' => by rw [hk4 i hi]; exact hfk i hi h3') hpm) $$ Hc HP HW V1 V2 P1 Hr Hk

/-- The state after the first three `emit`s. -/
abbrev xeaS3 (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.emit 0 1 0x39 11 false 1 0) i (Jit.jexec (Jit.emit 0 0 0x89 1 false 1 0) i
    (Jit.jexec (Jit.emit 0 0 0x8b 11 true 0 4) i s).2).2).2

set_option maxHeartbeats 32000000 in
/-- From the entry: save `rbx`, the first three `emit`s, then `xea_body2`. -/
theorem xea_body1 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 38 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40d400#64) (h4 : (f .GPR)[4]! = sp)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h7 : (f .GPR)[7]! = e.j)
    (hl : s.buf.length + 512 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40d400#64 xeaCode -∗ gP e Φ -∗ xgW e n sp s -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.emit 0 1 1 1 false 11 0) e.i
          { xeaT e.i (xeaS3 e.i s) with buf := (xeaT e.i (xeaS3 e.i s)).buf ++ [3#8] }).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hr Hk
  have g3 : (f .GPR)[3]! = Gr[3]! := hks 3 (by decide)
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hf, HW⟩ := xgW_push 3 (by omega) $$ HW
  rw [show n - 3 = n - 4 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%a1, S1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a3, S3⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 3) = sp - 24 from rfl,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 8) a3]
  xstep Hc with S3 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [h4])
  all_goals try (rw [g3])
  all_goals try mside
  -- mov $1,%r9d; mov $0xb,%r8d; xor %edx,%edx
  xstep Hc
  xstep Hc
  xstep Hc
  -- push $4
  rw [ptsN_eq_bytes 8 (sp - 16) a2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with S2 writes (bytesOf 8 (4 : BitVec 64))
  all_goals try (simp only [h4])
  all_goals try mside
  -- mov $0x8b,%ecx; xor %esi,%esi; mov %rdi,%rbx
  xstep Hc
  xstep Hc
  xstep Hc
  -- push $7
  rw [ptsN_eq_bytes 8 (sp - 24) a1, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with S1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (simp only [h4])
  all_goals try mside
  -- call emit
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d422#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (simp only [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  rw [show sp - 8 - 8 - 8 - 8 = sp - 24 - 8 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  have h4d : (f .GPR)[4]! = sp - 24 - 8 := by xreg; rw [h4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3'
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hks i hi
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := s) (va := 0#64) (vd := 4#64)
    (pfx := 0) (w := 0) (opc := 0x8b) (reg := 11) (rm := 0) (mem := true) (disp := 4) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [S1 S2] Q0
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    iframe S1 S2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨S1, S2⟩ HW
  try rw [h4d]
  rw [show sp - 24 - 8 + 8#64 = sp - 24 by bv_omega, show sp - 24 - 8 + 16#64 = sp - 16 by bv_omega]
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3' => by
    rw [hk2 i hi]; exact hfk i hi h3'
  replace h42 : (f2 .GPR)[4]! = sp - 24 := by
    rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d hfk f3 M
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x8b 11 true 0 4) e.i s).2 = s1 at *
  have hl1 : s1.buf.length + 502 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x8b 11 true 0 4 e.i s; rw [hs1] at this; omega
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 4 + 1 = n - 3 by omega]
  -- second emit: push $0; r9d; r8d; push $6; ecx; edx; esi; rdi; call
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 3 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%w1, Q1⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, T1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, T2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 24 - 8 - 8 by bv_omega,
    show sp - 24 - 8 - 8 + 8 = sp - 24 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) b2]
  xstep Hc with T2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (simp only [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (simp only [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d440#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (simp only [h42])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 24 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3'
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3'
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s1) (va := 1#64) (vd := 0#64)
    (pfx := 0) (w := 0) (opc := 0x89) (reg := 1) (rm := 1) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [T1 T2] Q1
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 24 - 8 - 8 - 8 + 8#64 = sp - 24 - 8 - 8 by bv_omega,
      show sp - 24 - 8 - 8 - 8 + 16#64 = sp - 24 - 8 by bv_omega]
    ihave T1 := ptsN_of_bytes $$ T1
    ihave T2 := ptsN_of_bytes $$ T2
    iframe T1 T2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 24 - 8 - 8 - 8 + 8#64 = sp - 24 - 8 - 8 by bv_omega,
    show sp - 24 - 8 - 8 - 8 + 16#64 = sp - 24 - 8 by bv_omega]
  have g3' : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; exact q3
  have gk' : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := fun i hi h3' => by
    rw [hk3 i hi]; exact hfk i hi h3'
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by
    rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d hfk q3 M g3 gk h42
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x89 1 false 1 0) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length + 492 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x89 1 false 1 0 e.i s1; rw [hs2] at this; omega
  generalize hG3 : f3 .GPR = G3 at *
  rw [show n - 6 + 1 = n - 5 by omega]
  -- add $0x20,%rsp
  xstep Hc
  have h44 : (f3 .GPR)[4]! = sp - 8 := by xreg; rw [h43]; bv_omega
  have h44g : G3[4]! + 32#64 = sp - 8 := by rw [h43]; bv_omega
  ihave HW := xgW_pop (e := e) (sp := sp - 8) (n := n - 1) (s := s2) 4 (by omega) (by bv_omega)
    $$ [HW T1 T2 S1 S2]
  · rw [show sp - 8 - BitVec.ofNat 64 (8 * 4) = sp - 40 by bv_omega, show n - 1 - 4 = n - 5 by omega]
    rw [show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show sp - 24 - 8 = sp - 32 by bv_omega]
    iframe HW
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    rw [show sp - 32 + 8 = sp - 24 by bv_omega]
    iapply slots_succ.2
    isplitl [S1]
    · iexists _; iexact S1
    rw [show sp - 24 + 8 = sp - 16 by bv_omega]
    iapply slots_succ.2
    isplitl [S2]
    · iexists _; iexact S2
    iapply slots_zero
  -- third emit: r9d; esi; push $0; r8d; ecx; rdi; push $6; edx; call
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 1 - 2 = n - 4 + 1 by omega]
  ihave ⟨⟨%w2, Q2⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%c1, U1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%c2, U2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 8 - BitVec.ofNat 64 (8 * 2) = sp - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 + 8 = sp - 8 - 8 by bv_omega]
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 8 - 8) c2]
  xstep Hc with U2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h44g] | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8) c1]
  xstep Hc with U1 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try (first | rw [h44g] | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) w2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40d465#64 := ⟨_, rfl⟩
  xstep Hc with Q2 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h44g] | rw [h44] | (xreg; rw [h44]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f3 .GPR)[4]! = sp - 8 - 8 - 8 - 8 := by xreg; rw [h44g]
  have hce : XGC e f3 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3'⟩
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3'
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk' i hi h3'
  have q3 : (f3 .GPR)[3]! = e.j := by xreg; exact g3'
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 4) (s := s2) (va := 1#64) (vd := 0#64)
    (pfx := 0) (w := 1) (opc := 0x39) (reg := 11) (rm := 1) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra3) h4d (by bv_omega)) $$ HM HP HW [U1 U2] Q2
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 8 - 8 - 8 - 8 + 8#64 = sp - 8 - 8 - 8 by bv_omega,
      show sp - 8 - 8 - 8 - 8 + 16#64 = sp - 8 - 8 by bv_omega]
    ihave U1 := ptsN_of_bytes $$ U1
    ihave U2 := ptsN_of_bytes $$ U2
    iframe U1 U2
  iintro %f4 %⟨hcfg4, hrip4, h45, hk4⟩ ⟨U1, U2⟩ HW
  try rw [h4d]
  rw [show sp - 8 - 8 - 8 - 8 + 8#64 = sp - 24 by bv_omega,
    show sp - 8 - 8 - 8 - 8 + 16#64 = sp - 16 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show n - 4 + 1 = n - 3 by omega]
  subst hra3
  ihave S3 := ptsN_of_bytes $$ S3
  have hl3 : (Jit.jexec (Jit.emit 0 1 0x39 11 false 1 0) e.i s2).2.buf.length + 160 < 2 ^ 29 := by
    have := xg_emit_len 0 1 0x39 11 false 1 0 e.i s2; omega
  subst hs2 hs1
  iapply (xea_body2 hn hcfg4 hrip4 (by rw [h45]; (try rw [h4d]); bv_omega) hsp hal hs8
    (by rw [hk4 3 (by decide)]; exact q3) hl3
    (fun i hi h3' => by rw [hk4 i hi]; exact hfk i hi h3') hpm) $$ Hc HP HW U1 U2 S3 Hr Hk

set_option maxHeartbeats 2000000 in
theorem xea_jexec (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec Jit.elemAddr i s = Jit.jexec (Jit.emit 0 1 1 1 false 11 0) i
      { xeaT i (xeaS3 i s) with buf := (xeaT i (xeaS3 i s)).buf ++ [3#8] } := rfl

set_option maxHeartbeats 16000000 in
spec_holds elem_addr_spec := by
  unfold XGSpec XGSpecR
  rw [xea_jexec]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d400#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  obtain ⟨sp, hsp⟩ : ∃ sp, (f .GPR)[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xeaCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp] at hn8 ⊢
  iapply (xea_body1 (Gr := f .GPR) hn hcfg hrip hsp hsp hal hn8 h7 hl
    (fun i _ => rfl) hpm) $$ Hc HP HW Hr Hk

end SafeJIT.X86.Sep
