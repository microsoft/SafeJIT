import SafeJIT.X86.Jit.XG.LoadDoublePatch

/-! `load_double` (`src/x86_64/jit.c`): the three epilogues and the two fast paths (the slot is
known to be an integer or a double: one `emit`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The five callee-saved registers `load_double` saves (`rbx` lowest). -/
abbrev xldFr (Gr : Vector (BitVec 64) 16) (sp : Addr) : IP := iprop(
  ptsN (sp - 40) (.own 1) rwPerm 8 Gr[3]! ∗ ptsN (sp - 32) (.own 1) rwPerm 8 Gr[5]! ∗
  ptsN (sp - 24) (.own 1) rwPerm 8 Gr[12]! ∗ ptsN (sp - 16) (.own 1) rwPerm 8 Gr[13]! ∗
  ptsN (sp - 8) (.own 1) rwPerm 8 Gr[14]!)

set_option maxHeartbeats 32000000 in
/-- From one of the epilogues (`pop %rbx` … `ret`): restore and return. -/
theorem xld_epi {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {sF : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm}
    (hn : 5 ≤ n) (hcfg : Cfg f)
    (hrip : f .RIP = 0x40f41d#64 ∨ f .RIP = 0x40f494#64 ∨ f .RIP = 0x40f4c1#64)
    (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40f2c0#64 xldCode -∗ xgW e (n - 5) (sp - 40) sF -∗ xldFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp sF)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW ⟨P3, P5, P12, P13, P14⟩ Hr Hk
  generalize hG : f .GPR = G0 at *
  have a1 : sp - 40 + 8 = sp - 32 := by bv_omega
  have a2 : sp - 32 + 8 = sp - 24 := by bv_omega
  have a3 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a4 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a5 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 40 + 8#64 = sp - 32 := a1
  have a2' : sp - 32 + 8#64 = sp - 24 := a2
  have a3' : sp - 24 + 8#64 = sp - 16 := a3
  have a4' : sp - 16 + 8#64 = sp - 8 := a4
  have a5' : sp - 8 + 8#64 = sp := a5
  rcases hrip with hrip | hrip | hrip
  all_goals
    rw [ptsN_eq_bytes 8 (sp - 40) Gr[3]!]
    xstep Hc with P3 (v := Gr[3]!)
    all_goals try (rw [h4])
    all_goals try mside
    rw [ptsN_eq_bytes 8 (sp - 32) Gr[5]!]
    xstep Hc with P5 (v := Gr[5]!)
    all_goals try (first | simp only [h4, a1, a1'] | (xreg; simp only [h4, a1, a1']))
    all_goals try mside
    rw [ptsN_eq_bytes 8 (sp - 24) Gr[12]!]
    xstep Hc with P12 (v := Gr[12]!)
    all_goals try (first | simp only [h4, a1, a1', a2, a2'] | (xreg; simp only [h4, a1, a1', a2, a2']))
    all_goals try mside
    rw [ptsN_eq_bytes 8 (sp - 16) Gr[13]!]
    xstep Hc with P13 (v := Gr[13]!)
    all_goals try (first | simp only [h4, a1, a1', a2, a2', a3, a3'] | (xreg; simp only [h4, a1, a1', a2, a2', a3, a3']))
    all_goals try mside
    rw [ptsN_eq_bytes 8 (sp - 8) Gr[14]!]
    xstep Hc with P14 (v := Gr[14]!)
    all_goals try (first | simp only [h4, a1, a1', a2, a2', a3, a3', a4, a4'] | (xreg; simp only [h4, a1, a1', a2, a2', a3, a3', a4, a4']))
    all_goals try mside
    have h4e : (f .GPR)[4]! = sp := by xreg; simp only [h4, a1, a1', a2, a2', a3, a3', a4, a4', a5, a5']
    have hke : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
      intro i hi
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      exact h15
    generalize hG4 : f .GPR = G4 at *
    xstep Hc with Hr (v := ra)
    all_goals try (rw [h4e])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4e]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), hke i hi]
    ihave P3 := ptsN_of_bytes $$ P3
    ihave P5 := ptsN_of_bytes $$ P5
    ihave P12 := ptsN_of_bytes $$ P12
    ihave P13 := ptsN_of_bytes $$ P13
    ihave P14 := ptsN_of_bytes $$ P14
    iapply Hk $$ %f %hret [HW P3 P5 P12 P13 P14] Hr
    isplitr
    · ipureintro; trivial
    iapply (xgW_pop (e := e) 5 (by omega) (by omega))
    rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [P3]
    · iexists _; iexact P3
    rw [a1]
    iapply slots_succ.2
    isplitl [P5]
    · iexists _; iexact P5
    rw [a2]
    iapply slots_succ.2
    isplitl [P12]
    · iexists _; iexact P12
    rw [a3]
    iapply slots_succ.2
    isplitl [P13]
    · iexists _; iexact P13
    rw [a4]
    iapply slots_succ.2
    isplitl [P14]
    · iexists _; iexact P14
    iapply slots_zero

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- The fast paths (`0x40f4a0`: `cvtsi2sd`, `0x40f470`: `movq`): one `emit`, restore and return. -/
theorem xld_fast {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {x pfx w opc : Nat}
    (hA : (f .RIP = 0x40f4a0#64 ∧ pfx = 0xf2 ∧ w = 0 ∧ opc = 0xf2a) ∨
      (f .RIP = 0x40f470#64 ∧ pfx = 0x66 ∧ w = 1 ∧ opc = 0xf6e))
    (hn : 42 ≤ n) (hcfg : Cfg f) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 x) (hx : x < 16) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hl : s.buf.length + 16 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40f2c0#64 xldCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗ xldFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (Jit.jexec (Jit.emit pfx w opc x false 10 0) e.i s).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%a1, S1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 40 - 8 - 8 by bv_omega,
    show sp - 40 - 8 - 8 + 8 = sp - 40 - 8 by bv_omega]
  have e5 : gpr32 f 5 = BitVec.ofNat 32 x := by
    simp only [gpr32, hG]; rw [h5]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  obtain ⟨R, hR⟩ : ∃ R : Addr, R = if f .RIP = 0x40f4a0#64 then 0x40f4be#64 else 0x40f491#64 := ⟨_, rfl⟩
  rcases hA with ⟨hrip, hp, hw, ho⟩ | ⟨hrip, hp, hw, ho⟩
  all_goals
    rw [hrip] at hR
    first | rw [if_pos rfl] at hR | rw [if_neg (by decide)] at hR
    -- push $0
    rw [ptsN_eq_bytes 8 (sp - 40 - 8) a2]
    xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (simp only [h4])
    all_goals try mside
    -- mov %ebp,%r8d; mov %rbx,%rdi; xor %r9d,%r9d
    have e5' : gpr32 f 5 = BitVec.ofNat 32 x := by
      simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
      simp only [gpr32, hG] at e5; exact e5
    xstep Hc
    rw [e5'] at hgpr
    xstep Hc
    xstep Hc
    -- push $0xa
    rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8) a1]
    xstep Hc with S1 writes (bytesOf 8 (10 : BitVec 64))
    all_goals try (simp only [h4])
    all_goals try mside
    -- ecx, edx, esi; call emit
    xstep Hc
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8 - 8) w0]
    obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = R := ⟨_, rfl⟩
    xstep Hc with Q0 writes (bytesOf 8 ra1)
    all_goals try (simp only [h4])
    all_goals try (subst hra1; subst hR; mside)
    rw [bytesOf_qword ra1]
    have h4d : (f .GPR)[4]! = sp - 40 - 8 - 8 - 8 := by xreg; rw [h4]
    have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
    have q3 : (f .GPR)[3]! = e.j := by xreg; exact h3
    have q15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact h15
    have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s) (va := 10#64) (vd := 0#64)
      (pfx := pfx) (w := w) (opc := opc) (reg := x) (rm := 10) (mem := false) (disp := 0) hce (by omega)
      (by rw [hp]; xreg <;> rfl) (by rw [hw]; xreg <;> rfl) (by rw [ho]; xreg <;> rfl)
      (by xreg; apply BitVec.eq_of_toNat_eq; simp) (by xreg <;> rfl)
      (by decide) (by decide)
      (by omega) (by omega) (by omega) hx (by decide) (by decide) (by decide) hl)
    ihave HM := M
    iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [S1 S2] Q0
    · unfold emitArgs
      try rw [h4d]
      rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 40 - 8 - 8 by bv_omega,
        show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 40 - 8 by bv_omega]
      ihave S1 := ptsN_of_bytes $$ S1
      ihave S2 := ptsN_of_bytes $$ S2
      iframe S1 S2
    iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨S1, S2⟩ HW
    try rw [h4d]
    rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 56 by bv_omega,
      show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 48 by bv_omega, show sp - 40 - 8 - 8 = sp - 56 by bv_omega,
      show n - 8 + 1 = n - 7 by omega]
    have u15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; exact q15
    replace h42 : (f2 .GPR)[4]! = sp - 56 := by rw [h42]; (try rw [h4d]); bv_omega
    clear hgpr hk2 hcfg hce h4d M q3 q15
    subst hra1; subst hR
    generalize hs1 : (Jit.jexec (Jit.emit pfx w opc x false 10 0) e.i s).2 = s1 at *
    generalize hG2 : f2 .GPR = G2 at *
    -- two pops
    rw [ptsN_eq_bytes 8 (sp - 56) 10#64]
    xstep Hc with S1 (v := 10#64)
    all_goals try (rw [h42])
    all_goals try mside
    have b1 : sp - 56 + 8 = sp - 48 := by bv_omega
    have b1' : sp - 56 + 8#64 = sp - 48 := b1
    rw [ptsN_eq_bytes 8 (sp - 48) 0#64]
    xstep Hc with S2 (v := 0#64)
    all_goals try (first | simp only [h42, b1, b1'] | (xreg; simp only [h42, b1, b1']))
    all_goals try mside
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    have v4 : (f2 .GPR)[4]! = sp - 40 := by xreg; simp only [h42, b1, b1']; bv_omega
    have v15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact u15
    ihave HW := (xgW_pop (e := e) (n := n - 5) (sp := sp - 40) (s := s1) 2 (by omega) (by bv_omega)) $$ [S1 S2 HW]
    · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
      iframe HW
      iapply slots_succ.2
      isplitl [S1]
      · iexists _; iexact S1
      rw [b1]
      iapply slots_succ.2
      isplitl [S2]
      · iexists _; iexact S2
      rw [show sp - 48 + 8 = sp - 40 by bv_omega]
      iapply slots_zero
    iapply (xld_epi (by omega) hcfg (by simp [hrip]) v4 hsp hs8 v15 hpm) $$ Hc HW Fr Hr Hk

end SafeJIT.X86.Sep
