import SafeJITX86.Jit.XG.GuardBoolPut

/-! `guard_bool` (`src/x86_64/jit.c`): proof of `guard_bool_spec`. Unless the slot is known to be
a boolean, three `emit` calls, an inlined `put8` (`xgb_tail`/`xgb_grow`), a call to `deopt_if`
and a tail call to `refine`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds deopt_if_spec.Stmt] [SafeJIT.Holds refine_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- After the third `emit` (`0x40e611`): pop its arguments, read the buffer length and
capacity, and go to the fast or grow path of the `put8`. -/
theorem xgb_site {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int}
    {w v1 v2 : BitVec 64}
    (hn : 40 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e611#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 160 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e590#64 xgbCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 32) (.own 1) rwPerm 8 v2 -∗
      ptsN (sp - 24) (.own 1) rwPerm 8 w -∗
      ptsN (sp - 16) (.own 1) rwPerm 8 Gr[3]! -∗ ptsN (sp - 8) (.own 1) rwPerm 8 Gr[5]! -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.refine k 3) e.i (Jit.jexec (Jit.deoptIf (some 3)) e.i (xgbS4 s)).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW A1 A2 P0 P1 P2 Hr Hk
  generalize hG : f .GPR = G0 at *
  -- pop %rax
  rw [ptsN_eq_bytes 8 (sp - 40) v1]
  xstep Hc with A1 (v := v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  -- movslq 0x10(%rbx),%rdx
  ihave ⟨Hs', Hos', HB, Cl'⟩ := xg8_open (n := n - 5) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := xg8_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl' $$ %s.buf %(le_refl _) Hs' Hos' HB
  -- pop %rcx
  have hq : G0[4]! + 8 = sp - 32 := by rw [h4]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 32) v2]
  xstep Hc with A2 (v := v2)
  all_goals try (first | rw [hq] | (xreg; rw [hq]))
  all_goals try mside
  ihave A1 := ptsN_of_bytes $$ A1
  ihave A2 := ptsN_of_bytes $$ A2
  ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s) 2 (by omega) (by bv_omega) $$ [HW A1 A2]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 40 by bv_omega, show n - 3 - 2 = n - 5 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [A1]
    · iexists _; iexact A1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [A2]
    · iexists _; iexact A2
    iapply slots_zero
  -- the `put8` site
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := n - 3) (by omega) $$ HW
  rw [show sp - 24 - 152 = sp - 176 by bv_omega]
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
  have hk4 : (f .GPR)[4]! = sp - 24 := by xreg; rw [hq]; bv_omega
  have hk3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have hk5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h5
  have hk2 : (f .GPR)[2]! = BitVec.ofNat 64 s.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  have hkr : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := fun i hi h3' h5' => by
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 := by simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hks i hi h3' h5'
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
      iapply xgb_grow (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 4096) (k := k) (w := w)
        hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3) (by xreg; exact hk5)
        (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) hk0 hk (by omega) (by omega) hl
        (fun i hi h3' h5' => by
          have hx : i ≠ 2 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
          rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr i hi h3' h5')
        hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl P0 P1 P2 Hr Hk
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
      iapply xgb_grow (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s.buf.length)
        (k := k) (w := w)
        hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3) (by xreg; exact hk5)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp; omega)
        (by xreg; exact cs_sext_ofNat (by omega)) hk0 hk (by omega) (by omega) hl
        (fun i hi h3' h5' => by
          have hx : i ≠ 2 ∧ i ≠ 6 := by simp [calleeSaved] at hi; omega
          rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr i hi h3' h5')
        hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl P0 P1 P2 Hr Hk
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
    iapply xgb_tail (e := e) (n := n) (s := s) (Gr := Gr) (sp := sp) (b := b) (cap := cap) (k := k) (w := w)
      hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3) (by xreg; exact hk5)
      (by xreg) (by xreg; exact hk2) hk0 hk (by omega) hc1 hl
      (fun i hi h3' h5' => by
        have hx : i ≠ 0 := by simp [calleeSaved] at hi; omega
        rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hkr i hi h3' h5')
      hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl P0 P1 P2 Hr Hk

/-- The state after the three `emit`s. -/
abbrev xgbS3 (i : Jit.JIn) (r : Nat) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) i (Jit.jexec (Jit.emit 0 1 0x31 15 false 11 0) i
    (Jit.jexec (Jit.emit 0 1 0x89 r false 11 0) i s).2).2).2

variable [SafeJIT.Holds emit_os_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From `0x40e5a4` (the slot is not known to be a boolean): save `rbp`/`rbx`, the three
`emit`s, then `xgb_site`. -/
theorem xgb_body {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r : Nat} {k : Int}
    (hn : 40 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e5a4#64) (h4 : (f .GPR)[4]! = sp)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h7 : (f .GPR)[7]! = e.j)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (h0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofInt 32 k)
    (hr : r < 16) (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 256 < 2 ^ 29)
    (hks : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]!) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e590#64 xgbCode -∗ gP e Φ -∗ xgW e n sp s -∗ bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (Jit.jexec (Jit.refine k 3) e.i (Jit.jexec (Jit.deoptIf (some 3)) e.i (xgbS4 (xgbS3 e.i r s))).2).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Hr Hk
  have g5 : (f .GPR)[5]! = Gr[5]! := hks 5 (by decide)
  have g3 : (f .GPR)[3]! = Gr[3]! := hks 3 (by decide)
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%a1, S1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a3, S3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a4, S4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a5, S5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 8) a5]
  xstep Hc with S5 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [h4])
  all_goals try (rw [g5])
  all_goals try mside
  -- mov %esi,%r8d; xor %r9d,%r9d; mov $0x89,%ecx
  have e6 : gpr32 f 6 = BitVec.ofNat 32 r := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  xstep Hc
  -- push %rbx
  rw [ptsN_eq_bytes 8 (sp - 16) a4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with S4 writes (bytesOf 8 Gr[3]!)
  all_goals try (simp only [h4, g3])
  all_goals try mside
  -- mov $1,%edx; xor %esi,%esi; mov %rdi,%rbx; mov %rax,%rbp; sub $8,%rsp
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  -- push $0; push $0xb
  rw [ptsN_eq_bytes 8 (sp - 32) a2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (simp only [h4])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) a1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with S1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (simp only [h4])
  all_goals try mside
  -- call emit
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e5cb#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (simp only [h4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 40 - 8 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5'
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact hks i hi
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have f5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact h0
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s) (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 1) (opc := 0x89) (reg := r) (rm := 11) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg; apply BitVec.eq_of_toNat_eq; simp) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [S1 S2] Q0
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    iframe S1 S2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨S1, S2⟩ HW
  try rw [h4d]
  rw [show sp - 40 - 8 + 8#64 = sp - 40 by bv_omega, show sp - 40 - 8 + 16#64 = sp - 32 by bv_omega]
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
  have g5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 5 (by decide)]; exact f5
  have gk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := fun i hi h3' h5' => by
    rw [hk2 i hi]; exact hfk i hi h3' h5'
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by
    rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d hfk f3 f5 M
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0 1 0x89 r false 11 0) e.i s).2 = s1 at *
  have hl1 : s1.buf.length + 246 < 2 ^ 29 := by
    have := xg_emit_len 0 1 0x89 r false 11 0 e.i s; rw [hs1] at this; omega
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 6 + 1 = n - 5 by omega]
  -- second emit: push $0; xor r9d; mov $0xf,r8d; push $0xb; ecx; edx; esi; rdi; call
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%w1, Q1⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, T1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, T2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 40 - 8 - 8 by bv_omega,
    show sp - 40 - 8 - 8 + 8 = sp - 40 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) b2]
  xstep Hc with T2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (simp only [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (simp only [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40e5ec#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (simp only [h42])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5'
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk i hi h3' h5'
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact g5
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 1) (opc := 0x31) (reg := 15) (rm := 11) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [T1 T2] Q1
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 40 - 8 - 8 by bv_omega,
      show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 40 - 8 by bv_omega]
    ihave T1 := ptsN_of_bytes $$ T1
    ihave T2 := ptsN_of_bytes $$ T2
    iframe T1 T2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 40 - 8 - 8 by bv_omega,
    show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 40 - 8 by bv_omega]
  have g3' : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; exact q3
  have g5' : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk3 5 (by decide)]; exact q5
  have gk' : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := fun i hi h3' h5' => by
    rw [hk3 i hi]; exact hfk i hi h3' h5'
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by
    rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d hfk q3 q5 M g3 g5 gk h42
  subst hra2
  generalize hs2 : (Jit.jexec (Jit.emit 0 1 0x31 15 false 11 0) e.i s1).2 = s2 at *
  have hl2 : s2.buf.length + 236 < 2 ^ 29 := by
    have := xg_emit_len 0 1 0x31 15 false 11 0 e.i s1; rw [hs2] at this; omega
  generalize hG3 : f3 .GPR = G3 at *
  rw [show n - 8 + 1 = n - 7 by omega]
  -- add $0x20,%rsp
  xstep Hc
  have h44 : (f3 .GPR)[4]! = sp - 24 := by xreg; rw [h43]; bv_omega
  have h44g : G3[4]! + 32#64 = sp - 24 := by rw [h43]; bv_omega
  ihave HW := xgW_pop (e := e) (sp := sp - 24) (n := n - 3) (s := s2) 4 (by omega) (by bv_omega)
    $$ [HW T1 T2 S1 S2]
  · rw [show sp - 24 - BitVec.ofNat 64 (8 * 4) = sp - 56 by bv_omega, show n - 3 - 4 = n - 7 by omega]
    rw [show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
    iframe HW
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    rw [show sp - 48 + 8 = sp - 40 by bv_omega]
    iapply slots_succ.2
    isplitl [S1]
    · iexists _; iexact S1
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
    iapply slots_succ.2
    isplitl [S2]
    · iexists _; iexact S2
    iapply slots_zero
  -- third emit: ecx; esi; push $0; edx; r9d; r8d; push $0xb; rdi; call
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 3 - 2 = n - 6 + 1 by omega]
  ihave ⟨⟨%w2, Q2⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%c1, U1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%c2, U2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 24 - BitVec.ofNat 64 (8 * 2) = sp - 24 - 8 - 8 by bv_omega,
    show sp - 24 - 8 - 8 + 8 = sp - 24 - 8 by bv_omega]
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24 - 8) c2]
  xstep Hc with U2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h44g] | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24 - 8 - 8) c1]
  xstep Hc with U1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (first | rw [h44g] | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 24 - 8 - 8 - 8) w2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40e611#64 := ⟨_, rfl⟩
  xstep Hc with Q2 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h44g] | rw [h44] | (xreg; rw [h44]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f3 .GPR)[4]! = sp - 24 - 8 - 8 - 8 := by xreg; rw [h44g]
  have hce : XGC e f3 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3'⟩
  have hfk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f3 .GPR)[i]! = Gr[i]! := by
    intro i hi h3' h5'
    have hx : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp [calleeSaved] at hi; omega
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact gk' i hi h3' h5'
  have q3 : (f3 .GPR)[3]! = e.j := by xreg; exact g3'
  have q5 : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact g5'
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (s := s2) (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 1) (opc := 0x83) (reg := 7) (rm := 11) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra3) h4d (by bv_omega)) $$ HM HP HW [U1 U2] Q2
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 24 - 8 - 8 - 8 + 8#64 = sp - 24 - 8 - 8 by bv_omega,
      show sp - 24 - 8 - 8 - 8 + 16#64 = sp - 24 - 8 by bv_omega]
    ihave U1 := ptsN_of_bytes $$ U1
    ihave U2 := ptsN_of_bytes $$ U2
    iframe U1 U2
  iintro %f4 %⟨hcfg4, hrip4, h45, hk4⟩ ⟨U1, U2⟩ HW
  try rw [h4d]
  rw [show sp - 24 - 8 - 8 - 8 + 8#64 = sp - 40 by bv_omega,
    show sp - 24 - 8 - 8 - 8 + 16#64 = sp - 32 by bv_omega,
    show sp - 24 - 8 - 8 = sp - 40 by bv_omega, show n - 6 + 1 = n - 5 by omega]
  subst hra3
  ihave S4 := ptsN_of_bytes $$ S4
  ihave S5 := ptsN_of_bytes $$ S5
  have hl3 : (Jit.jexec (Jit.emit 0 1 0x83 7 false 11 0) e.i s2).2.buf.length + 160 < 2 ^ 29 := by
    have := xg_emit_len 0 1 0x83 7 false 11 0 e.i s2; omega
  subst hs2 hs1
  iapply (xgb_site (k := k) hn hcfg4 hrip4 (by rw [h45]; (try rw [h4d]); bv_omega) hsp hal hs8
    (by rw [hk4 3 (by decide)]; exact q3) (by rw [hk4 5 (by decide)]; exact q5) hk0 hk
    hl3
    (fun i hi h3' h5' => by rw [hk4 i hi]; exact hfk i hi h3' h5') hpm) $$ Hc HP HW U1 U2 S3 S4 S5 Hr Hk

theorem xgb_jexec (r k : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.guardBool r k) i s = if s.stype.getD k 0 = 3 then ((), s) else
      Jit.jexec (Jit.refine k 3) i (Jit.jexec (Jit.deoptIf (some 3)) i (xgbS4 (xgbS3 i r s))).2 := by
  simp only [Jit.guardBool, Jit.stypeAt, Jit.jexec_bind, Jit.jexec_get, Jit.jexec_pure, Int.toNat_natCast]
  by_cases h : s.stype.getD k 0 = 3
  · rw [if_pos h, if_pos (by simpa [Jit.AT_BOOL] using h)]; rfl
  · rw [if_neg h, if_neg (by simpa [Jit.AT_BOOL] using h)]; rfl

set_option maxHeartbeats 16000000 in
spec_holds guard_bool_spec := by
  obtain ⟨k, rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [xgb_jexec]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40e590#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgbCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  have hkm : (k : Int) < e.fi.fc.maxStack := hk
  ihave ⟨%ps, %ht8, Pps, Pk, Cl⟩ := xg_stype_rd (k := k) (by omega) $$ HW
  -- movslq %edx,%rax
  have e2 : gpr32 f 2 = BitVec.ofNat 32 k := by unfold gpr32; rw [hG]; rw [h2]; simp
  xstep Hc
  have hms := e.hms
  have hk32 : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := cs_sext_ofNat (by omega)
  rw [e2, hk32] at hgpr
  -- mov 0x140(%rdi),%rdx
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (first | rw [h7] | (xreg; rw [h7]))
  all_goals try pside
  -- cmpb $3,(%rdx,%rax,1)
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
  xstep Hc with Pk (v := ((BitVec.ofNat 8 (s.stype.getD k 0) : BitVec 8) : BitVec (8 * 1)))
  all_goals try (xreg; done)
  all_goals try (xreg; rw [BitVec.add_comm]; done)
  all_goals try pside
  -- je
  xstep Hc
  have c4 : (f .GPR)[4]! = sp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp]
  have ck : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  ihave HW := Cl $$ Pps Pk
  by_cases ht : s.stype.getD k 0 = 3
  · rw [if_pos ht]
    rw [ht] at hrip
    simp at hrip
    generalize hG1 : f .GPR = G1 at *
    xstep Hc with Hr (v := ra)
    all_goals try (rw [c4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, c4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), ck i hi]
    iapply Hk $$ %f %hret [HW] Hr
    isplitr
    · ipureintro; trivial
    iexact HW
  · rw [if_neg ht]
    have hne : (BitVec.ofNat 8 (s.stype.getD k 0) - 3#8 == 0) = false := by
      rw [beq_eq_false_iff_ne]; bv_omega
    rw [hne] at hrip
    simp at hrip
    iapply (xgb_body (k := (k : Int)) hn hcfg hrip c4 hsp hal (hsp ▸ hn8)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6)
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          apply BitVec.eq_of_toNat_eq; simp)
      hr hk0 hk hl ck hpm) $$ Hc HP HW Hr Hk

end SafeJIT.X86.Sep
