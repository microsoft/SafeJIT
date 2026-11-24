import SafeJIT.X86.Jit.XG.GuardArrayPut

/-! `guard_array` (`src/x86_64/jit.c`), from the second stype check: `emit` (`mov t0d, [r]`) and
`emit` (`cmp t0d, 1`), the `put8` site, then `xga_tail3`/`xga_grow3`; or the epilogue. -/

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
variable [SafeJIT.Holds deopt_if_spec.Stmt] [SafeJIT.Holds refine_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

/-- The two `emit`s of the second check. -/
abbrev xgaC (i : Jit.JIn) (r : Nat) (s : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.emit 0 0 0x83 7 false 11 0) i (Jit.jexec (Jit.emit 0 0 0x8b 11 true r 0) i s).2).2

set_option maxHeartbeats 32000000 in
/-- From `0x40e530`: two `emit`s, the `put8` site, `xga_tail3`/`xga_grow3`. -/
theorem xga_chk {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r k : Nat}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e530#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 r) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 k) (hr : r < 16)
    (hk : (k : Int) < e.fi.fc.maxStack) (hl : s.buf.length + 200 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗
      slots (sp - 72) 3 -∗ xgiFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
      xgaRK e Φ E n sp ra dq pm Gr
        (Jit.jexec (Jit.refine k 4) e.i (Jit.jexec (Jit.deoptIf (some 5)) e.i (xgaS1 (xgaC e.i r s))).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sc Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  -- first emit: push $0; r9d; r8d; edx; push %rbp; ecx; esi; rdi; call
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 9 - 2 = n - 12 + 1 by omega]
  ihave ⟨⟨%w1, Q1⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, T1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, T2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 72 - 8 - 8 by bv_omega,
    show sp - 72 - 8 - 8 + 8 = sp - 72 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) b2]
  xstep Hc with T2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (BitVec.ofNat 64 r))
  all_goals try (first | rw [h4, h5] | (xreg; rw [h4, h5]) | (xreg; rw [h4]) | rw [h4])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40e550#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 - 8 - 8 := by xreg; rw [h4]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 r := by xreg; exact h5
  have q12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact h12
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 12) (s := s) (va := BitVec.ofNat 64 r) (vd := 0#64)
    (pfx := 0) (w := 0) (opc := 0x8b) (reg := 11) (rm := r) (mem := true) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by apply BitVec.eq_of_toNat_eq; simp <;> omega) (by decide)
    (by decide) (by decide) (by decide) (by decide) hr (by decide) (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [T1 T2] Q1
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 72 - 8 - 8 - 8 + 8#64 = sp - 72 - 8 - 8 by bv_omega,
      show sp - 72 - 8 - 8 - 8 + 16#64 = sp - 72 - 8 by bv_omega]
    ihave T1 := ptsN_of_bytes $$ T1
    ihave T2 := ptsN_of_bytes $$ T2
    iframe T1 T2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 72 - 8 - 8 - 8 + 8#64 = sp - 88 by bv_omega,
    show sp - 72 - 8 - 8 - 8 + 16#64 = sp - 80 by bv_omega, show sp - 72 - 8 - 8 = sp - 88 by bv_omega,
    show n - 12 + 1 = n - 11 by omega]
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact q3
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 k := by rw [hk2 12 (by decide)]; exact q12
  replace h42 : (f2 .GPR)[4]! = sp - 88 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d M q3 q5 q12
  subst hra2
  have hl1 : (Jit.jexec (Jit.emit 0 0 0x8b 11 true r 0) e.i s).2.buf.length + 190 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x8b 11 true r 0 e.i s; omega
  generalize hs1 : (Jit.jexec (Jit.emit 0 0 0x8b 11 true r 0) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  -- second emit: push $0; edx; r9d; push $0xb; r8d; ecx; esi; rdi; call
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 11 - 2 = n - 14 + 1 by omega]
  ihave ⟨⟨%w2, Q2⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%c1, V1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%c2, V2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 88 - BitVec.ofNat 64 (8 * 2) = sp - 88 - 8 - 8 by bv_omega,
    show sp - 88 - 8 - 8 + 8 = sp - 88 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 88 - 8) c2]
  xstep Hc with V2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 88 - 8 - 8) c1]
  xstep Hc with V1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 88 - 8 - 8 - 8) w2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40e56e#64 := ⟨_, rfl⟩
  xstep Hc with Q2 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f2 .GPR)[4]! = sp - 88 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q12 : (f2 .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact g12
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 14) (s := s1) (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 0) (opc := 0x83) (reg := 7) (rm := 11) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra3) h4d (by bv_omega)) $$ HM HP HW [V1 V2] Q2
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 88 - 8 - 8 - 8 + 8#64 = sp - 88 - 8 - 8 by bv_omega,
      show sp - 88 - 8 - 8 - 8 + 16#64 = sp - 88 - 8 by bv_omega]
    ihave V1 := ptsN_of_bytes $$ V1
    ihave V2 := ptsN_of_bytes $$ V2
    iframe V1 V2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨V1, V2⟩ HW
  try rw [h4d]
  rw [show sp - 88 - 8 - 8 - 8 + 8#64 = sp - 104 by bv_omega,
    show sp - 88 - 8 - 8 - 8 + 16#64 = sp - 96 by bv_omega, show sp - 88 - 8 - 8 = sp - 104 by bv_omega,
    show n - 14 + 1 = n - 13 by omega]
  have u3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; exact q3
  have u12 : (f3 .GPR)[12]! = BitVec.ofNat 64 k := by rw [hk3 12 (by decide)]; exact q12
  replace h43 : (f3 .GPR)[4]! = sp - 104 := by rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d M q3 q12 g3 g12 h42
  subst hra3
  have hl2 : (Jit.jexec (Jit.emit 0 0 0x83 7 false 11 0) e.i s1).2.buf.length + 180 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x83 7 false 11 0 e.i s1; omega
  have hC : xgaC e.i r s = (Jit.jexec (Jit.emit 0 0 0x83 7 false 11 0) e.i s1).2 := by
    unfold xgaC; rw [hs1]
  rw [hC]
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x83 7 false 11 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  -- movslq 0x10(%rbx),%rdx
  ihave ⟨Hs', Hos', HB, Cl'⟩ := xg8_open (n := n - 13) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s2.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s2.buf.length)
  all_goals try (first | rw [u3] | (xreg; rw [u3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave HB := xg8_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl' $$ %s2.buf %(le_refl _) Hs' Hos' HB
  -- add $0x20,%rsp
  xstep Hc
  have h44 : (f3 .GPR)[4]! = sp - 72 := by xreg; rw [h43]; bv_omega
  ihave HW := xgW_pop (e := e) (sp := sp - 72) (n := n - 9) (s := s2) 4 (by omega) (by bv_omega)
    $$ [HW T1 T2 V1 V2]
  · rw [show sp - 72 - BitVec.ofNat 64 (8 * 4) = sp - 104 by bv_omega, show n - 9 - 4 = n - 13 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [V1]
    · iexists _; iexact V1
    rw [show sp - 104 + 8 = sp - 96 by bv_omega]
    iapply slots_succ.2
    isplitl [V2]
    · iexists _; iexact V2
    rw [show sp - 96 + 8 = sp - 88 by bv_omega]
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [show sp - 88 + 8 = sp - 80 by bv_omega]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    iapply slots_zero
  -- the `put8` site
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := n - 9) (by omega) $$ HW
  rw [show sp - 72 - 152 = sp - 224 by bv_omega]
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  have hx2 : gpr32 f3 2 = BitVec.ofNat 32 s2.buf.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  -- cmp 0x14(%rbx),%edx
  rw [ptsN_eq_bytes 4 (e.j + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (first | rw [u3] | (xreg; rw [u3]))
  all_goals try pside
  rw [hx2] at hzf
  -- je
  xstep Hc
  have hk4 : (f3 .GPR)[4]! = sp - 72 := by xreg; rw [h43]; bv_omega
  have hk3 : (f3 .GPR)[3]! = e.j := by xreg; exact u3
  have hk12 : (f3 .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact u12
  have hk2 : (f3 .GPR)[2]! = BitVec.ofNat 64 s2.buf.length := by
    xreg; exact cs_sext_ofNat (by omega)
  clear hgpr
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases hc : s2.buf.length = cap
  · subst hc
    rw [if_pos (by simp)] at hrip
    have hx : gpr32 f3 2 = BitVec.ofNat 32 s2.buf.length := by
      simp only [gpr32, hk2]; apply BitVec.eq_of_toNat_eq; simp
    -- test %edx,%edx; je
    xstep Hc
    rw [hx] at hzf
    xstep Hc
    by_cases hz : s2.buf.length = 0
    · rw [if_pos (by rw [hz]; decide)] at hrip
      -- mov $0x1000,%esi; mov $0x1000,%edx; jmp
      xstep Hc
      xstep Hc
      xstep Hc
      iapply xga_grow3 (e := e) (n := n) (s := s2) (Gr := Gr) (sp := sp) (b := b) (nc := 4096) (k := k)
        hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3) (by xreg; exact hk12)
        (by simp only [gpr32]; xreg; rfl) (by xreg <;> rfl) hk (by omega) (by omega) (by omega)
        hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc Fr Hr Hk
    · rw [if_neg (by
        have : BitVec.ofNat 32 s2.buf.length ≠ 0 := by
          intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have h' : (BitVec.ofNat 32 s2.buf.length == 0) = false := beq_eq_false_iff_ne.mpr this
        rw [h']; decide)] at hrip
      have hx2 : gpr32 f3 2 = BitVec.ofNat 32 s2.buf.length := by
        simp only [gpr32, hgpr, hk2]; apply BitVec.eq_of_toNat_eq; simp
      -- add %edx,%edx; movslq %edx,%rsi
      xstep Hc
      rw [hx2] at hgpr
      have hy : gpr32 f3 2 = BitVec.ofNat 32 (2 * s2.buf.length) := by
        simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        apply BitVec.eq_of_toNat_eq; simp <;> omega
      xstep Hc
      rw [hy] at hgpr
      iapply xga_grow3 (e := e) (n := n) (s := s2) (Gr := Gr) (sp := sp) (b := b) (nc := 2 * s2.buf.length) (k := k)
        hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3) (by xreg; exact hk12)
        (by simp only [gpr32]; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega)
        (by xreg; exact cs_sext_ofNat (by omega)) hk (by omega) (by omega) (by omega)
        hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc Fr Hr Hk
  · have hne2 : (BitVec.ofNat 32 s2.buf.length - BitVec.ofNat 32 cap == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; apply hc
      have := congrArg BitVec.toNat h; simp [BitVec.toNat_sub] at this; omega
    rw [if_neg (by rw [hne2]; decide)] at hrip
    -- mov 0x8(%rbx),%rax
    rw [ptsN_eq_bytes 8 (e.j + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hk3])
    all_goals try mside
    ihave Hpb := ptsN_of_bytes $$ Hpb
    iapply xga_tail3 (e := e) (n := n) (s := s2) (Gr := Gr) (sp := sp) (b := b) (cap := cap) (k := k)
      hn hcfg hrip (by xreg; exact hk4) hsp hal hs8 (by xreg; exact hk3) (by xreg; exact hk12)
      (by xreg) (by xreg; exact hk2) hk (by omega) hc1 (by omega)
      hpm $$ Hc HP Hs Hos Hpb Hlen Hcap Bc Cl Sc Fr Hr Hk

end SafeJIT.X86.Sep
