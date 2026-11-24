import SafeJIT.X86.Jit.XG.UnopDblTail
import SafeJIT.X86.Jit.XG.VsArithCommon

/-! `gen_unop_double` (`src/x86_64/jit.c`): `INC`/`DEC` (`0x410095`): `LI T0 1`,
`CVTSI2SD32 XMM1 T0`, `ADDSD`/`SUBSD XMM0 XMM1` (joining at `0x4100e3`), `MOVQ_RX RAX XMM0`, then
`xud_tail`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds xrealloc_spec.Stmt]
  [SafeJIT.Holds canon_nan_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt] [SafeJIT.Holds li_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- The join at `0x4100e3` (two `emit` arguments pushed): the arithmetic `emit`, `MOVQ_RX`, then
`xud_tail`. -/
theorem xud_join {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int} {w : BitVec 64}
    {opc : Nat}
    (hn : 52 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x4100e3#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 opc)
    (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0) (h9 : (f .GPR)[9]!.setWidth 8 = 0#8)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!) (hopc : opc < 65536)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 300 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ffc0#64 xudCode -∗ gP e Φ -∗ xgW e (n - 7) (sp - 56) s -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 (1 : BitVec 64) -∗ ptsN (sp - 48) (.own 1) rwPerm 8 (0 : BitVec 64) -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w -∗ xudFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
      xudRK e Φ E n sp ra dq pm Gr
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_DOUBLE) e.i
          (Jit.jexec (Jit.canonNan Jit.RAX) e.i
            (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) e.i
              (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0) e.i s).2).2).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW A1 A2 Pd Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  -- xor %edx,%edx; mov $0xf2,%esi; mov %rbx,%rdi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show n - 7 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 56 - 8) v0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4100f2#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 56 - 8 := by xreg; rw [h4]
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s) (va := 1) (vd := 0)
    (pfx := 0xf2) (w := 0) (opc := opc) (reg := 0) (rm := 1) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; exact h1) (by xreg; exact h8) (by xreg; exact h9)
    (by decide) (by decide) (by decide) (by decide) hopc (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra1) h4d (by bv_omega)) $$ HM HP HW [A1 A2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    iframe A1 A2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨A1, A2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h42 : (f2 .GPR)[4]! = sp - 56 := by rw [h42]; bv_omega
  have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have q12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 12 (by decide)]; xreg; exact h12
  have q14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide)]; xreg; exact h14
  have q15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; xreg; exact h15
  clear hgpr hk2 hcfg hrip hce h4d M h3 h12 h14 h15 h1 h8 h9 h4
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.emit 0xf2 0 opc 0 false 1 0) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 := by
    have := xg_emit_len 0xf2 0 opc 0 false 1 0 e.i s; rw [← hs1]; exact this
  clear hs1
  generalize hG2 : f2 .GPR = G2 at *
  -- pop %rax; pop %rdx
  rw [ptsN_eq_bytes 8 (sp - 56) (1 : BitVec 64)]
  xstep Hc with A1 (v := (1 : BitVec 64))
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try mside
  have hq : G2[4]! + 8 = sp - 48 := by rw [h42]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 48) (0 : BitVec 64)]
  xstep Hc with A2 (v := (0 : BitVec 64))
  all_goals try (first | rw [hq] | (xreg; rw [hq]))
  all_goals try mside
  ihave A1 := ptsN_of_bytes $$ A1
  ihave A2 := ptsN_of_bytes $$ A2
  rw [show n - 8 + 1 = n - 7 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s1) 2 (by omega) (by bv_omega) $$ [HW A1 A2]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [A1]
    · iexists _; iexact A1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [A2]
    · iexists _; iexact A2
    iapply slots_zero
  have r4 : (f2 .GPR)[4]! = sp - 40 := by xreg; rw [hq]; bv_omega
  have r3 : (f2 .GPR)[3]! = e.j := by xreg; exact q3
  have r12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact q12
  have r14 : (f2 .GPR)[14]! = Gr[14]! := by xreg; exact q14
  have r15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact q15
  clear hgpr hq h42 q3 q12 q14 q15
  generalize hG3 : f2 .GPR = G3 at *
  -- push $0; push $0; mov $0xf7e,%ecx; mov $0x66,%esi; xor %r9d,%r9d; xor %r8d,%r8d; mov $1,%edx;
  -- mov %rbx,%rdi; call emit
  rw [show n - 5 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%u0, S0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%u1, S1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%u2, S2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 48) u2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [r4])
  all_goals try mside
  rw [r4] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 56) u1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with S1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) u0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x410115#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact r3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 0) (vd := 0)
    (pfx := 0x66) (w := 1) (opc := 0xf7e) (reg := 0) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 40 - 8 - 8 - 8 = sp - 56 - 8 by bv_omega,
    show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [S1 S2] S0
  · unfold emitArgs
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    iframe S1 S2
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨S1, S2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h44 : (f4 .GPR)[4]! = sp - 56 := by rw [h44]; bv_omega
  have t3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide)]; xreg; exact r3
  have t12 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk4 12 (by decide)]; xreg; exact r12
  have t14 : (f4 .GPR)[14]! = Gr[14]! := by rw [hk4 14 (by decide)]; xreg; exact r14
  have t15 : (f4 .GPR)[15]! = Gr[15]! := by rw [hk4 15 (by decide)]; xreg; exact r15
  clear hgpr hk4 hce h4d M r3 r12 r14 r15 r4
  subst hra2
  generalize hs3 : (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) e.i s1).2 = s3 at *
  have hl3 : s3.buf.length ≤ s1.buf.length + 10 := by
    have := xg_emit_len 0x66 1 0xf7e 0 false 0 0 e.i s1; rw [← hs3]; exact this
  clear hs3
  generalize hG4 : f4 .GPR = G4 at *
  -- pop %rcx; pop %rsi
  rw [ptsN_eq_bytes 8 (sp - 56) (0 : BitVec 64)]
  xstep Hc with S1 (v := (0 : BitVec 64))
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  have hq : G4[4]! + 8 = sp - 48 := by rw [h44]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 48) (0 : BitVec 64)]
  xstep Hc with S2 (v := (0 : BitVec 64))
  all_goals try (first | rw [hq] | (xreg; rw [hq]))
  all_goals try mside
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  rw [show n - 8 + 1 = n - 7 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s3) 2 (by omega) (by bv_omega) $$ [HW S1 S2]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [S1]
    · iexists _; iexact S1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [S2]
    · iexists _; iexact S2
    iapply slots_zero
  iapply (xud_tail hn hcfg hrip (by xreg; rw [hq]; bv_omega) hsp hal hs8 (by xreg; exact t3)
    (by xreg; exact t12) (by xreg; exact t14) (by xreg; exact t15) hk0 hk (by omega) hpm)
    $$ Hc HP HW Pd Fr Hr Hk

theorem xud_b31 (x : Nat) (hx : x < 256) :
    BitVec.ofBool (BitVec.ofNat 32 x - 31#32 == 0) = 1#1 ↔ x = 31 := by
  by_cases h : x = 31
  · subst h; decide
  · have : (BitVec.ofNat 32 x - 31#32 == 0) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro h'
      apply h; have := congrArg BitVec.toNat h'
      simp [BitVec.toNat_sub] at this; omega
    rw [this]; simp only [h, iff_false]; decide

set_option maxHeartbeats 32000000 in
/-- `INC`/`DEC` from `0x410095` (`rbp` = `op`). -/
theorem xud_incdec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int} {w : BitVec 64}
    {op : Nat}
    (hn : 52 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410095#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op) (hop : op < 256)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ffc0#64 xudCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w -∗ xudFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
      xudRK e Φ E n sp ra dq pm Gr
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_DOUBLE) e.i
          (Jit.jexec (Jit.canonNan Jit.RAX) e.i
            (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) e.i
              (Jit.jexec (Jit.emit 0xf2 0 (if op = 0x1f then 0xf58 else 0xf5c) 0 false 1 0) e.i
                (Jit.jexec (Jit.emit 0xf2 0 0xf2a 1 false 11 0) e.i
                  (Jit.jexec (Jit.LI 11 1) e.i s).2).2).2).2).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Pd Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  -- mov $1,%edx; mov $0xb,%esi; mov %rbx,%rdi; call LI
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) v0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4100a7#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]
  have hce : XGC e f &LI#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := li_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (d := 11)
    (v := 1) hce (by omega) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by omega) (by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op := by rw [hk2 5 (by decide)]; xreg; exact h5
  have q12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk2 12 (by decide)]; xreg; exact h12
  have q14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide)]; xreg; exact h14
  have q15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; xreg; exact h15
  clear hgpr hk2 hcfg hrip hce h4d h3 h5 h12 h14 h15 h4
  subst hra1
  generalize hs1 : (Jit.jexec (Jit.LI 11 1) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 14 := by
    have := vsarith_li_len 11 1 e.i s; rw [hs1] at this; omega
  clear hs1
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 6 + 1 = n - 5 by omega]
  -- push $0; mov $1,%r8d; mov %rbx,%rdi; push $0xb; xor %r9d,%r9d; mov $0xf2a,%ecx; xor %edx,%edx;
  -- mov $0xf2,%esi; call emit
  rw [show n - 5 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%u0, S0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%u1, S1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%u2, S2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 48) u2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56) u1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with S1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) u0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4100c8#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact q3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 11) (vd := 0)
    (pfx := 0xf2) (w := 0) (opc := 0xf2a) (reg := 1) (rm := 11) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 40 - 8 - 8 - 8 = sp - 56 - 8 by bv_omega,
    show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [S1 S2] S0
  · unfold emitArgs
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    iframe S1 S2
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨S1, S2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h44 : (f4 .GPR)[4]! = sp - 56 := by rw [h44]; bv_omega
  have t3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide)]; xreg; exact q3
  have t5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op := by rw [hk4 5 (by decide)]; xreg; exact q5
  have t12 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by rw [hk4 12 (by decide)]; xreg; exact q12
  have t14 : (f4 .GPR)[14]! = Gr[14]! := by rw [hk4 14 (by decide)]; xreg; exact q14
  have t15 : (f4 .GPR)[15]! = Gr[15]! := by rw [hk4 15 (by decide)]; xreg; exact q15
  clear hgpr hk4 hce h4d M q3 q5 q12 q14 q15 h42
  subst hra2
  generalize hs3 : (Jit.jexec (Jit.emit 0xf2 0 0xf2a 1 false 11 0) e.i s1).2 = s3 at *
  have hl3 : s3.buf.length ≤ s1.buf.length + 10 := by
    have := xg_emit_len 0xf2 0 0xf2a 1 false 11 0 e.i s1; rw [← hs3]; exact this
  clear hs3
  generalize hG4 : f4 .GPR = G4 at *
  -- pop %rdi; pop %r8
  rw [ptsN_eq_bytes 8 (sp - 56) (11 : BitVec 64)]
  xstep Hc with S1 (v := (11 : BitVec 64))
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try mside
  have hq : G4[4]! + 8 = sp - 48 := by rw [h44]; bv_omega
  rw [ptsN_eq_bytes 8 (sp - 48) (0 : BitVec 64)]
  xstep Hc with S2 (v := (0 : BitVec 64))
  all_goals try (first | rw [hq] | (xreg; rw [hq]))
  all_goals try mside
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  rw [show n - 8 + 1 = n - 7 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s3) 2 (by omega) (by bv_omega) $$ [HW S1 S2]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [S1]
    · iexists _; iexact S1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [S2]
    · iexists _; iexact S2
    iapply slots_zero
  have r4 : (f4 .GPR)[4]! = sp - 40 := by xreg; rw [hq]; bv_omega
  have r3 : (f4 .GPR)[3]! = e.j := by xreg; exact t3
  have e5 : gpr32 f4 5 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact t5
  have r12 : (f4 .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k := by xreg; exact t12
  have r14 : (f4 .GPR)[14]! = Gr[14]! := by xreg; exact t14
  have r15 : (f4 .GPR)[15]! = Gr[15]! := by xreg; exact t15
  clear hgpr hq h44 t3 t5 t12 t14 t15
  generalize hG5 : f4 .GPR = G5 at *
  -- cmp $0x1f,%ebp; je
  xstep Hc
  rw [e5] at hzf
  xstep Hc
  split at hrip
  · rename_i hb
    rw [xud_b31 op hop] at hb
    rw [if_pos hb]
    rw [show n - 5 = n - 7 + 2 by omega]
    ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
    ihave ⟨⟨%u1, S1⟩, Hg⟩ := slots_succ.1 $$ Hg
    ihave ⟨⟨%u2, S2⟩, -⟩ := slots_succ.1 $$ Hg
    rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 + 8 = sp - 48 by bv_omega]
    -- push $0; xor %r9d,%r9d; xor %r8d,%r8d; mov $0xf58,%ecx; push $1
    rw [ptsN_eq_bytes 8 (sp - 48) u2, show sp - 48 = sp - 40 - 8 by bv_omega]
    xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
    all_goals try (first | rw [r4] | (xreg; rw [r4]))
    all_goals try mside
    rw [r4] at hgpr
    xstep Hc
    xstep Hc
    xstep Hc
    rw [ptsN_eq_bytes 8 (sp - 56) u1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
    xstep Hc with S1 writes (bytesOf 8 (1 : BitVec 64))
    all_goals try mside
    xstep Hc
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    rw [show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
      show n - 7 + 2 - 2 = n - 7 by omega]
    iapply (xud_join (s := s3) (opc := 0xf58) hn hcfg hrip (by xreg; bv_omega) hsp hal hs8 (by xreg; exact r3)
      (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact r12) (by xreg; exact r14)
      (by xreg; exact r15) (by decide) hk0 hk (by omega) hpm) $$ Hc HP HW S1 S2 Pd Fr Hr Hk
  rename_i hb
  rw [xud_b31 op hop] at hb
  rw [if_neg hb]
  rw [show n - 5 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  ihave ⟨⟨%u1, S1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%u2, S2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 + 8 = sp - 48 by bv_omega]
  -- push $0; xor %r9d,%r9d; xor %r8d,%r8d; mov $0xf5c,%ecx; push $1
  rw [ptsN_eq_bytes 8 (sp - 48) u2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (first | rw [r4] | (xreg; rw [r4]))
  all_goals try mside
  rw [r4] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 56) u1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with S1 writes (bytesOf 8 (1 : BitVec 64))
  all_goals try mside
  ihave S1 := ptsN_of_bytes $$ S1
  ihave S2 := ptsN_of_bytes $$ S2
  rw [show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega,
    show n - 7 + 2 - 2 = n - 7 by omega]
  iapply (xud_join (s := s3) (opc := 0xf5c) hn hcfg hrip (by xreg; bv_omega) hsp hal hs8 (by xreg; exact r3)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; exact r12) (by xreg; exact r14)
    (by xreg; exact r15) (by decide) hk0 hk (by omega) hpm) $$ Hc HP HW S1 S2 Pd Fr Hr Hk

end SafeJIT.X86.Sep
