import SafeJIT.X86.Jit.XG.UnopDblTail

/-! `gen_unop_double` (`src/x86_64/jit.c`): `NEG` (`0x410180`): `MOVQ_RX RAX XMM0`, `BTC RAX 63`
(two stacked `emit`s and the inlined `put8(0x3f)`), then `xud_tail`. -/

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
  [SafeJIT.Holds canon_nan_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]

/-- The state after `MOVQ_RX RAX XMM0; BTC RAX 63`. -/
def xudNegS (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  xubP (Jit.jexec (Jit.emit 0 1 0xfba 7 false 0 0) i (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) i s).2).2
    0x3f#8

set_option maxHeartbeats 32000000 in
/-- `NEG` from `0x410180`. -/
theorem xud_neg {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k q : Int} {w : BitVec 64}
    (hn : 52 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410180#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 q)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ffc0#64 xudCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w -∗ xudFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
      xudRK e Φ E n sp ra dq pm Gr
        (Jit.jexec (Jit.storeStack Jit.RAX k Jit.AT_DOUBLE) e.i
          (Jit.jexec (Jit.canonNan Jit.RAX) e.i (xudNegS e.i s)).2).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Pd Fr Hr Hk
  unfold xudNegS
  generalize hG : f .GPR = G0 at *
  -- first emit (`MOVQ_RX`)
  rw [show n - 5 = n - 7 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%v0, Q0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%v1, Q1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%v2, Q2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega,
    show sp - 56 + 8 = sp - 48 by bv_omega]
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 48) v2, show sp - 48 = sp - 40 - 8 by bv_omega]
  xstep Hc with Q2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h4])
  all_goals try mside
  rw [h4] at hgpr
  -- xor %r9d,%r9d; xor %r8d,%r8d; mov $0xf7e,%ecx
  xstep Hc
  xstep Hc
  xstep Hc
  -- push $0
  rw [ptsN_eq_bytes 8 (sp - 56) v1, show sp - 56 = sp - 40 - 8 - 8 by bv_omega]
  xstep Hc with Q1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  -- mov $1,%edx; mov $0x66,%esi; mov %rbx,%rdi; call emit
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 64) v0, show sp - 64 = sp - 40 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4101a1#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra2)
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f .GPR)[4]! = sp - 56 - 8 := by xreg; bv_omega
  have hce : XGC e f &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s) (va := 0) (vd := 0)
    (pfx := 0x66) (w := 1) (opc := 0xf7e) (reg := 0) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 40 - 8 - 8 - 8 = sp - 56 - 8 by bv_omega,
    show sp - 40 - 8 - 8 = sp - 56 by bv_omega, show sp - 40 - 8 = sp - 48 by bv_omega]
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [Q1 Q2] Q0
  · unfold emitArgs
    rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
    ihave Q1 := ptsN_of_bytes $$ Q1
    ihave Q2 := ptsN_of_bytes $$ Q2
    iframe Q1 Q2
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Q1, Q2⟩ HW
  rw [h4d, show sp - 56 - 8 + 8#64 = sp - 56 by bv_omega, show sp - 56 - 8 + 16#64 = sp - 48 by bv_omega]
  replace h42 : (f2 .GPR)[4]! = sp - 56 := by rw [h42]; bv_omega
  have q3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have q5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 q := by rw [hk2 5 (by decide)]; xreg; exact h5
  have qk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f2 .GPR)[i]! = G0[i]! := by
    intro i hi h3' h5'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk2 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr hk2 hcfg hrip hce h4d M
  subst hra2
  generalize hs1 : (Jit.jexec (Jit.emit 0x66 1 0xf7e 0 false 0 0) e.i s).2 = s1 at *
  have hl1 : s1.buf.length ≤ s.buf.length + 10 := by
    have := xg_emit_len 0x66 1 0xf7e 0 false 0 0 e.i s; rw [← hs1]; exact this
  clear hs1
  generalize hG3 : f2 .GPR = G3 at *
  -- second emit (`BTC`): push $0; mov $1,%edx; xor %r9d,%r9d; push $0; mov $7,%r8d;
  -- mov $0xfba,%ecx; xor %esi,%esi; mov %rbx,%rdi; call emit
  rw [show n - 8 + 1 = n - 9 + 2 by omega]
  ihave ⟨Hg, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 9 + 2 - 2 = n - 10 + 1 by omega]
  ihave ⟨⟨%u0, S0⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%u1, S1⟩, Hg⟩ := slots_succ.1 $$ Hg
  ihave ⟨⟨%u2, S2⟩, -⟩ := slots_succ.1 $$ Hg
  rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show sp - 72 - 8 = sp - 80 by bv_omega,
    show sp - 72 + 8 = sp - 64 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 64) u2, show sp - 64 = sp - 56 - 8 by bv_omega]
  xstep Hc with S2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (rw [h42])
  all_goals try mside
  rw [h42] at hgpr
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72) u1, show sp - 72 = sp - 56 - 8 - 8 by bv_omega]
  xstep Hc with S1 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 80) u0, show sp - 80 = sp - 56 - 8 - 8 - 8 by bv_omega]
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x4101c2#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra4)
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have h4d : (f2 .GPR)[4]! = sp - 72 - 8 := by xreg; bv_omega
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact q3⟩
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 10) (s := s1) (va := 0) (vd := 0)
    (pfx := 0) (w := 1) (opc := 0xfba) (reg := 7) (rm := 0) (mem := false) (disp := 0) hce (by omega)
    (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl) (by xreg; rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega))
  ihave HM := M
  rw [show sp - 56 - 8 - 8 - 8 = sp - 72 - 8 by bv_omega,
    show sp - 56 - 8 - 8 = sp - 72 by bv_omega, show sp - 56 - 8 = sp - 64 by bv_omega]
  iapply (xgspecR_call (ra := ra4) h4d (by bv_omega)) $$ HM HP HW [S1 S2] S0
  · unfold emitArgs
    rw [h4d, show sp - 72 - 8 + 8#64 = sp - 72 by bv_omega, show sp - 72 - 8 + 16#64 = sp - 64 by bv_omega]
    ihave S1 := ptsN_of_bytes $$ S1
    ihave S2 := ptsN_of_bytes $$ S2
    iframe S1 S2
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨S1, S2⟩ HW
  rw [h4d, show sp - 72 - 8 + 8#64 = sp - 72 by bv_omega, show sp - 72 - 8 + 16#64 = sp - 64 by bv_omega]
  replace h44 : (f4 .GPR)[4]! = sp - 72 := by rw [h44]; bv_omega
  have t3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide)]; xreg; exact q3
  have t5 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 q := by rw [hk4 5 (by decide)]; xreg; exact q5
  have tk : ∀ i ∈ calleeSaved, i ≠ 3 → i ≠ 5 → (f4 .GPR)[i]! = G0[i]! := by
    intro i hi h3' h5'
    have hx : i ≠ 4 ∧ i ≠ 9 ∧ i ≠ 8 ∧ i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 6 ∧ i ≠ 7 := by simp [calleeSaved] at hi; omega
    rw [hk4 i hi, hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]; exact qk i hi h3' h5'
  clear hgpr hk4 hce h4d M qk q3 q5 h42
  subst hra4
  generalize hs3 : (Jit.jexec (Jit.emit 0 1 0xfba 7 false 0 0) e.i s1).2 = s3 at *
  have hl3 : s3.buf.length ≤ s1.buf.length + 10 := by
    have := xg_emit_len 0 1 0xfba 7 false 0 0 e.i s1; rw [← hs3]; exact this
  clear hs3
  rw [show n - 10 + 1 = n - 9 by omega]
  ihave HW := xgW_pop (e := e) (sp := sp - 56) (n := n - 7) (s := s3) 2 (by omega) (by bv_omega) $$ [HW S1 S2]
  · rw [show sp - 56 - BitVec.ofNat 64 (8 * 2) = sp - 72 by bv_omega, show n - 7 - 2 = n - 9 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [S1]
    · iexists _; iexact S1
    rw [show sp - 72 + 8 = sp - 64 by bv_omega]
    iapply slots_succ.2
    isplitl [S2]
    · iexists _; iexact S2
    iapply slots_zero
  ihave HW := xgW_pop (e := e) (sp := sp - 40) (n := n - 5) (s := s3) 2 (by omega) (by bv_omega) $$ [HW Q1 Q2]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [Q1]
    · iexists _; iexact Q1
    rw [show sp - 56 + 8 = sp - 48 by bv_omega]
    iapply slots_succ.2
    isplitl [Q2]
    · iexists _; iexact Q2
    iapply slots_zero
  -- the `put8(0x3f)`
  have X := xud_s (e := e) (Φ := Φ) (E := E) (n := n - 2) (s := s3) (Gr := G0) (sp := sp - 16) (k := q)
    hcfg4 hrip4 (by rw [h44]; bv_omega) t3 t5 tk (by omega) (by omega)
  rw [show n - 2 - 3 = n - 5 by omega, show sp - 16 - 24 = sp - 40 by bv_omega] at X
  iapply X $$ Hc HP HW
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, h35, -, hk5⟩, -⟩ HW
  rw [show n - 2 - 3 = n - 5 by omega, show sp - 16 - 24 = sp - 40 by bv_omega]
  rw [show sp - 16 - 24 = sp - 40 by bv_omega] at h45
  iapply (xud_tail hn hcfg5 hrip5 h45 hsp hal hs8 h35
    (by rw [hk5 12 (by decide) (by decide) (by decide)]; exact h12)
    (by rw [hk5 14 (by decide) (by decide) (by decide)]; exact h14)
    (by rw [hk5 15 (by decide) (by decide) (by decide)]; exact h15)
    hk0 hk (by simp only [xubP, List.length_append, List.length_cons, List.length_nil]; omega) hpm)
    $$ Hc HP HW Pd Fr Hr Hk

end SafeJIT.X86.Sep
