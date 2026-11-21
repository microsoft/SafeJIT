import SafeJITX86.Jit.XG.LoadDoubleEpi

/-! `load_double` (`src/x86_64/jit.c`): the slow path after the `cvtsi2sd` `emit`: `jumpFwd`
(`branch_fwd`), the first `patch_here`, `deopt_if`, the `movq` `emit` and the second
`patch_here`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `patch_here(j, a)` on `s`. -/
def xldP (s : Jit.JS) (a : Nat) : Jit.JS :=
  { s with buf := xcnPB s.buf a (Jit.relTo a s.buf.length) 4 }

theorem xld_lea (a : Nat) (_h : a + 4 < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 a + 4#64))) =
      BitVec.ofNat 32 (a + 4) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add]; simp <;> omega

theorem xld_a2 (L L3 : Nat) (h1 : 4 ≤ L) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 L3 - BitVec.ofNat 32 L)) =
    Jit.relTo (L - 4) L3 := by
  unfold Jit.relTo
  have : ((L3 : Int) - (((L - 4 : Nat) : Int) + 4)) = (L3 : Int) - (L : Int) := by omega
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

set_option maxHeartbeats 32000000 in
/-- From `0x40e095` (after the `movq` `emit`): the second `patch_here`, restore and return. -/
theorem xld_t2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s9 : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {a2 : Nat} {v1 v2 : BitVec 64}
    (hn : 42 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e095#64) (h4 : (f .GPR)[4]! = sp - 56)
    (hsp : Gr[4]! = sp) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 a2) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (ha : a2 + 4 ≤ s9.buf.length) :
    ⊢ codeAt 0x40df60#64 xldCode -∗ xgW e (n - 7) (sp - 56) s9 -∗
      ptsN (sp - 56) (.own 1) rwPerm 8 v1 -∗ ptsN (sp - 48) (.own 1) rwPerm 8 v2 -∗ xldFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (xldP s9 a2))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW T1 T2 Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xg8_open (n := n - 7) (by omega) $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xg8_open_buf $$ HB
  -- mov 0x10(%rbx),%edi
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s9.buf.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 s9.buf.length)
  all_goals try (first | rw [h3] | (xreg; rw [h3]))
  all_goals try pside
  ihave Hlen := ptsN_of_bytes $$ Hlen
  -- lea 0x4(%r13),%eax
  xstep Hc
  -- pop %rdx; pop %rcx
  rw [ptsN_eq_bytes 8 (sp - 56) v1]
  xstep Hc with T1 (v := v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  have b1 : sp - 56 + 8 = sp - 48 := by bv_omega
  have b1' : sp - 56 + 8#64 = sp - 48 := b1
  rw [ptsN_eq_bytes 8 (sp - 48) v2]
  xstep Hc with T2 (v := v2)
  all_goals try (first | simp only [h4, b1, b1'] | (xreg; simp only [h4, b1, b1']))
  all_goals try mside
  ihave T1 := ptsN_of_bytes $$ T1
  ihave T2 := ptsN_of_bytes $$ T2
  -- xor %ecx,%ecx
  xstep Hc
  -- sub %eax,%edi
  have e7 : gpr32 f 7 = BitVec.ofNat 32 s9.buf.length := by simp only [gpr32]; xreg; simp
  have e0 : gpr32 f 0 = BitVec.ofNat 32 (a2 + 4) := by
    simp only [gpr32]; xreg; rw [h13]; exact xld_lea a2 (by omega)
  xstep Hc
  rw [e7, e0] at hgpr
  -- movslq %r13d,%rax
  have e13 : gpr32 f 13 = BitVec.ofNat 32 a2 := by
    simp only [gpr32]; xreg; rw [h13]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [e13, cs_sext_ofNat (by omega)] at hgpr
  have q7 : gpr32 f 7 = Jit.relTo a2 s9.buf.length := by
    simp only [gpr32]; xreg; have := xld_a2 (a2 + 4) s9.buf.length (by omega)
    rw [show a2 + 4 - 4 = a2 by omega] at this; exact this
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 (a2 + 0) := by xreg <;> simp
  have q1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * 0) := by xreg <;> rfl
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have q4 : (f .GPR)[4]! = sp - 40 := by xreg; simp only [h4, b1, b1']; bv_omega
  have q15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact h15
  have hPL : xldPL 0x40e0a5#64 (f .GPR) (Jit.relTo a2 s9.buf.length) a2 0 f :=
    ⟨hcfg, by simpa using hrip, q1, q0, q7, fun _ _ => rfl⟩
  ihave ⟨%hle, Bc⟩ := xg8_gbuf_len $$ Bc
  have hP := xld_ploop (E := E) (Φ := Φ) (b := b) (.inr rfl) ha hle q3 4 0 f rfl hPL
  rw [show xcnPB s9.buf a2 (Jit.relTo a2 s9.buf.length) 0 = s9.buf from rfl] at hP
  iapply hP $$ Hc Hpb Bc
  iintro %f3 %⟨hcfg3, hrip3, -, -, -, hk3⟩ Hpb Bc
  have hLe : BitVec.ofNat 32 s9.buf.length = BitVec.ofNat 32
      (xcnPB s9.buf a2 (Jit.relTo a2 s9.buf.length) 4).length := by
    rw [xcnPB_length]
  rw [hLe]
  ihave HB := xg8_close_buf (by rw [xcnPB_length]; exact hc1) (by rw [xcnPB_length]; exact hc2) $$
    Hpb Hlen Hcap Bc
  ihave HW := Cl $$ %_ %(by rw [xcnPB_length]; exact Nat.le_refl _) Hs Hos HB
  ihave HW := (xgW_pop (e := e) (n := n - 5) (sp := sp - 40) 2 (by omega) (by bv_omega)) $$ [T1 T2 HW]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [b1]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    rw [show sp - 48 + 8 = sp - 40 by bv_omega]
    iapply slots_zero
  unfold xldP
  iapply (xld_epi (by omega) hcfg3 (by simp at hrip3; simp [hrip3]) (by rw [hk3 4 (by decide)]; exact q4) hsp hs8
    (by rw [hk3 15 (by decide)]; exact q15) hpm) $$ Hc HW Fr Hr Hk

theorem xld_jexec_modify (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (modify g : Jit.JM Unit) i s = ((), g s) := rfl

theorem xld_deopt_len (c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.deoptIf (some c)) i s).2.buf.length ≤ s.buf.length + 6 := by
  by_cases h : s.guards.length = 64
  · simp [Jit.deoptIf, Jit.jexec_bind, h, Jit.fail, xld_jexec_modify]
  · simp [Jit.deoptIf, Jit.jexec_bind, h, xld_jexec_modify, Jit.branchFwd, Jit.put8, Jit.len,
      Jit.le32]

theorem xld_deopt_ge (c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    s.buf.length ≤ (Jit.jexec (Jit.deoptIf (some c)) i s).2.buf.length := by
  by_cases h : s.guards.length = 64
  · simp [Jit.deoptIf, Jit.jexec_bind, h, Jit.fail, xld_jexec_modify]
  · simp [Jit.deoptIf, Jit.jexec_bind, h, xld_jexec_modify, Jit.branchFwd, Jit.put8, Jit.len,
      Jit.le32]

theorem xld_emit_ge (pfx w opc reg : Nat) (mem : Bool) (rm : Nat) (disp : Int) (i : Jit.JIn) (s : Jit.JS) :
    s.buf.length ≤ (Jit.jexec (Jit.emit pfx w opc reg mem rm disp) i s).2.buf.length := by
  rw [Jit.jexec_emit]; simp

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- From `0x40e067`: `deopt_if(j, CC_AE)`, the `movq` `emit`, then `xld_t2`. -/
theorem xld_mid2 {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {x a2 : Nat}
    (hn : 42 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e067#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 x) (hx : x < 16)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 a2) (h15 : (f .GPR)[15]! = Gr[15]!) (hpm : pm.r = true)
    (ha : a2 + 4 ≤ s.buf.length) (hl : s.buf.length + 160 < 2 ^ 29) :
    ⊢ codeAt 0x40df60#64 xldCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗ xldFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp
        (xldP (Jit.jexec (Jit.emit 0x66 1 0xf6e x false 10 0) e.i
          (Jit.jexec (Jit.deoptIf (some 3)) e.i s).2).2 a2))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  -- mov $3,%esi; mov %rbx,%rdi; call deopt_if
  xstep Hc
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e074#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]
  have hce : XGC e f &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s)
    (cc := some 3) hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact h3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 x := by rw [hk2 5 (by decide)]; xreg; exact h5
  have g13 : (f2 .GPR)[13]! = BitVec.ofNat 64 a2 := by rw [hk2 13 (by decide)]; xreg; exact h13
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; xreg; exact h15
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d
  subst hra1
  have hl1 : (Jit.jexec (Jit.deoptIf (some 3)) e.i s).2.buf.length + 16 < 2 ^ 29 := by
    have := xld_deopt_len 3 e.i s; omega
  have ha1 : a2 + 4 ≤ (Jit.jexec (Jit.deoptIf (some 3)) e.i s).2.buf.length := by
    have := xld_deopt_ge 3 e.i s; omega
  generalize hs1 : (Jit.jexec (Jit.deoptIf (some 3)) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 6 + 1 = n - 5 by omega]
  -- push $0; mov $0xf6e,%ecx; mov %rbx,%rdi; push $0xa; mov $1,%edx; xor %r9d,%r9d; mov %ebp,%r8d;
  -- mov $0x66,%esi; call emit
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
  xstep Hc with T1 writes (bytesOf 8 (10 : BitVec 64))
  all_goals try (simp only [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  have e5 : gpr32 f2 5 = BitVec.ofNat 32 x := by
    simp only [gpr32]; xreg; rw [g5]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40e095#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (simp only [h42])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q13 : (f2 .GPR)[13]! = BitVec.ofNat 64 a2 := by xreg; exact g13
  have q15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 10#64) (vd := 0#64)
    (pfx := 0x66) (w := 1) (opc := 0xf6e) (reg := x) (rm := 10) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg; apply BitVec.eq_of_toNat_eq; simp) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) hx (by decide) (by decide)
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
  rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 56 by bv_omega,
    show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 48 by bv_omega, show sp - 40 - 8 - 8 = sp - 56 by bv_omega,
    show n - 8 + 1 = n - 7 by omega]
  have u3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; exact q3
  have u13 : (f3 .GPR)[13]! = BitVec.ofNat 64 a2 := by rw [hk3 13 (by decide)]; exact q13
  have u15 : (f3 .GPR)[15]! = Gr[15]! := by rw [hk3 15 (by decide)]; exact q15
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by rw [h43]; (try rw [h4d]); bv_omega
  subst hra2
  have ha2 : a2 + 4 ≤ (Jit.jexec (Jit.emit 0x66 1 0xf6e x false 10 0) e.i s1).2.buf.length := by
    have := xld_emit_ge 0x66 1 0xf6e x false 10 0 e.i s1; omega
  iapply (xld_t2 hn hcfg3 hrip3 h43 hsp hs8 u3 u13 u15 hpm ha2) $$ Hc HW T1 T2 Fr Hr Hk

end SafeJIT.X86.Sep
