import SafeJIT.X86.Jit.XG.LoadDoubleTail

/-! `load_double` (`src/x86_64/jit.c`): the slow path up to the `cvtsi2sd` `emit` and the proof
of `load_double_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ArchSem LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xld_tag_len (r : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.tagOf r) i s).2.buf.length ≤ s.buf.length + 21 := by
  rw [Jit.jexec_tagOf]
  have := xg_emitB_len 0 1 0x89 r false Jit.T0 0
  have := xg_emitB_len 0 1 0xc1 Jit.SH_SHR false Jit.T0 0
  simp only [Jit.tagOfB, List.length_append, List.length_cons, List.length_nil]; omega

/-- The state after `tagOf T1; cmp t0d, 0xfff9`. -/
def xldS3 (i : Jit.JIn) (s : Jit.JS) : Jit.JS :=
  let s2 := (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) i (Jit.jexec (Jit.tagOf 10) i s).2).2
  { s2 with buf := s2.buf ++ xldBs 0 }

/-- The offset of the `rel32` field of the `jne`. -/
def xldA1 (s3 : Jit.JS) : Nat := (s3.buf ++ Jit.branchFwdB (some 5)).length - 4

/-- The state after the `jne` and the `cvtsi2sd` `emit`. -/
def xldS5 (i : Jit.JIn) (x : Nat) (s3 : Jit.JS) : Jit.JS :=
  (Jit.jexec (Jit.emit 0xf2 0 0xf2a x false 10 0) i { s3 with buf := s3.buf ++ Jit.branchFwdB (some 5) }).2

theorem xld_put32 (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.put32 (BitVec.ofInt 32 0xFFF9)) i s = ((), { s with buf := s.buf ++ xldBs 0 }) := by
  simp only [Jit.put32, Jit.jexec_bind, Jit.jexec_put8, List.append_assoc]
  rfl

theorem xld_jexec (x k : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.loadDouble x k) i s =
      if (Jit.jexec (Jit.loadStack 10 k) i s).2.stype.getD k 0 = 1 then
        Jit.jexec (Jit.emit 0xf2 0 0xf2a x false 10 0) i (Jit.jexec (Jit.loadStack 10 k) i s).2
      else if (Jit.jexec (Jit.loadStack 10 k) i s).2.stype.getD k 0 = 2 then
        Jit.jexec (Jit.emit 0x66 1 0xf6e x false 10 0) i (Jit.jexec (Jit.loadStack 10 k) i s).2
      else ((), xldT i x (xldS5 i x (xldS3 i (Jit.jexec (Jit.loadStack 10 k) i s).2))
        (xldA1 (xldS3 i (Jit.jexec (Jit.loadStack 10 k) i s).2))) := by
  simp only [Jit.loadDouble, Jit.stypeAt, Jit.jexec_bind, Jit.jexec_get, Jit.jexec_pure, Int.toNat_natCast, Jit.T1, Jit.T0, Jit.R10, Jit.R11, Jit.CC_NE,
    Jit.CC_AE, Jit.CVTSI2SD32, Jit.MOVQ_XR]
  generalize (Jit.jexec (Jit.loadStack 10 k) i s).2 = s0
  by_cases h1 : s0.stype.getD k 0 = 1
  · rw [if_pos h1, if_pos (by simpa [Jit.AT_INT] using h1)]
  rw [if_neg h1, if_neg (by simpa [Jit.AT_INT] using h1)]
  by_cases h2 : s0.stype.getD k 0 = 2
  · rw [if_pos h2, if_pos (by simpa [Jit.AT_DOUBLE] using h2)]
  rw [if_neg h2, if_neg (by simpa [Jit.AT_DOUBLE] using h2)]
  simp only [Jit.ALUI, Jit.ALU_CMP, Jit.TAG_INT]
  try delta Jit.TAG_INT
  rw [if_neg (show ¬(-128 ≤ (65529 : Int) ∧ (65529 : Int) < 128) by decide)]
  simp only [Jit.jexec_bind, xld_put32]
  rw [Jit.jexec_branchFwdB]
  simp only [Jit.CVTSI2SD32, Jit.MOVQ_XR, Jit.jumpFwd, Jit.jexec_bind]
  rw [Jit.jexec_branchFwdB]
  simp only [Jit.patchHere, Jit.patchTo, Jit.len, Jit.jexec_bind, Jit.jexec_map_get,
    xld_jexec_modify, Jit.jexec_get, Jit.jexec_pure]
  rfl

variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]
variable [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds branch_fwd_spec.Stmt]
variable [SafeJIT.Holds tag_of_spec.Stmt]

set_option maxHeartbeats 32000000 in
/-- The slow path from `0x40f2f9`: `tag_of`, `emit` (`cmp`), the `put32` loop, `branch_fwd`, the
`cvtsi2sd` `emit`, then `xld_mid1`. -/
theorem xld_slow {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {x : Nat}
    (hn : 42 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40f2f9#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 x) (hx : x < 16) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hl : s.buf.length + 300 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40f2c0#64 xldCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗ xldFr Gr sp -∗
      bytesQ sp dq pm (qword ra) -∗
      retK E Φ sp ra dq pm Gr (fun f' => iprop(⌜noRes () f'⌝ ∗
        xgW e n sp (xldT e.i x (xldS5 e.i x (xldS3 e.i s)) (xldA1 (xldS3 e.i s))))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  -- mov $0xa,%esi; mov %rbx,%rdi; xor %r12d,%r12d; mov $0xfff9,%r14d; call tag_of
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f30f#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]
  have hce : XGC e f &tag_of#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have f5 : (f .GPR)[5]! = BitVec.ofNat 64 x := by xreg; exact h5
  have f12 : (f .GPR)[12]! = 0#64 := by xreg <;> rfl
  have f14 : (f .GPR)[14]! = 0xfff9#64 := by xreg <;> rfl
  have f15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact h15
  ihave HS := tag_of_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (r := 10)
    hce (by omega) (by xreg <;> rfl) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 x := by rw [hk2 5 (by decide)]; exact f5
  have g12 : (f2 .GPR)[12]! = 0#64 := by rw [hk2 12 (by decide)]; exact f12
  have g14 : (f2 .GPR)[14]! = 0xfff9#64 := by rw [hk2 14 (by decide)]; exact f14
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; exact f15
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d f3 f5 f12 f14 f15
  subst hra1
  have hl1 : (Jit.jexec (Jit.tagOf 10) e.i s).2.buf.length + 279 < 2 ^ 29 := by
    have := xld_tag_len 10 e.i s; omega
  generalize hs1 : (Jit.jexec (Jit.tagOf 10) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 6 + 1 = n - 5 by omega]
  -- push $0; xor %r9d,%r9d; mov $7,%r8d; push $0xb; mov $0x81,%ecx; xor %edx,%edx; xor %esi,%esi;
  -- mov %rbx,%rdi; call emit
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
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f32d#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (simp only [h42])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 x := by xreg; exact g5
  have q12 : (f2 .GPR)[12]! = 0#64 := by xreg; exact g12
  have q14 : (f2 .GPR)[14]! = 0xfff9#64 := by xreg; exact g14
  have q15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s1) (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 0) (opc := 0x81) (reg := 7) (rm := 11) (mem := false) (disp := 0) hce (by omega)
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
  rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 56 by bv_omega,
    show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 48 by bv_omega, show sp - 40 - 8 - 8 = sp - 56 by bv_omega,
    show n - 8 + 1 = n - 7 by omega]
  have u3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; exact q3
  have u5 : (f3 .GPR)[5]! = BitVec.ofNat 64 x := by rw [hk3 5 (by decide)]; exact q5
  have u12 : (f3 .GPR)[12]! = 0#64 := by rw [hk3 12 (by decide)]; exact q12
  have u14 : (f3 .GPR)[14]! = 0xfff9#64 := by rw [hk3 14 (by decide)]; exact q14
  have u15 : (f3 .GPR)[15]! = Gr[15]! := by rw [hk3 15 (by decide)]; exact q15
  replace h43 : (f3 .GPR)[4]! = sp - 56 := by rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d M q3 q5 q12 q14 q15 g3 g5 g12 g14 g15 h42
  subst hra2
  have hl2 : (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) e.i s1).2.buf.length + 269 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x81 7 false 11 0 e.i s1; omega
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  -- pop %r9; pop %r10
  rw [ptsN_eq_bytes 8 (sp - 56) 11#64]
  xstep Hc with T1 (v := 11#64)
  all_goals try (rw [h43])
  all_goals try mside
  have a1 : sp - 56 + 8 = sp - 48 := by bv_omega
  have a1' : sp - 56 + 8#64 = sp - 48 := a1
  rw [ptsN_eq_bytes 8 (sp - 48) 0#64]
  xstep Hc with T2 (v := 0#64)
  all_goals try (first | simp only [h43, a1, a1'] | (xreg; simp only [h43, a1, a1']))
  all_goals try mside
  ihave T1 := ptsN_of_bytes $$ T1
  ihave T2 := ptsN_of_bytes $$ T2
  have hL : xldL (sp - 40) e.j (BitVec.ofNat 64 x) Gr[15]! 0 f3 := by
    refine ⟨hcfg, by rw [hrip]; rfl, ?_, by xreg; exact u3, by xreg; exact u5, by xreg; exact u15,
      by xreg; rw [u12]; try rfl, by xreg; exact u14⟩
    xreg; simp only [h43, a1, a1']; bv_omega
  ihave HW := (xgW_pop (e := e) (n := n - 5) (sp := sp - 40) (s := s2) 2 (by omega) (by bv_omega)) $$ [T1 T2 HW]
  · rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 56 by bv_omega, show n - 5 - 2 = n - 7 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [a1]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    rw [show sp - 48 + 8 = sp - 40 by bv_omega]
    iapply slots_zero
  clear hcfg hrip hgpr
  iapply (xld_loop (e := e) (Φ := Φ) (E := E) (m := n - 5) (by omega) 4 0 s2 f3 rfl hL (by omega)) $$ Hc HP HW
  iintro %f4 %hL4 HW
  obtain ⟨hcfg4, hrip4, h44, h34, h54, h154, -, -⟩ := hL4
  rw [if_neg (by decide)] at hrip4
  have hS : xldS3 e.i s = { s2 with buf := s2.buf ++ xldBs 0 } := by
    unfold xldS3; rw [hs1, hs2]
  rw [hS]
  have hl3 : ({ s2 with buf := s2.buf ++ xldBs 0 } : Jit.JS).buf.length + 265 < 2 ^ 29 := by
    simp [xldBs]; omega
  generalize hs3 : ({ s2 with buf := s2.buf ++ xldBs 0 } : Jit.JS) = s3 at *
  clear hS hs1 hs2 hl1 hl2 u3 u5 u12 u14 u15 h43 a1 a1'
  generalize hG4 : f4 .GPR = G4 at *
  -- mov $5,%esi; mov %rbx,%rdi; call branch_fwd
  xstep Hc
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w2, Q2⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w2]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40f36c#64 := ⟨_, rfl⟩
  xstep Hc with Q2 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f4 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h44]
  have hce : XGC e f4 &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h34⟩
  have p3 : (f4 .GPR)[3]! = e.j := by xreg; exact h34
  have p5 : (f4 .GPR)[5]! = BitVec.ofNat 64 x := by xreg; exact h54
  have p15 : (f4 .GPR)[15]! = Gr[15]! := by xreg; exact h154
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f4) (s := s3)
    (cc := some 5) hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; omega) (by omega)
  iapply (xgspec_call (ra := ra3) h4d (by bv_omega)) $$ HS HP HW Q2
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, hres⟩ HW
  rw [Jit.jexec_branchFwdB] at hres ⊢
  dsimp only at hres ⊢
  have g3 : (f5 .GPR)[3]! = e.j := by rw [hk5 3 (by decide)]; exact p3
  have g5 : (f5 .GPR)[5]! = BitVec.ofNat 64 x := by rw [hk5 5 (by decide)]; exact p5
  have g15 : (f5 .GPR)[15]! = Gr[15]! := by rw [hk5 15 (by decide)]; exact p15
  replace h45 : (f5 .GPR)[4]! = sp - 40 := by rw [h45]; (try rw [h4d]); bv_omega
  clear hgpr hk5 hcfg hrip hce h4d p3 p5 p15 h34 h54 h154 h44 hcfg4 hrip4
  subst hra3
  rw [show n - 6 + 1 = n - 5 by omega]
  unfold xldS5 xldA1
  have hB : (Jit.branchFwdB (some 5)).length = 6 := by decide
  generalize hs4 : { s3 with buf := s3.buf ++ Jit.branchFwdB (some 5) } = s4 at *
  have hl4 : s4.buf.length = s3.buf.length + 6 := by subst hs4; simp [hB]
  have hb4 : s3.buf ++ Jit.branchFwdB (some 5) = s4.buf := by subst hs4; rfl
  rw [hb4] at hres ⊢
  generalize ha1 : s4.buf.length - 4 = a1 at *
  have hres' : (f5 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 a1 := hres
  clear hres
  generalize hG5 : f5 .GPR = G5 at *
  -- push $0; mov %ebp,%r8d; mov $0xf2a,%ecx; push $0xa; xor %r9d,%r9d; xor %edx,%edx;
  -- mov $0xf2,%esi; mov %rbx,%rdi; mov %eax,%r12d; call emit
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 5 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%w3, Q3⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, T1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, T2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 40 - 8 - 8 by bv_omega,
    show sp - 40 - 8 - 8 + 8 = sp - 40 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) b2]
  xstep Hc with T2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (simp only [h45])
  all_goals try mside
  have e5 : gpr32 f5 5 = BitVec.ofNat 32 x := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [g5]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (10 : BitVec 64))
  all_goals try (simp only [h45])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e0 : gpr32 f5 0 = BitVec.ofNat 32 a1 := by simp only [gpr32]; xreg; exact hres'
  xstep Hc
  rw [e0] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8 - 8) w3]
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40f38d#64 := ⟨_, rfl⟩
  xstep Hc with Q3 writes (bytesOf 8 ra4)
  all_goals try (simp only [h45])
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have h4d : (f5 .GPR)[4]! = sp - 40 - 8 - 8 - 8 := by xreg; rw [h45]
  have hce : XGC e f5 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f5 .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f5 .GPR)[5]! = BitVec.ofNat 64 x := by xreg; exact g5
  have q12 : (f5 .GPR)[12]! = BitVec.ofNat 64 a1 := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have q15 : (f5 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 8) (s := s4) (va := 10#64) (vd := 0#64)
    (pfx := 0xf2) (w := 0) (opc := 0xf2a) (reg := x) (rm := 10) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg; apply BitVec.eq_of_toNat_eq; simp) (by xreg <;> rfl)
    (by decide) (by decide)
    (by omega) (by omega) (by omega) hx (by decide) (by decide) (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra4) h4d (by bv_omega)) $$ HM HP HW [T1 T2] Q3
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 40 - 8 - 8 by bv_omega,
      show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 40 - 8 by bv_omega]
    ihave T1 := ptsN_of_bytes $$ T1
    ihave T2 := ptsN_of_bytes $$ T2
    iframe T1 T2
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 56 by bv_omega,
    show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 48 by bv_omega, show sp - 40 - 8 - 8 = sp - 56 by bv_omega,
    show n - 8 + 1 = n - 7 by omega]
  replace h46 : (f6 .GPR)[4]! = sp - 56 := by rw [h46]; (try rw [h4d]); bv_omega
  subst hra4
  have := xld_emit_ge 0xf2 0 0xf2a x false 10 0 e.i s4
  have := xg_emit_len 0xf2 0 0xf2a x false 10 0 e.i s4
  iapply (xld_mid1 hn hcfg6 hrip6 h46 hsp hal hs8 (by rw [hk6 3 (by decide)]; exact q3)
    (by rw [hk6 5 (by decide)]; exact q5) hx (by rw [hk6 12 (by decide)]; exact q12)
    (by rw [hk6 15 (by decide)]; exact q15) hpm (by omega) (by omega)) $$ Hc HP HW T1 T2 Fr Hr Hk

variable [SafeJIT.Holds load_stack_spec.Stmt]

set_option maxHeartbeats 32000000 in
spec_holds load_double_spec := by
  obtain ⟨k, rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [xld_jexec]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40f2c0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xldCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  rw [hsp] at hn8
  have hkm : (k : Int) < e.fi.fc.maxStack := hk
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
  ihave ⟨⟨%a1, S1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a3, S3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a4, S4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a5, S5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 + 8 = sp - 8 - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 + 8 = sp - 8 - 8 by bv_omega,
    show sp - 8 - 8 + 8 = sp - 8 by bv_omega,
    show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  -- push %r14
  rw [ptsN_eq_bytes 8 (sp - 8) a5]
  xstep Hc with S5 writes (bytesOf 8 Gr[14]!)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- push %r13; push %r12
  rw [ptsN_eq_bytes 8 (sp - 8 - 8) a4]
  xstep Hc with S4 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8) a3]
  xstep Hc with S3 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- movslq %edx,%r12
  have e2 : gpr32 f 2 = BitVec.ofNat 32 k := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h2]; simp
  xstep Hc
  have hk32 : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := cs_sext_ofNat (by omega)
  rw [e2, hk32] at hgpr
  -- push %rbp
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) a2]
  xstep Hc with S2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- mov %r12d,%edx; mov %esi,%ebp; mov $0xa,%esi
  have e12 : gpr32 f 12 = BitVec.ofNat 32 k := by
    unfold gpr32; xreg; apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [e12] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 x := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  -- push %rbx; mov %rdi,%rbx; call load_stack
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8 - 8) a1]
  xstep Hc with S1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8 - 8 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f2dd#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 8 - 8 - 8 - 8 - 8 - 8 := by xreg; (try rw [hsp]); (try bv_omega)
  have hcl : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 x := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg
  have c15 : (f .GPR)[15]! = Gr[15]! := by xreg
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (rd := 10)
    (k := (k : Int)) hcl (by omega) (by xreg <;> rfl)
    (by xreg; apply BitVec.eq_of_toInt_eq; simp [BitVec.toInt_ofNat] <;> omega)
    (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact c3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 x := by rw [hk2 5 (by decide)]; exact c5
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 k := by rw [hk2 12 (by decide)]; exact c12
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; exact c15
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hcl h4d c3 c5 c12 c15 e2 e6 e12 hk32
  subst hra1
  rw [show n - 6 + 1 = n - 5 by omega]
  have hl0 : (Jit.jexec (Jit.loadStack 10 k) e.i s).2.buf.length + 300 < 2 ^ 29 := by
    have := xg_loadStack_len 10 k e.i s; omega
  generalize hs0 : (Jit.jexec (Jit.loadStack 10 k) e.i s).2 = s0 at *
  generalize hG2 : f2 .GPR = G2 at *
  ihave ⟨%ps, %ht8, Pps, Pk, Cl⟩ := xg_stype_rd (k := k) (by omega) $$ HW
  -- mov 0x140(%rbx),%rax
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (first | rw [g3] | (xreg; rw [g3]))
  all_goals try pside
  -- movzbl (%rax,%r12,1),%eax
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
  xstep Hc with Pk (v := ((BitVec.ofNat 8 (s0.stype.getD k 0) : BitVec 8) : BitVec (8 * 1)))
  all_goals try (xreg; rw [g12]; done)
  all_goals try (xreg; rw [g12, BitVec.add_comm]; done)
  all_goals try (xreg; done)
  all_goals try (xreg; rw [BitVec.add_comm]; done)
  all_goals try (rw [g12])
  all_goals try pside
  -- cmp $1,%al; je
  xstep Hc
  xstep Hc
  have hax : BitVec.setWidth 8 (Vector.set! G2 0 (BitVec.setWidth 64 (BitVec.ofNat 8 (s0.stype.getD k 0))))[Functions.RAX]! =
      BitVec.ofNat 8 (s0.stype.getD k 0) := by
    simp [Functions.RAX]
  rw [hax] at hrip
  have d4 : (f2 .GPR)[4]! = sp - 40 := by xreg; exact h42
  have d3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have d5 : (f2 .GPR)[5]! = BitVec.ofNat 64 x := by xreg; exact g5
  have d15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  have hs8 : 8 * n ≤ sp.toNat := hn8
  ihave HW := Cl $$ Pps Pk
  ihave P1 := ptsN_of_bytes $$ S1
  ihave P2 := ptsN_of_bytes $$ S2
  ihave P3 := ptsN_of_bytes $$ S3
  ihave P4 := ptsN_of_bytes $$ S4
  ihave P5 := ptsN_of_bytes $$ S5
  rw [show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  ihave Fr : xldFr Gr sp $$ [P1 P2 P3 P4 P5]
  · unfold xldFr
    iframe P1 P2 P3 P4 P5
  by_cases ht1 : s0.stype.getD k 0 = 1
  · rw [if_pos ht1]
    rw [ht1] at hrip
    simp at hrip
    iapply (xld_fast (s := s0) (pfx := 0xf2) (w := 0) (opc := 0xf2a) (Or.inl ⟨hrip, rfl, rfl, rfl⟩) (by omega) hcfg
      d4 hsp hal hs8 d3 d5 hx d15 (by omega) hpm) $$ Hc HP HW Fr Hr Hk
  rw [if_neg ht1]
  have hne1 : (BitVec.ofNat 8 (s0.stype.getD k 0) - 1#8 == 0) = false := by
    rw [beq_eq_false_iff_ne]; bv_omega
  rw [hne1] at hrip
  simp at hrip
  -- cmp $2,%al; je
  xstep Hc
  xstep Hc
  rw [hax] at hrip
  have d4 : (f2 .GPR)[4]! = sp - 40 := by xreg; exact h42
  have d3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have d5 : (f2 .GPR)[5]! = BitVec.ofNat 64 x := by xreg; exact g5
  have d15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  by_cases ht2 : s0.stype.getD k 0 = 2
  · rw [if_pos ht2]
    rw [ht2] at hrip
    simp at hrip
    iapply (xld_fast (s := s0) (pfx := 0x66) (w := 1) (opc := 0xf6e) (Or.inr ⟨hrip, rfl, rfl, rfl⟩) (by omega) hcfg
      d4 hsp hal hs8 d3 d5 hx d15 (by omega) hpm) $$ Hc HP HW Fr Hr Hk
  rw [if_neg ht2]
  have hne2 : (BitVec.ofNat 8 (s0.stype.getD k 0) - 2#8 == 0) = false := by
    rw [beq_eq_false_iff_ne]; bv_omega
  rw [hne2] at hrip
  simp at hrip
  iapply (xld_slow (s := s0) (by omega) hcfg hrip d4 hsp hal hs8 d3 d5 hx d15 (by omega) hpm) $$ Hc HP HW Fr Hr Hk

end SafeJIT.X86.Sep
