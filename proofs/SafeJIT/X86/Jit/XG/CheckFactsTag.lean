import SafeJIT.X86.Jit.XG.CheckFactsArr
import SafeJIT.X86.BridgeMemLea32X4

/-! `check_facts` (`src/x86_64/jit.c`): the tag check (`0x40e6f9`): `tag_of`, the `cmp` `emit`, the
`put32` loop, `deopt_if`, then the join `0x40e786` or the array check. -/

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
variable [SafeJIT.Holds deopt_if_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds tag_of_spec.Stmt] [SafeJIT.Holds refine_spec.Stmt]

theorem vsb_cft_jexec_modify (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (modify g : Jit.JM Unit) i s = ((), g s) := rfl

theorem vsb_deopt_len (c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.deoptIf (some c)) i s).2.buf.length ≤ s.buf.length + 6 := by
  by_cases h : s.guards.length = 64
  · simp [Jit.deoptIf, Jit.jexec_bind, h, Jit.fail, vsb_cft_jexec_modify]
  · simp [Jit.deoptIf, Jit.jexec_bind, h, vsb_cft_jexec_modify, Jit.branchFwd, Jit.put8, Jit.len,
      Jit.le32]

/-- The two `mov $cc,%esi; mov %rbx,%rdi; call deopt_if` of the tag check. -/
def xcfDc (A R : Addr) (cc : Nat) : Prop :=
  (A = 0x40e770#64 ∧ R = 0x40e77d#64 ∧ cc = 5) ∨ (A = 0x40e890#64 ∧ R = 0x40e89d#64 ∧ cc = 3)

set_option maxHeartbeats 16000000 in
/-- From `A`: `deopt_if cc`, returning to `R`. -/
theorem xcf_dc {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat} {A R : Addr} {cc : Nat}
    (hA : xcfDc A R cc) (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = A) (h4 : (f .GPR)[4]! = sp - 72)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl : s.buf.length + 200 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t R) (Jit.jexec (Jit.deoptIf (some cc)) e.i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sc K
  generalize hG : f .GPR = G0 at *
  rcases hA with ⟨rfl, hR, hcc⟩ | ⟨rfl, hR, hcc⟩
  all_goals
    xstep Hc
    xstep Hc
    rw [show n - 9 = n - 10 + 1 by omega]
    ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
    rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
    xstep Hc with Q0 writes (bytesOf 8 R)
    all_goals try (first | rw [h4] | (xreg; rw [h4]))
    all_goals try (subst hR; mside)
    rw [bytesOf_qword R]
    have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [h4]
    have hce : XGC e f &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
    ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f)
      (s := s) (cc := some cc) hce (by omega) (by subst hcc; xreg; rfl)
      (by intro c' hc'; simp only [Option.some.injEq] at hc'; omega) (by omega)
    iapply (xgspec_call (ra := R) h4d (by bv_omega)) $$ HS HP HW Q0
    iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
    rw [show n - 10 + 1 = n - 9 by omega]
    iapply K $$ %f2 %⟨hcfg2, hrip2, (by rw [h42]; (try rw [h4d]); bv_omega),
      (by rw [hk2 3 (by decide)]; xreg; exact h3), (by rw [hk2 12 (by decide)]; xreg; exact h12),
      (by rw [hk2 14 (by decide)]; xreg; exact h13), (by rw [hk2 5 (by decide)]; xreg; exact h5)⟩ HW Sc

set_option maxHeartbeats 64000000 in
/-- The tag check from `0x40e6f9` (`t ∈ {1, 2, 4}`), to the join `0x40e786`. -/
theorem xcf_tag {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {sp : Addr} {fv : BitVec 64} {l t : Nat} (ht : t = 1 ∨ t = 2 ∨ t = 4)
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e6f9#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h12 : (f .GPR)[12]! = fv) (h13 : (f .GPR)[14]! = BitVec.ofNat 64 l) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 t)
    (hl : s.buf.length + 1300 < 2 ^ 29) :
    ⊢ codeAt 0x40e690#64 xcfCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗ slots (sp - 72) 3 -∗
      xcfK e Φ E n sp (xcfP e sp fv l t 0x40e786#64) (xcfC e.i t s) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sc K
  generalize hG : f .GPR = G0 at *
  -- mov $0xa,%esi; mov %rbx,%rdi; xor %r15d,%r15d; call tag_of
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e709#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [h4]
  have hce : XGC e f &tag_of#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h3⟩
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have f5 : (f .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact h5
  have f12 : (f .GPR)[12]! = fv := by xreg; exact h12
  have f13 : (f .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact h13
  have f14 : (f .GPR)[15]! = 0#64 := by xreg <;> rfl
  ihave HS := tag_of_g (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f) (s := s) (r := 10)
    hce (by omega) (by xreg <;> rfl) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 t := by rw [hk2 5 (by decide)]; exact f5
  have g12 : (f2 .GPR)[12]! = fv := by rw [hk2 12 (by decide)]; exact f12
  have g13 : (f2 .GPR)[14]! = BitVec.ofNat 64 l := by rw [hk2 14 (by decide)]; exact f13
  have g14 : (f2 .GPR)[15]! = 0#64 := by rw [hk2 15 (by decide)]; exact f14
  replace h42 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d f3 f5 f12 f13 f14
  subst hra1
  have hl1 : (Jit.jexec (Jit.tagOf 10) e.i s).2.buf.length + 1270 < 2 ^ 29 := by
    have := vsb_xgi_tag_len 10 e.i s; omega
  generalize hs1 : (Jit.jexec (Jit.tagOf 10) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 10 + 1 = n - 9 by omega]
  -- push $0; cmp $4,%ebp; mov $7,%r8d; push $0xb; sete %r15b; mov $0x81,%ecx; xor %r9d,%r9d;
  -- xor %edx,%edx; xor %esi,%esi; mov %rbx,%rdi; xor %r13d,%r13d; lea 0xfff9(%r15,%r15,2),%r15d;
  -- call emit
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 9 - 2 = n - 12 + 1 by omega]
  ihave ⟨⟨%w1, Q1⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, T1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, T2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 72 - 8 - 8 by bv_omega,
    show sp - 72 - 8 - 8 + 8 = sp - 72 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) b2]
  xstep Hc with T2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (simp only [h42])
  all_goals try mside
  have c5 : gpr32 f2 5 = BitVec.ofNat 32 t := by
    simp only [gpr32]; xreg; rw [g5]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (first | simp only [h42] | (xreg; simp only [h42]))
  all_goals try mside
  have c14 : gprAt f2 15 = 0#64 := by
    simp only [gprAt]; xreg; exact g14
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40e739#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (simp only [h42])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 72 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 t := by xreg; exact g5
  have q12 : (f2 .GPR)[12]! = fv := by xreg; exact g12
  have q13 : (f2 .GPR)[14]! = BitVec.ofNat 64 l := by xreg; exact g13
  have q14' : (f2 .GPR)[15]! = BitVec.ofNat 64 (xcfV t) := by
    xreg; rw [c14, c5]; rcases ht with rfl | rfl | rfl <;> decide
  have q15 : (f2 .GPR)[13]! = 0#64 := by xreg <;> rfl
  have M := (emit_g (e := e) (Φ := Φ) (E := E) (n := n - 12) (s := s1) (va := 11#64) (vd := 0#64)
    (pfx := 0) (w := 0) (opc := 0x81) (reg := 7) (rm := 11) (mem := false) (disp := 0) hce (by omega)
    (by xreg <;> rfl) (by xreg <;> rfl) (by xreg <;> rfl)
    (by xreg <;> rfl) (by xreg <;> rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega))
  ihave HM := M
  iapply (xgspecR_call (ra := ra2) h4d (by bv_omega)) $$ HM HP HW [T1 T2] Q1
  · unfold emitArgs
    try rw [h4d]
    rw [show sp - 72 - 8 - 8 - 8 + 8#64 = sp - 72 - 8 - 8 by bv_omega,
      show sp - 72 - 8 - 8 - 8 + 16#64 = sp - 72 - 8 by bv_omega]
    ihave T1 := ptsN_of_bytes $$ T1
    ihave T2 := ptsN_of_bytes $$ T2
    iframe T1 T2
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 72 - 8 - 8 - 8 + 8#64 = sp - 88 by bv_omega,
    show sp - 72 - 8 - 8 - 8 + 16#64 = sp - 80 by bv_omega, show sp - 72 - 8 - 8 = sp - 88 by bv_omega,
    show n - 12 + 1 = n - 11 by omega]
  have u3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; exact q3
  have u5 : (f3 .GPR)[5]! = BitVec.ofNat 64 t := by rw [hk3 5 (by decide)]; exact q5
  have u12 : (f3 .GPR)[12]! = fv := by rw [hk3 12 (by decide)]; exact q12
  have u13 : (f3 .GPR)[14]! = BitVec.ofNat 64 l := by rw [hk3 14 (by decide)]; exact q13
  have u14 : (f3 .GPR)[15]! = BitVec.ofNat 64 (xcfV t) := by rw [hk3 15 (by decide)]; exact q14'
  have u15 : (f3 .GPR)[13]! = 0#64 := by rw [hk3 13 (by decide)]; exact q15
  replace h43 : (f3 .GPR)[4]! = sp - 88 := by rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d M q3 q5 q12 q13 q14' q15 g3 g5 g12 g13 g14 h42 c5 c14
  subst hra2
  have hl2 : (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) e.i s1).2.buf.length + 1250 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x81 7 false 11 0 e.i s1; omega
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) e.i s1).2 = s2 at *
  generalize hG3 : f3 .GPR = G3 at *
  -- pop %r8; pop %r9
  rw [ptsN_eq_bytes 8 (sp - 88) 11#64]
  xstep Hc with T1 (v := 11#64)
  all_goals try (rw [h43])
  all_goals try mside
  have a1 : sp - 88 + 8 = sp - 80 := by bv_omega
  have a1' : sp - 88 + 8#64 = sp - 80 := a1
  rw [ptsN_eq_bytes 8 (sp - 80) 0#64]
  xstep Hc with T2 (v := 0#64)
  all_goals try (first | simp only [h43, a1, a1'] | (xreg; simp only [h43, a1, a1']))
  all_goals try mside
  ihave T1 := ptsN_of_bytes $$ T1
  ihave T2 := ptsN_of_bytes $$ T2
  have hL : xcfL (sp - 72) e.j (BitVec.ofNat 64 t) fv (BitVec.ofNat 64 l) (xcfV t) 0 f3 := by
    refine ⟨hcfg, by rw [hrip]; rfl, ?_, by xreg; exact u3, by xreg; exact u5, by xreg; exact u12,
      by xreg; exact u13, by xreg; exact u15, by xreg; exact u14⟩
    xreg; simp only [h43, a1, a1']; bv_omega
  ihave HW := (xgW_pop (e := e) (n := n - 9) (sp := sp - 72) (s := s2) 2 (by omega) (by bv_omega)) $$ [T1 T2 HW]
  · rw [show sp - 72 - BitVec.ofNat 64 (8 * 2) = sp - 88 by bv_omega, show n - 9 - 2 = n - 11 by omega]
    iframe HW
    iapply slots_succ.2
    isplitl [T1]
    · iexists _; iexact T1
    rw [a1]
    iapply slots_succ.2
    isplitl [T2]
    · iexists _; iexact T2
    rw [show sp - 80 + 8 = sp - 72 by bv_omega]
    iapply slots_zero
  -- the `put32` loop
  ihave ⟨S0, S12⟩ := (slots_split (a := sp - 72) (b := sp - 64) 1 2 (by bv_omega)).1 $$ Sc
  ihave ⟨S1, S2⟩ := (slots_split (a := sp - 64) (b := sp - 56) 1 1 (by bv_omega)).1 $$ S12
  rw [show sp - 64 = sp - 72 + 8 by bv_omega]
  have hv : xcfV t = 0xfff9 ∨ xcfV t = 0xfffc := by unfold xcfV; split <;> simp
  iapply (xcf_loop (e := e) (Φ := Φ) (E := E) (m := n - 9) (by omega) hv 4 0 s2 f3 rfl hL (by omega))
    $$ Hc HP HW S1
  iintro %f4 %hL4 HW S1
  obtain ⟨hcfg4, hrip4, h44, h34, h54, h124, h134, -, -⟩ := hL4
  rw [if_neg (by decide)] at hrip4
  rw [show sp - 72 + 8 = sp - 64 by bv_omega]
  ihave S12 := slots_cat (a := sp - 64) (b := sp - 56) 1 1 (by bv_omega) $$ S1 S2
  ihave Sc := slots_cat (a := sp - 72) (b := sp - 64) 1 2 (by bv_omega) $$ S0 S12
  have hTe : xcfTe e.i s = s2 := by
    show (Jit.jexec _ _ (Jit.jexec _ _ _).2).2 = s2; rw [hs1, hs2]
  have hl3 : ({ s2 with buf := s2.buf ++ xcfBs (xcfV t) 0 } : Jit.JS).buf.length + 1240 < 2 ^ 29 := by
    simp [xcfBs]; omega
  clear hs1 hs2 hl1 hl2
  generalize hs3 : ({ s2 with buf := s2.buf ++ xcfBs (xcfV t) 0 } : Jit.JS) = s3 at *
  clear hgpr hcfg hrip
  generalize hG4 : f4 .GPR = G4 at *
  -- cmp $2,%ebp; je 0x40e890
  have hx : gpr32 f4 5 = BitVec.ofNat 32 t := by
    simp only [gpr32, hG4, h54]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx] at hzf
  xstep Hc
  have hl4 := vsb_deopt_len 5 e.i s3
  rcases ht with rfl | rfl | rfl
  · -- t = 1
    rw [if_neg (by decide)] at hrip
    have hC : xcfC e.i 1 s = (Jit.jexec (Jit.deoptIf (some 5)) e.i s3).2 := by
      rw [← hs3, ← hTe]; rfl
    rw [hC]
    iapply (xcf_dc (s := s3) (sp := sp) (fv := fv) (l := l) (.inl ⟨rfl, rfl, rfl⟩) hn hcfg hrip (by rw [hgpr] <;> exact h44) hal hs8
      (by rw [hgpr] <;> exact h34) (by rw [hgpr] <;> exact h124) (by rw [hgpr] <;> exact h134)
      (by rw [hgpr] <;> exact h54) (by omega)) $$ Hc HP HW Sc
    iintro %f5 %⟨hcfg5, hrip5, h45, h35, h125, h135, h55⟩ HW Sc
    generalize hG5 : f5 .GPR = G5 at *
    have hx5 : gpr32 f5 5 = BitVec.ofNat 32 1 := by
      simp only [gpr32, hG5, h55]; apply BitVec.eq_of_toNat_eq; simp
    -- cmp $4,%ebp; je 0x40e8a8
    xstep Hc
    rw [hx5] at hzf
    xstep Hc
    rw [if_neg (by decide)] at hrip
    iapply K $$ %f5 %⟨hcfg, hrip, (by rw [hgpr] <;> exact h45), (by rw [hgpr] <;> exact h35),
      (by rw [hgpr] <;> exact h125), (by rw [hgpr] <;> exact h135), (by rw [hgpr] <;> exact h55)⟩ HW Sc
  · -- t = 2
    rw [if_pos (by decide)] at hrip
    have hl5 := vsb_deopt_len 3 e.i s3
    have hC : xcfC e.i 2 s = (Jit.jexec (Jit.deoptIf (some 3)) e.i s3).2 := by
      rw [← hs3, ← hTe]; rfl
    rw [hC]
    iapply (xcf_dc (s := s3) (sp := sp) (fv := fv) (l := l) (.inr ⟨rfl, rfl, rfl⟩) hn hcfg hrip (by rw [hgpr] <;> exact h44) hal hs8
      (by rw [hgpr] <;> exact h34) (by rw [hgpr] <;> exact h124) (by rw [hgpr] <;> exact h134)
      (by rw [hgpr] <;> exact h54) (by omega)) $$ Hc HP HW Sc
    iintro %f5 %⟨hcfg5, hrip5, h45, h35, h125, h135, h55⟩ HW Sc
    generalize hG5 : f5 .GPR = G5 at *
    -- jmp 0x40e786
    xstep Hc
    iapply K $$ %f5 %⟨hcfg, hrip, (by rw [hgpr] <;> exact h45), (by rw [hgpr] <;> exact h35),
      (by rw [hgpr] <;> exact h125), (by rw [hgpr] <;> exact h135), (by rw [hgpr] <;> exact h55)⟩ HW Sc
  · -- t = 4
    rw [if_neg (by decide)] at hrip
    have hC : xcfC e.i 4 s = xcfA e.i (Jit.jexec (Jit.deoptIf (some 5)) e.i s3).2 := by
      rw [← hs3, ← hTe]; rfl
    rw [hC]
    iapply (xcf_dc (s := s3) (sp := sp) (fv := fv) (l := l) (.inl ⟨rfl, rfl, rfl⟩) hn hcfg hrip (by rw [hgpr] <;> exact h44) hal hs8
      (by rw [hgpr] <;> exact h34) (by rw [hgpr] <;> exact h124) (by rw [hgpr] <;> exact h134)
      (by rw [hgpr] <;> exact h54) (by omega)) $$ Hc HP HW Sc
    iintro %f5 %⟨hcfg5, hrip5, h45, h35, h125, h135, h55⟩ HW Sc
    generalize hG5 : f5 .GPR = G5 at *
    have hx5 : gpr32 f5 5 = BitVec.ofNat 32 4 := by
      simp only [gpr32, hG5, h55]; apply BitVec.eq_of_toNat_eq; simp
    -- cmp $4,%ebp; je 0x40e8a8
    xstep Hc
    rw [hx5] at hzf
    xstep Hc
    rw [if_pos (by decide)] at hrip
    iapply (xcf_arr (s := (Jit.jexec (Jit.deoptIf (some 5)) e.i s3).2) hn hcfg hrip
      (by rw [hgpr] <;> exact h45) hal hs8 (by rw [hgpr] <;> exact h35) (by rw [hgpr] <;> exact h125)
      (by rw [hgpr] <;> exact h135) (by rw [hgpr] <;> exact h55) (by omega)) $$ Hc HP HW Sc K

end SafeJIT.X86.Sep
