import SafeJIT.X86.Jit.XG.GuardArrayHead

/-! `guard_array` (`src/x86_64/jit.c`): proof of `guard_array_spec`. The first stype check, the
slow path (`tag_of`, `emit` of `cmp t0d, 0xfffc`, the inlined `put32` loop and `deopt_if`), the
two shifts (`xga_sh`), the second stype check (`xga_end`) with `xga_chk` or the epilogue. -/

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
variable [SafeJIT.Holds tag_of_spec.Stmt]

/-- The state after `tagOf r; cmp t0d, 0xfffc` (the slow path before `deopt_if`). -/
def xgaSl (i : Jit.JIn) (r : Nat) (s : Jit.JS) : Jit.JS :=
  let s2 := (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) i (Jit.jexec (Jit.tagOf r) i s).2).2
  { s2 with buf := s2.buf ++ xgaBs 0 }

set_option maxHeartbeats 32000000 in
/-- The slow path from `0x40e490`: `tag_of`, `emit` (`cmp`), the `put32` loop, `deopt_if`, then
`xga_sh`. -/
theorem xga_slow {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {r k : Nat}
    (hn : 46 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x40e490#64) (h4 : (f .GPR)[4]! = sp - 72)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h7 : (f .GPR)[7]! = e.j) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 r)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r) (h12 : (f .GPR)[12]! = BitVec.ofNat 64 k)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 k) (hr : r < 16)
    (hk : (k : Int) < e.fi.fc.maxStack) (hl : s.buf.length + 512 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40e3c0#64 xgaCode -∗ gP e Φ -∗ xgW e (n - 9) (sp - 72) s -∗
      slots (sp - 72) 3 -∗ xgiFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
      xgaRK e Φ E n sp ra dq pm Gr
        (xgaE e.i r k (xgaH e.i r (Jit.jexec (Jit.deoptIf (some 5)) e.i (xgaSl e.i r s)).2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Sc Fr Hr Hk
  generalize hG : f .GPR = G0 at *
  -- call tag_of
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40e495#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 72 - 8 := by xreg; rw [h4]
  have hce : XGC e f &tag_of#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have f5 : (f .GPR)[5]! = BitVec.ofNat 64 r := by xreg; exact h5
  have f12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact h12
  have f13 : (f .GPR)[13]! = BitVec.ofNat 64 k := by xreg; exact h13
  ihave HS := tag_of_g (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f) (s := s) (r := r)
    hce (by omega) (by xreg; exact h6) hr (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 r := by rw [hk2 5 (by decide)]; exact f5
  have g12 : (f2 .GPR)[12]! = BitVec.ofNat 64 k := by rw [hk2 12 (by decide)]; exact f12
  have g13 : (f2 .GPR)[13]! = BitVec.ofNat 64 k := by rw [hk2 13 (by decide)]; exact f13
  replace h42 : (f2 .GPR)[4]! = sp - 72 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d f3 f5 f12 f13
  subst hra1
  have hl1 : (Jit.jexec (Jit.tagOf r) e.i s).2.buf.length + 490 < 2 ^ 29 := by
    have := xgi_tag_len r e.i s; omega
  generalize hs1 : (Jit.jexec (Jit.tagOf r) e.i s).2 = s1 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [show n - 10 + 1 = n - 9 by omega]
  -- push $0; xor %r9d,%r9d; mov $7,%r8d; push $0xb; mov $0x81,%ecx; xor %edx,%edx; xor %esi,%esi;
  -- mov %rbx,%rdi; xor %r14d,%r14d; mov $0xfffc,%r15d; call emit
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
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (simp only [h42])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 72 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40e4bc#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (simp only [h42])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f2 .GPR)[4]! = sp - 72 - 8 - 8 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have q3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have q5 : (f2 .GPR)[5]! = BitVec.ofNat 64 r := by xreg; exact g5
  have q12 : (f2 .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact g12
  have q13 : (f2 .GPR)[13]! = BitVec.ofNat 64 k := by xreg; exact g13
  have q14 : (f2 .GPR)[14]! = 0#64 := by xreg <;> rfl
  have q15 : (f2 .GPR)[15]! = 0xfffc#64 := by xreg <;> rfl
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
  have u5 : (f3 .GPR)[5]! = BitVec.ofNat 64 r := by rw [hk3 5 (by decide)]; exact q5
  have u12 : (f3 .GPR)[12]! = BitVec.ofNat 64 k := by rw [hk3 12 (by decide)]; exact q12
  have u13 : (f3 .GPR)[13]! = BitVec.ofNat 64 k := by rw [hk3 13 (by decide)]; exact q13
  have u14 : (f3 .GPR)[14]! = 0#64 := by rw [hk3 14 (by decide)]; exact q14
  have u15 : (f3 .GPR)[15]! = 0xfffc#64 := by rw [hk3 15 (by decide)]; exact q15
  replace h43 : (f3 .GPR)[4]! = sp - 88 := by rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d M q3 q5 q12 q13 q14 q15 g3 g5 g12 g13 h42
  subst hra2
  have hl2 : (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) e.i s1).2.buf.length + 480 < 2 ^ 29 := by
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
  have hL : xgaL (sp - 72) e.j (BitVec.ofNat 64 r) (BitVec.ofNat 64 k) (BitVec.ofNat 64 k) 0 f3 := by
    refine ⟨hcfg, by rw [hrip]; rfl, ?_, by xreg; exact u3, by xreg; exact u5, by xreg; exact u12,
      by xreg; exact u13, by xreg; exact u14, by xreg; exact u15⟩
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
  iapply (xga_loop (e := e) (Φ := Φ) (E := E) (m := n - 9) (by omega) 4 0 s2 f3 rfl hL (by omega)) $$ Hc HP HW S1
  iintro %f4 %hL4 HW S1
  obtain ⟨hcfg4, hrip4, h44, h34, h54, h124, h134, -, -⟩ := hL4
  rw [if_neg (by decide)] at hrip4
  rw [show sp - 72 + 8 = sp - 64 by bv_omega]
  ihave S12 := slots_cat (a := sp - 64) (b := sp - 56) 1 1 (by bv_omega) $$ S1 S2
  ihave Sc := slots_cat (a := sp - 72) (b := sp - 64) 1 2 (by bv_omega) $$ S0 S12
  have hS : xgaSl e.i r s = { s2 with buf := s2.buf ++ xgaBs 0 } := by
    unfold xgaSl; rw [hs1, hs2]
  rw [hS]
  have hl3 : ({ s2 with buf := s2.buf ++ xgaBs 0 } : Jit.JS).buf.length + 470 < 2 ^ 29 := by
    simp [xgaBs]; omega
  clear hS hs1 hs2 hl1 hl2
  generalize hs3 : ({ s2 with buf := s2.buf ++ xgaBs 0 } : Jit.JS) = s3 at *
  clear hgpr hcfg hrip
  -- mov $5,%esi; mov %rbx,%rdi; call deopt_if
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc
  xstep Hc
  rw [show n - 9 = n - 10 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 72 - 8) w0]
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40e4f7#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra3)
  all_goals try (first | rw [h44] | (xreg; rw [h44]))
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4d : (f4 .GPR)[4]! = sp - 72 - 8 := by xreg; rw [h44]
  have hce : XGC e f4 &deopt_if#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h34⟩
  have p3 : (f4 .GPR)[3]! = e.j := by xreg; exact h34
  have p5 : (f4 .GPR)[5]! = BitVec.ofNat 64 r := by xreg; exact h54
  have p12 : (f4 .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact h124
  have p13 : (f4 .GPR)[13]! = BitVec.ofNat 64 k := by xreg; exact h134
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n - 10) (f := f4) (s := s3)
    (cc := some 5) hce (by omega) (by xreg; rfl) (by intro c hc; cases hc; omega) (by omega)
  iapply (xgspec_call (ra := ra3) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, -⟩ HW
  subst hra3
  rw [show n - 10 + 1 = n - 9 by omega]
  have hl4 := vsarith_deopt_len 5 e.i s3
  generalize hG5 : f5 .GPR = G5 at *
  -- jmp 0x40e3eb
  xstep Hc
  iapply (xga_sh (s := (Jit.jexec (Jit.deoptIf (some 5)) e.i s3).2) (r := r) (k := k) hn hcfg hrip
    (by rw [hgpr, h45]; (try rw [h4d]); bv_omega) hsp hal hs8
    (by rw [hgpr, hk5 3 (by decide)]; exact p3) (by rw [hgpr, hk5 5 (by decide)]; exact p5)
    (by rw [hgpr, hk5 12 (by decide)]; exact p12) (by rw [hgpr, hk5 13 (by decide)]; exact p13) hr hk
    (by omega) hpm) $$ Hc HP HW Sc Fr Hr Hk

theorem xga_put32 (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.put32 (BitVec.ofInt 32 0xFFFC)) i s = ((), { s with buf := s.buf ++ xgaBs 0 }) := by
  simp only [Jit.put32, Jit.jexec_bind, Jit.jexec_put8, List.append_assoc]
  rfl

theorem xga_jexec (r k : Nat) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (Jit.guardArray r k) i s = ((), xgaE i r k (xgaH i r
      (if s.stype.getD k 0 = 4 then s else (Jit.jexec (Jit.deoptIf (some 5)) i (xgaSl i r s)).2))) := by
  simp only [Jit.guardArray, Jit.stypeAt, Jit.jexec_bind, Jit.jexec_get, Jit.jexec_pure, Int.toNat_natCast,
    Jit.SHIFTI, Jit.LOAD32, Jit.ALUI, Jit.ALU_CMP, Jit.T0, Jit.TAG_OBJ, Jit.OBJ_ARRAY,
    Jit.AT_ARRAY, Jit.CC_NE, Jit.AR_TYPE, Jit.SH_SHL, Jit.SH_SHR]
  rw [if_neg (show ¬(-128 ≤ (65532 : Int) ∧ (65532 : Int) < 128) by decide),
    if_pos (show (-128 ≤ (1 : Int) ∧ (1 : Int) < 128) by decide)]
  by_cases h : s.stype.getD k 0 = 4
  · rw [if_neg (by simpa using h), if_pos h]
    simp only [Jit.jexec_bind, Jit.jexec_get, Jit.jexec_pure]
    unfold xgaE
    split <;> rename_i h1 <;> split <;> rename_i h2 <;> first | rfl | exact absurd h2 h1 | exact absurd h1 h2
  · rw [if_pos (by simpa using h), if_neg h]
    simp only [Jit.jexec_bind, Jit.jexec_get, Jit.jexec_pure, xga_put32]
    unfold xgaE
    split <;> rename_i h1 <;> split <;> rename_i h2 <;> first | rfl | exact absurd h2 h1 | exact absurd h1 h2

set_option maxHeartbeats 32000000 in
spec_holds guard_array_spec := by
  obtain ⟨k, rfl⟩ : ∃ k' : Nat, k = k' := ⟨k.toNat, by omega⟩
  unfold XGSpec XGSpecR
  rw [xga_jexec]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40e3c0#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgaCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  rw [hsp] at hn8
  have hkm : (k : Int) < e.fi.fc.maxStack := hk
  have hms := e.hms
  ihave ⟨Hf, HW⟩ := xgW_push 9 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 9) = sp - 72 from rfl]
  ihave ⟨Sc, Hf⟩ := (slots_split (b := sp - 8 - 8 - 8 - 8 - 8 - 8) 3 6 (by bv_omega)).1 $$ Hf
  ihave ⟨⟨%a2, S2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a3, S3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a4, S4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a5, S5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a6, S6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%a7, S7⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 - 8 + 8 = sp - 8 - 8 - 8 by bv_omega,
    show sp - 8 - 8 - 8 + 8 = sp - 8 - 8 by bv_omega,
    show sp - 8 - 8 + 8 = sp - 8 by bv_omega]
  -- push %r15; push %r14; push %r13
  rw [ptsN_eq_bytes 8 (sp - 8) a7]
  xstep Hc with S7 writes (bytesOf 8 Gr[15]!)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8) a6]
  xstep Hc with S6 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8) a5]
  xstep Hc with S5 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- movslq %edx,%r13
  have e2 : gpr32 f 2 = BitVec.ofNat 32 k := by
    unfold gpr32; xreg; rw [h2]; simp
  xstep Hc
  have hk32 : BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := cs_sext_ofNat (by omega)
  rw [e2, hk32] at hgpr
  -- push %r12; mov %r13,%r12; push %rbp
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) a4]
  xstep Hc with S4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8 - 8) a3]
  xstep Hc with S3 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  -- mov %esi,%ebp
  have e6 : gpr32 f 6 = BitVec.ofNat 32 r := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  -- push %rbx; mov %rdi,%rbx; sub $0x18,%rsp
  rw [ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8 - 8 - 8) a2]
  xstep Hc with S2 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; simp only [hsp]; done)
  all_goals try (xreg; done)
  all_goals try (simp only [hsp])
  all_goals try mside
  xstep Hc
  xstep Hc
  have c4 : (f .GPR)[4]! = sp - 72 := by xreg; rw [hsp]; bv_omega
  have c3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have c7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have c5 : (f .GPR)[5]! = BitVec.ofNat 64 r := by
    xreg; apply BitVec.eq_of_toNat_eq; simp; omega
  have c6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r := by xreg; exact h6
  have c12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg
  have c13 : (f .GPR)[13]! = BitVec.ofNat 64 k := by xreg
  clear e2 e6 hk32
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨%ps, %ht8, Pps, Pk, Cl⟩ := xg_stype_rd (k := k) (by omega) $$ HW
  -- mov 0x140(%rdi),%rax
  rw [ptsN_eq_bytes 8 (e.j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (first | rw [c7] | (xreg; rw [c7]))
  all_goals try pside
  -- cmpb $4,(%rax,%r13,1)
  rw [ptsN_eq_bytes 1 (ps + BitVec.ofNat 64 k) _]
  xstep Hc with Pk (v := ((BitVec.ofNat 8 (s.stype.getD k 0) : BitVec 8) : BitVec (8 * 1)))
  all_goals try (xreg; rw [c13]; done)
  all_goals try (xreg; rw [c13, BitVec.add_comm]; done)
  all_goals try (xreg; done)
  all_goals try (xreg; rw [BitVec.add_comm]; done)
  all_goals try (rw [c13])
  all_goals try pside
  -- jne
  xstep Hc
  have d4 : (f .GPR)[4]! = sp - 72 := by xreg; exact c4
  have d3 : (f .GPR)[3]! = e.j := by xreg; exact c3
  have d7 : (f .GPR)[7]! = e.j := by xreg; exact c7
  have d5 : (f .GPR)[5]! = BitVec.ofNat 64 r := by xreg; exact c5
  have d6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 r := by xreg; exact c6
  have d12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by xreg; exact c12
  have d13 : (f .GPR)[13]! = BitVec.ofNat 64 k := by xreg; exact c13
  ihave HW := Cl $$ Pps Pk
  ihave P2 := ptsN_of_bytes $$ S2
  ihave P3 := ptsN_of_bytes $$ S3
  ihave P4 := ptsN_of_bytes $$ S4
  ihave P5 := ptsN_of_bytes $$ S5
  ihave P6 := ptsN_of_bytes $$ S6
  ihave P7 := ptsN_of_bytes $$ S7
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  have hs8 : 8 * n ≤ sp.toNat := hn8
  by_cases ht : s.stype.getD k 0 = 4
  · rw [if_pos ht]
    rw [ht] at hrip
    simp at hrip
    iapply (xga_sh (s := s) hn hcfg hrip d4 hsp hal hs8 d3 d5 d12 d13 hr hkm (by omega) hpm)
      $$ Hc HP HW Sc [P2 P3 P4 P5 P6 P7] Hr Hk
    isplitl [P2]
    · iexact P2
    isplitl [P3]
    · iexact P3
    isplitl [P4]
    · iexact P4
    isplitl [P5]
    · iexact P5
    isplitl [P6]
    · iexact P6
    iexact P7
  · rw [if_neg ht]
    have hne : (BitVec.ofNat 8 (s.stype.getD k 0) - 4#8 == 0) = false := by
      rw [beq_eq_false_iff_ne]; bv_omega
    rw [hne] at hrip
    simp at hrip
    iapply (xga_slow (s := s) hn hcfg hrip d4 hsp hal hs8 d3 d7 d5 d6 d12 d13 hr hkm hl hpm)
      $$ Hc HP HW Sc [P2 P3 P4 P5 P6 P7] Hr Hk
    isplitl [P2]
    · iexact P2
    isplitl [P3]
    · iexact P3
    isplitl [P4]
    · iexact P4
    isplitl [P5]
    · iexact P5
    isplitl [P6]
    · iexact P6
    iexact P7

end SafeJIT.X86.Sep
