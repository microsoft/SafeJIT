import SafeJIT.X86.Jit.XG.UnopDblTail

/-! `gen_unop_double` (`src/x86_64/jit.c`): the `TONUM` slow path (`0x410000`): `load_stack`,
`tag_of`, `cmp t0d, 0xfff9` (`emit` and the inlined `put32` loop), then the epilogue and the tail
call of `deopt_if(CC_A)`. -/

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
  [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds tag_of_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]

/-- The state after `loadStack RAX k; tagOf RAX; cmp t0d, 0xfff9`. -/
def xudSlowS (i : Jit.JIn) (k : Int) (s : Jit.JS) : Jit.JS :=
  let s2 := (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) i
    (Jit.jexec (Jit.tagOf Jit.RAX) i (Jit.jexec (Jit.loadStack Jit.RAX k) i s).2).2).2
  { s2 with buf := s2.buf ++ xudlBs 0 }

set_option maxHeartbeats 32000000 in
/-- The `TONUM` slow path from `0x410000`. -/
theorem xud_slow {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {Gr : Vector (BitVec 64) 16} {sp ra : Addr} {dq : DFrac} {pm : Perm} {k : Int} {w : BitVec 64}
    (hn : 52 ≤ n) (hcfg : Cfg f) (hrip : f .RIP = 0x410000#64) (h4 : (f .GPR)[4]! = sp - 40)
    (hsp : Gr[4]! = sp) (hal : sp.toNat % 16 = 8) (hs8 : 8 * n ≤ sp.toNat) (h3 : (f .GPR)[3]! = e.j)
    (h7 : (f .GPR)[7]! = e.j) (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofInt 32 k)
    (h14 : (f .GPR)[14]! = Gr[14]!) (h15 : (f .GPR)[15]! = Gr[15]!)
    (hk0 : 0 ≤ k) (hk : k < e.fi.fc.maxStack) (hl : s.buf.length + 1024 < 2 ^ 29) (hpm : pm.r = true) :
    ⊢ codeAt 0x40ffc0#64 xudCode -∗ gP e Φ -∗ xgW e (n - 5) (sp - 40) s -∗
      ptsN (sp - 40) (.own 1) rwPerm 8 w -∗ xudFr Gr sp -∗ bytesQ sp dq pm (qword ra) -∗
      xudRK e Φ E n sp ra dq pm Gr (Jit.jexec (Jit.deoptIf (some 7)) e.i (xudSlowS e.i k s)).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HP HW Pd ⟨P3, P5, P12, P13⟩ Hr Hk
  have hms := e.hms
  generalize hG : f .GPR = G0 at *
  -- mov %r12d,%edx; xor %esi,%esi; xor %ebp,%ebp; mov $0xfff9,%r13d; call load_stack
  have e12 : gpr32 f 12 = BitVec.ofInt 32 k := by unfold gpr32; rw [hG]; exact h12
  xstep Hc
  rw [e12] at hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x410012#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h4]
  have hce : XGC e f &load_stack#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact h7⟩
  have f3 : (f .GPR)[3]! = e.j := by xreg; exact h3
  have f5 : (f .GPR)[5]! = 0#64 := by xreg <;> rfl
  have f13 : (f .GPR)[13]! = 0xfff9#64 := by xreg <;> rfl
  have f14 : (f .GPR)[14]! = Gr[14]! := by xreg; exact h14
  have f15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact h15
  ihave HS := load_stack_spec (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (rd := Jit.RAX)
    (k := k) hce (by omega) (by xreg; rfl) (by xreg; generalize BitVec.ofInt 32 k = x; bv_omega)
    (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, -⟩ HW
  have g3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; exact f3
  have g5 : (f2 .GPR)[5]! = 0#64 := by rw [hk2 5 (by decide)]; exact f5
  have g13 : (f2 .GPR)[13]! = 0xfff9#64 := by rw [hk2 13 (by decide)]; exact f13
  have g14 : (f2 .GPR)[14]! = Gr[14]! := by rw [hk2 14 (by decide)]; exact f14
  have g15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; exact f15
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; (try rw [h4d]); bv_omega
  clear hgpr hk2 hcfg hrip hce h4d f3 f5 f13 f14 f15 e12
  subst hra1
  have hl0 : (Jit.jexec (Jit.loadStack Jit.RAX k) e.i s).2.buf.length + 500 < 2 ^ 29 := by
    have := ((Jit.qgr_loadStack Jit.RAX k).h e.i s).1; omega
  generalize hs0 : (Jit.jexec (Jit.loadStack Jit.RAX k) e.i s).2 = s0 at *
  generalize hG1 : f2 .GPR = G1 at *
  rw [show n - 6 + 1 = n - 5 by omega]
  -- xor %esi,%esi; mov %rbx,%rdi; call tag_of
  xstep Hc
  xstep Hc
  rw [show n - 5 = n - 6 + 1 by omega]
  ihave ⟨⟨%w0, Q0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x41001c#64 := ⟨_, rfl⟩
  xstep Hc with Q0 writes (bytesOf 8 ra1)
  all_goals try (first | rw [h42] | (xreg; rw [h42]))
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f2 .GPR)[4]! = sp - 40 - 8 := by xreg; rw [h42]
  have hce : XGC e f2 &tag_of#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact g3⟩
  have p3 : (f2 .GPR)[3]! = e.j := by xreg; exact g3
  have p5 : (f2 .GPR)[5]! = 0#64 := by xreg; exact g5
  have p13 : (f2 .GPR)[13]! = 0xfff9#64 := by xreg; exact g13
  have p14 : (f2 .GPR)[14]! = Gr[14]! := by xreg; exact g14
  have p15 : (f2 .GPR)[15]! = Gr[15]! := by xreg; exact g15
  ihave HS := tag_of_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f2) (s := s0) (r := Jit.RAX)
    hce (by omega) (by xreg; rfl) (by decide) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW Q0
  iintro %f3 %⟨⟨hcfg3, hrip3, h43, hk3⟩, -⟩ HW
  have q3 : (f3 .GPR)[3]! = e.j := by rw [hk3 3 (by decide)]; exact p3
  have q5 : (f3 .GPR)[5]! = 0#64 := by rw [hk3 5 (by decide)]; exact p5
  have q13 : (f3 .GPR)[13]! = 0xfff9#64 := by rw [hk3 13 (by decide)]; exact p13
  have q14 : (f3 .GPR)[14]! = Gr[14]! := by rw [hk3 14 (by decide)]; exact p14
  have q15 : (f3 .GPR)[15]! = Gr[15]! := by rw [hk3 15 (by decide)]; exact p15
  replace h43 : (f3 .GPR)[4]! = sp - 40 := by rw [h43]; (try rw [h4d]); bv_omega
  clear hgpr hk3 hcfg hrip hce h4d p3 p5 p13 p14 p15 g3 g5 g13 g14 g15 h42
  subst hra1
  have hl1 : (Jit.jexec (Jit.tagOf Jit.RAX) e.i s0).2.buf.length + 470 < 2 ^ 29 := by
    have := ((Jit.qgr_tagOf Jit.RAX).h e.i s0).1; omega
  generalize hs1 : (Jit.jexec (Jit.tagOf Jit.RAX) e.i s0).2 = s1 at *
  generalize hG2 : f3 .GPR = G2 at *
  rw [show n - 6 + 1 = n - 5 by omega]
  -- push $0; xor %r9d,%r9d; mov $7,%r8d; push $0xb; mov $0x81,%ecx; xor %edx,%edx; xor %esi,%esi;
  -- mov %rbx,%rdi; call emit
  rw [show n - 5 = n - 7 + 2 by omega]
  ihave ⟨Hf, HW⟩ := xgW_push 2 (by omega) $$ HW
  rw [show n - 7 + 2 - 2 = n - 8 + 1 by omega]
  ihave ⟨⟨%w1, Q1⟩, HW⟩ := xgW_call $$ HW
  ihave ⟨⟨%b1, T1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%b2, T2⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 40 - BitVec.ofNat 64 (8 * 2) = sp - 40 - 8 - 8 by bv_omega,
    show sp - 40 - 8 - 8 + 8 = sp - 40 - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) b2]
  xstep Hc with T2 writes (bytesOf 8 (0 : BitVec 64))
  all_goals try (simp only [h43])
  all_goals try mside
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8) b1]
  xstep Hc with T1 writes (bytesOf 8 (11 : BitVec 64))
  all_goals try (simp only [h43])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (sp - 40 - 8 - 8 - 8) w1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x41003a#64 := ⟨_, rfl⟩
  xstep Hc with Q1 writes (bytesOf 8 ra2)
  all_goals try (simp only [h43])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4d : (f3 .GPR)[4]! = sp - 40 - 8 - 8 - 8 := by xreg; rw [h43]
  have hce : XGC e f3 &emit#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact q3⟩
  have r3 : (f3 .GPR)[3]! = e.j := by xreg; exact q3
  have r5 : (f3 .GPR)[5]! = 0#64 := by xreg; exact q5
  have r13 : (f3 .GPR)[13]! = 0xfff9#64 := by xreg; exact q13
  have r14 : (f3 .GPR)[14]! = Gr[14]! := by xreg; exact q14
  have r15 : (f3 .GPR)[15]! = Gr[15]! := by xreg; exact q15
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
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨T1, T2⟩ HW
  try rw [h4d]
  rw [show sp - 40 - 8 - 8 - 8 + 8#64 = sp - 56 by bv_omega,
    show sp - 40 - 8 - 8 - 8 + 16#64 = sp - 48 by bv_omega, show sp - 40 - 8 - 8 = sp - 56 by bv_omega,
    show n - 8 + 1 = n - 7 by omega]
  have u3 : (f4 .GPR)[3]! = e.j := by rw [hk4 3 (by decide)]; exact r3
  have u5 : (f4 .GPR)[5]! = 0#64 := by rw [hk4 5 (by decide)]; exact r5
  have u13 : (f4 .GPR)[13]! = 0xfff9#64 := by rw [hk4 13 (by decide)]; exact r13
  have u14 : (f4 .GPR)[14]! = Gr[14]! := by rw [hk4 14 (by decide)]; exact r14
  have u15 : (f4 .GPR)[15]! = Gr[15]! := by rw [hk4 15 (by decide)]; exact r15
  replace h44 : (f4 .GPR)[4]! = sp - 56 := by rw [h44]; (try rw [h4d]); bv_omega
  clear hgpr hk4 hcfg hrip hce h4d M r3 r5 r13 r14 r15 q3 q5 q13 q14 q15 h43
  subst hra2
  have hl2 : (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) e.i s1).2.buf.length + 450 < 2 ^ 29 := by
    have := xg_emit_len 0 0 0x81 7 false 11 0 e.i s1; omega
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) e.i s1).2 = s2 at *
  generalize hG3 : f4 .GPR = G3 at *
  -- pop %r9; pop %r10
  rw [ptsN_eq_bytes 8 (sp - 56) 11#64]
  xstep Hc with T1 (v := 11#64)
  all_goals try (rw [h44])
  all_goals try mside
  have a1 : sp - 56 + 8 = sp - 48 := by bv_omega
  have a1' : sp - 56 + 8#64 = sp - 48 := a1
  rw [ptsN_eq_bytes 8 (sp - 48) 0#64]
  xstep Hc with T2 (v := 0#64)
  all_goals try (first | simp only [h44, a1, a1'] | (xreg; simp only [h44, a1, a1']))
  all_goals try mside
  ihave T1 := ptsN_of_bytes $$ T1
  ihave T2 := ptsN_of_bytes $$ T2
  have hL : xudlL (sp - 40) e.j Gr[14]! Gr[15]! 0 f4 := by
    refine ⟨hcfg, by rw [hrip]; rfl, ?_, by xreg; exact u3, by xreg; exact u14, by xreg; exact u15,
      by xreg; (try rw [u5]); (try rfl), by xreg; exact u13⟩
    xreg; simp only [h44, a1, a1']; bv_omega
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
    iapply slots_zero
  iapply (xudl_loop (e := e) (Φ := Φ) (E := E) (m := n - 5) (by omega) 4 0 s2 f4 rfl hL (by omega)) $$ Hc HP HW
  iintro %f5 %hL5 HW
  obtain ⟨hcfg5, hrip5, h45, h35, h145, h155, -, -⟩ := hL5
  have hS : xudSlowS e.i k s = { s2 with buf := s2.buf ++ xudlBs 0 } := by
    unfold xudSlowS; rw [hs0, hs1, hs2]
  rw [hS]
  generalize hs3 : ({ s2 with buf := s2.buf ++ xudlBs 0 } : Jit.JS) = s3 at *
  have hl3 : s3.buf.length + 128 < 2 ^ 29 := by rw [← hs3]; simp [xudlBs]; omega
  clear hs3 hs2 hs1 hs0
  clear hL u3 u5 u13 u14 u15 h44 hgpr
  generalize hG5 : f5 .GPR = G5 at *
  rw [show (if 4 < 4 then 0x41003e#64 else 0x410069#64) = 0x410069#64 from rfl] at hrip5
  -- add $8,%rsp; mov %rbx,%rdi; mov $7,%esi; pop %rbx; pop %rbp; pop %r12; pop %r13; jmp deopt_if
  xstep Hc
  xstep Hc
  xstep Hc
  have r4 : (f5 .GPR)[4]! = sp - 32 := by xreg; rw [h45]; bv_omega
  have r7 : (f5 .GPR)[7]! = e.j := by xreg; exact h35
  have r6 : (f5 .GPR)[6]!.setWidth 32 = ccW (some 7) := by xreg; rfl
  have r14 : (f5 .GPR)[14]! = Gr[14]! := by xreg; exact h145
  have r15 : (f5 .GPR)[15]! = Gr[15]! := by xreg; exact h155
  clear hgpr h45 h35 h145 h155
  generalize hG6 : f5 .GPR = G6 at *
  have a1 : sp - 32 + 8 = sp - 24 := by bv_omega
  have a2 : sp - 24 + 8 = sp - 16 := by bv_omega
  have a3 : sp - 16 + 8 = sp - 8 := by bv_omega
  have a4 : sp - 8 + 8 = sp := by bv_omega
  have a1' : sp - 32 + 8#64 = sp - 24 := a1
  have a2' : sp - 24 + 8#64 = sp - 16 := a2
  have a3' : sp - 16 + 8#64 = sp - 8 := a3
  have a4' : sp - 8 + 8#64 = sp := a4
  rw [ptsN_eq_bytes 8 (sp - 32) Gr[3]!]
  xstep Hc with P3 (v := Gr[3]!)
  all_goals try (rw [r4])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 24) Gr[5]!]
  xstep Hc with P5 (v := Gr[5]!)
  all_goals try (first | simp only [r4, a1, a1'] | (xreg; simp only [r4, a1, a1']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 16) Gr[12]!]
  xstep Hc with P12 (v := Gr[12]!)
  all_goals try (first | simp only [r4, a1, a1', a2, a2'] | (xreg; simp only [r4, a1, a1', a2, a2']))
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 8) Gr[13]!]
  xstep Hc with P13 (v := Gr[13]!)
  all_goals try (first | simp only [r4, a1, a1', a2, a2', a3, a3'] |
    (xreg; simp only [r4, a1, a1', a2, a2', a3, a3']))
  all_goals try mside
  -- jmp deopt_if
  xstep Hc
  have hsp4 : (f5 .GPR)[4]! = Gr[4]! := by
    xreg; rw [hsp]; simp only [r4, a1, a1', a2, a2', a3, a3', a4, a4']
  have hcs : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = Gr[i]! := by
    intro i hi
    rw [hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    · exact r14
    · exact r15
  have hcs' : XGC e f5 &deopt_if#64 := ⟨hcfg, hrip, by rw [hsp4, hsp]; exact hal, by xreg; exact r7⟩
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave HW := xgW_pop (e := e) (sp := sp) (n := n) (s := s3) 5 (by omega) (by omega)
    $$ [HW Pd P3 P5 P12 P13]
  · rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 from rfl]
    iframe HW
    iapply slots_succ.2
    isplitl [Pd]
    · iexists _; iexact Pd
    rw [show sp - 40 + 8 = sp - 32 by bv_omega]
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
    iapply slots_zero
  have T := xgspec_tail (e := e) (Φ := Φ) (E := E) (n := n) (s := s3) (G0 := Gr)
    (m := Jit.deoptIf (some 7)) (r := noRes) (ra := ra) (dq' := dq) (pm' := pm)
    (R := fun f' => iprop(⌜noRes () f'⌝ ∗ xgW e n sp (Jit.jexec (Jit.deoptIf (some 7)) e.i s3).2))
    hsp4 hcs hpm
  rw [hsp] at T
  ihave HS := deopt_if_spec (e := e) (Φ := Φ) (E := E) (n := n) (f := f5) (s := s3) (cc := some 7)
    hcs' (by omega) (by xreg; exact r6) (by intro c hc; cases hc; omega) (by omega)
  iapply T $$ HS HP HW Hr Hk
  iintro %f' %_ HW
  isplitr
  · ipureintro; trivial
  iexact HW

end SafeJIT.X86.Sep
