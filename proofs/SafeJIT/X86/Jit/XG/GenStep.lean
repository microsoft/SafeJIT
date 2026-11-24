import SafeJIT.X86.Jit.XG.GenStepE

/-! `gen_step(j, pc)`: the prologue and `gen_step_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [SafeJIT.Holds gen_insn_spec.Stmt] [SafeJIT.Holds gen_stub_spec.Stmt]
  [SafeJIT.Holds flush_below_spec.Stmt] [SafeJIT.Holds virt_keep_spec.Stmt]
  [SafeJIT.Holds check_facts_spec.Stmt] [SafeJIT.Holds forget_all_spec.Stmt]
  [SafeJIT.Holds note_jump_spec.Stmt]

set_option maxHeartbeats 64000000 in
spec_holds gen_step_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x411360#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xgs_code) $$ HP
  ihave #Hfn := gP_fn $$ HP
  ihave %hro := xgins_fnro $$ Hfn
  have hWW : e.fi.fc.WalkWF := hro.2.1
  obtain ⟨hop45, -, hd0⟩ := hWW pc hw hpc
  have hlen := e.hlen
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 11 (by omega) $$ HW
  rw [show sp - BitVec.ofNat 64 (8 * 11) = sp - 88 by rfl]
  have hs := slots_split (a := sp - 88) (b := sp - 48) 5 6 (by bv_omega)
  ihave ⟨Hs, Hf⟩ := hs.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, P6⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - 48 + 8 = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  ihave ⟨%x0, %y0, S0, S8, S12, S16⟩ := xgs_sl5 $$ Hs
  have hpc31 : pc < 2 ^ 31 := by omega
  -- push %r15
  rw [ptsN_eq_bytes 8 (sp - 8) w6]
  xstep Hc with P6 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact h6
  -- movslq %esi,%rdx
  xstep Hc
  -- push %r14
  rw [ptsN_eq_bytes 8 (sp - 16) w5, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- lea 0x0(,%rdx,4),%r8
  xstep Hc
  -- push %r13; push %r12; push %rbp; push %rbx
  rw [ptsN_eq_bytes 8 (sp - 24) w4, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 32) w3, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 40) w2, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  rw [ptsN_eq_bytes 8 (sp - 48) w1, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  -- mov %rdi,%rbx; sub $0x28,%rsp
  xstep Hc
  xstep Hc
  have q2 : (f .GPR)[2]! = BitVec.ofNat 64 pc := by xreg; rw [e6]; exact cs_sext_ofNat hpc31
  have q3 : (f .GPR)[3]! = e.j := by xreg; exact h7
  have q4 : (f .GPR)[4]! = sp - 88 := by xreg; bv_omega
  have q7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  have q8 : (f .GPR)[8]! = BitVec.ofNat 64 (4 * pc) := by
    xreg; rw [e6, cs_sext_ofNat hpc31]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  clear hgpr e6 hzf hsf hpf hcf hof
  generalize hG1 : f .GPR = G1 at q2 q3 q4 q7 q8
  -- mov (%rdi),%r15
  ihave ⟨Hfj, HWc⟩ := xgW_fn $$ HW
  rw [ptsN_eq_bytes 8 e.j e.fp]
  xstep Hc with Hfj (v := e.fp)
  all_goals try (rw [hG1, q7])
  all_goals try (rw [q7])
  all_goals try pside
  ihave HW := HWc $$ Hfj
  -- mov 0x18(%rdi),%rdi
  ihave ⟨H24, K24⟩ := xgs_pmp $$ HW
  rw [ptsN_eq_bytes 8 (e.j + 24#64) e.pmp]
  xstep Hc with H24 (v := e.pmp)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [q7])
  all_goals try (rw [hG1, q7])
  all_goals try (rw [q7])
  all_goals try pside
  ihave HW := K24 $$ H24
  -- mov 0x20(%r15),%rax; mov 0x40(%r15),%rcx
  have hcp := xgins_fn_codeP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hcp
  ihave #Hcp := hcp $$ Hfn
  xstep Hc with Hcp (v := e.fi.codeP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have hdp := xgs_fn_depthP (p := e.fp) (fi := e.fi)
  rw [ptsN_eq_bytes] at hdp
  ihave #Hdp := hdp $$ Hfn
  xstep Hc with Hdp (v := e.fi.depthP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  -- movzbl (%rax,%rdx,1),%eax
  ihave #Hb := xgins_code_1 (p := e.fp) (fi := e.fi) hpc $$ Hfn
  xstep Hc with Hb (v := e.fi.fc.code.getD pc 0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [q2])
  all_goals try (rw [q2])
  all_goals try pside
  -- movswl (%rcx,%rdx,2),%r14d
  have hdl : e.fi.fc.depth.length = e.fi.fc.len := hro.1.2.2.2.2.1
  ihave #Hd := (xgs_fn_dep.trans (xgs_halfs_get (a := e.fi.depthP) (pm := rwPerm) e.fi.fc.depth pc (by omega))) $$ Hfn
  have ha : e.fi.depthP + BitVec.ofNat 64 pc <<< 1#2 = e.fi.depthP + BitVec.ofNat 64 (2 * pc) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  xstep Hc with Hd (v := e.fi.fc.depth[pc])
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rw [q2, ha])
  all_goals try (rw [q2, ha])
  all_goals try pside
  ihave Hfr := xgs_mkfr (E := E) (Φ := Φ) (Q := fun f' => iprop(⌜eaxRes (Jit.jexec (Jit.genStep pc) e.i s).1.1 f'⌝ ∗
      xgW e n sp (Jit.jexec (Jit.genStep pc) e.i s).2)) $$ [P1 P2 P3 P4 P5 P6 Hr Hk]
  · iframe P1 P2 P3 P4 P5 P6 Hr Hk
  have hd1 : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.signExtend 32 e.fi.fc.depth[pc])) =
      BitVec.ofInt 32 (e.fi.fc.depthAt pc) := xgs_dep _ _ (by omega) hpc
  have k0 : (f .GPR)[0]! = BitVec.ofNat 64 (e.fi.fc.byte pc) := by
    xreg; apply BitVec.eq_of_toNat_eq; simp [FnCode.byte]
  have k2 : (f .GPR)[2]! = BitVec.ofNat 64 pc := by xreg; exact q2
  have k3 : (f .GPR)[3]! = e.j := by xreg; exact q3
  have k4 : (f .GPR)[4]! = sp - 88 := by xreg; exact q4
  have k7 : (f .GPR)[7]! = e.pmp := by xreg
  have k8 : (f .GPR)[8]! = BitVec.ofNat 64 (4 * pc) := by xreg; exact q8
  have k14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by xreg; exact hd1
  have k15 : (f .GPR)[15]! = e.fp := by xreg
  clear hgpr q2 q3 q4 q7 q8 hG1
  generalize hG2 : f .GPR = G2 at k0 k2 k3 k4 k7 k8 k14 k15
  -- mov %eax,0xc(%rsp)
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by
    unfold gpr32; rw [hG2, k0]; apply BitVec.eq_of_toNat_eq; simp [FnCode.byte]
  xstep Hc with S12 writes (bytesOf 4 (BitVec.ofNat 32 (e.fi.fc.byte pc)))
  all_goals try (rw [k4])
  all_goals try (rw [g0])
  all_goals try xgside4
  have hg : f .GPR = G2 := by rw [hgpr]
  clear hgpr
  have g0' : gpr32 f 0 = BitVec.ofNat 32 (e.fi.fc.byte pc) := by
    unfold gpr32; rw [hg, k0]; apply BitVec.eq_of_toNat_eq; simp [FnCode.byte]
  -- mov %eax,%r13d; movzbl %al,%eax
  xstep Hc
  xstep Hc
  have l0 : (f .GPR)[0]! = BitVec.ofNat 64 (e.fi.fc.byte pc) := by
    xreg; first | (rw [k0]) | (rw [hg, k0])
    apply BitVec.eq_of_toNat_eq; simp [FnCode.byte]
  have l13 : (f .GPR)[13]!.setWidth 8 = BitVec.ofNat 8 (e.fi.fc.byte pc) := by
    xreg; first | rw [g0'] | simp only [g0']
    apply BitVec.eq_of_toNat_eq; simp [FnCode.byte]
  have l2 : (f .GPR)[2]! = BitVec.ofNat 64 pc := by xreg; first | exact k2 | rw [hg, k2]
  have l3 : (f .GPR)[3]! = e.j := by xreg; first | exact k3 | rw [hg, k3]
  have l4 : (f .GPR)[4]! = sp - 88 := by xreg; first | exact k4 | rw [hg, k4]
  have l7 : (f .GPR)[7]! = e.pmp := by xreg; first | exact k7 | rw [hg, k7]
  have l8 : (f .GPR)[8]! = BitVec.ofNat 64 (4 * pc) := by xreg; first | exact k8 | rw [hg, k8]
  have l14 : (f .GPR)[14]!.setWidth 32 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by
    xreg; first | exact k14 | rw [hg, k14]
  have l15 : (f .GPR)[15]! = e.fp := by xreg; first | exact k15 | rw [hg, k15]
  clear hgpr hg
  generalize hG3 : f .GPR = G3 at l0 l2 l3 l4 l7 l8 l13 l14 l15
  -- movslq 0x4190a0(,%rax,4),%rsi
  ihave #Hob := (gP_ctx.trans (xgins_ob (pm := e.pm) hop45)) $$ HP
  xstep Hc with Hob (v := BitVec.ofNat 32 (opArgBytes (e.fi.fc.byte pc)))
  all_goals try (rw [l0, xgins_ob_addr hop45])
  all_goals try (rw [xgins_ob_addr hop45])
  all_goals try pside
  all_goals try (simpa using hdat.readable hfit e.hpm (n := 4) (off := 0) (by simp [bytesOf]))
  -- lea (%rdi,%r8,1),%rax
  xstep Hc
  have a0 : (f .GPR)[0]! = e.pmp + BitVec.ofNat 64 (4 * pc) := by xreg; rw [l7, l8]
  -- movl $-1,(%rax)
  ihave ⟨%htl, H8, Hm, K⟩ := xgs_pm $$ HW
  have hpl : pc < s.pcMap.length := by rw [htl.2.2.2.1, e.hfc]; exact hpc
  ihave ⟨Hx, Kx⟩ := xg_mset32 (k := pc) (by simp; omega) $$ Hm
  rw [ptsN_eq_bytes 4]
  iapply (wp_step_w _ (bytesOf 4 (4294967295#32)) ?hlen ?hS) $$ Hc Hx
  case hlen => rw [bytesOf_length, bytesOf_length]
  case hS =>
    intro μ os hcode hdat hfit huser
    x86_step (cycle_store_imm32_l_m0 (b := 0x00#8) (i := 4294967295#32))
    all_goals try (rw [a0])
    all_goals try (rw [l7, l8])
    all_goals try xgside4
  iintro !> Hx %f2 %hpost
  clear hcfg hrip
  obtain ⟨hcfg, hrip, hgpr2, -, -, -, -, -, -⟩ := hpost
  ihave Hx := ptsN_of_bytes $$ Hx
  ihave Hm := Kx $$ %(4294967295#32) Hx
  have hP : (s.pcMap.set pc (-1)).length = s.pcMap.length := by simp
  ihave Hm := xg_cv (P := mblock e.pmp (4 * s.pcMap.length) (xjI32 ((s.pcMap.map (BitVec.ofInt 32)).set pc
      4294967295#32)))
    (Q := mblock e.pmp (4 * (s.pcMap.set pc (-1)).length)
      (xjI32 ((s.pcMap.set pc (-1)).map (BitVec.ofInt 32))))
    (by rw [hP, List.map_set, ← xgs_m1]) $$ Hm
  ihave HW := K $$ %(s.pcMap.set pc (-1)) %hP H8 Hm
  -- lea 0x1(%rsi),%r12d
  xstep Hc
  have hab : opArgBytes (e.fi.fc.byte pc) ≤ 2 := by
    unfold opArgBytes; split
    · omega
    · split <;> omega
  have g14 : gpr32 f2 14 = BitVec.ofInt 32 (e.fi.fc.depthAt pc) := by unfold gpr32; xreg; exact l14
  -- test %r14d,%r14d; js
  xstep Hc
  xstep Hc
  split at hrip
  · rename_i hjs
    exfalso
    revert hjs hsf
    rw [g14, xgs_msb _ _ hd0]
    intro _ h; exact absurd h (by decide)
  have hd' : ¬ e.i.fc.depthAt pc < 0 := by rw [e.hfc]; omega
  ihave Hs : xgsSl (sp - 88) (BitVec.ofNat 32 (e.fi.fc.byte pc)) $$ [S0 S8 S12 S16]
  · unfold xgsSl; iframe S0 S12 S16; iexists x0; iexact S8
  iapply (xgs_pre (R := ((Jit.jexec (Jit.genStep pc) e.i s).1.1, (Jit.jexec (Jit.genStep pc) e.i s).2))
    (s := { s with pcMap := s.pcMap.set pc (-1) }) (by omega) hcfg hrip
    (by xreg; exact l4) hsp (by rw [← hsp]; exact hn8) hal hpm
    (by xreg; rw [l7, l8]) (by xreg; exact l8) (by xreg; exact l2) (by xreg; exact l3) (by xreg; exact l15)
    (by xreg; exact l13) (by xreg; exact l14)
    (by xreg; rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp [opSize]; omega)
    hd0 hw hpc (by simp; omega) (by simpa using hF) (xgs_R e pc s hd')) $$ Hc HP Hs HW Hfr

end

end SafeJIT.X86.Sep
