import SafeJIT.X86.Jit.XG.BinopDbl

/-! `gen_binop_double` (`src/x86_64/jit.c`): the prologue, the loads of the operands, and
`gen_binop_double_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds store_stack_spec.Stmt]
  [SafeJIT.Holds box_bool_spec.Stmt] [SafeJIT.Holds xrealloc_spec.Stmt] [SafeJIT.Holds jump_to_pc_if_spec.Stmt]
  [SafeJIT.Holds canon_nan_spec.Stmt] [SafeJIT.Holds load_double_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds gen_binop_double_spec := by
  unfold XGSpec XGSpecR
  rw [xbd_body]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x410510#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  obtain ⟨hb1, hb2⟩ := hbr
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xbdCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  rw [hsp]
  ihave ⟨Hf, HW⟩ := xgW_push 7 (by omega) $$ HW
  ihave ⟨⟨%w7, P7⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, P6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, P1⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 7) = sp - 56 by rfl, show sp - 56 + 8 = sp - 48 by bv_omega,
    show sp - 48 + 8 = sp - 40 by bv_omega, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push %r15; mov %esi,%r15d; xor %esi,%esi
  rw [ptsN_eq_bytes 8 (sp - 8) w1]
  xstep Hc with P1 writes (bytesOf 8 Gr[15]!)
  all_goals try (rw [hsp])
  all_goals try mside
  rw [hsp] at hgpr
  have e6 : gpr32 f 6 = BitVec.ofNat 32 op := by unfold gpr32; xreg; exact h6
  xstep Hc
  rw [e6] at hgpr
  xstep Hc
  -- push %r14; lea -2(%rdx),%r14d
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  rw [xbg_lea h2] at hgpr
  -- push %r13; mov %r8d,%r13d; push %r12; mov %ecx,%r12d; push %rbp; mov %edx,%ebp; mov %r14d,%edx
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e8 : gpr32 f 8 = Gr[8]!.setWidth 32 := by unfold gpr32; xreg
  xstep Hc
  rw [e8] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 32) w4, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e1 : gpr32 f 1 = Gr[1]!.setWidth 32 := by unfold gpr32; xreg
  xstep Hc
  rw [e1] at hgpr
  rw [ptsN_eq_bytes 8 (sp - 40) w5, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e2 : gpr32 f 2 = BitVec.ofInt 32 d := by unfold gpr32; xreg; exact h2
  xstep Hc
  rw [e2] at hgpr
  have e14 : gpr32 f 14 = BitVec.ofInt 32 (d - 2) := by
    unfold gpr32; xreg; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  xstep Hc
  rw [e14] at hgpr
  -- push %rbx; mov %rdi,%rbx; sub $8,%rsp
  rw [ptsN_eq_bytes 8 (sp - 48) w6, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P6 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  xstep Hc
  have x4 : (f .GPR)[4]! = sp - 56 := by xreg; bv_omega
  have xR : XbdR e d (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (f .GPR) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> xreg
    · exact h7
    all_goals exact BitVec.setWidth_setWidth_of_le _ (by decide)
  have x15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by
    xreg; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  have x5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 d := by
    xreg; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  have x2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 2) := by
    xreg; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  have x6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have x7 : (f .GPR)[7]! = e.j := by xreg; exact h7
  rw [show sp - 8 - 8 - 8 - 8 - 8 - 8 = sp - 48 by bv_omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega,
    show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega, show sp - 8 - 8 - 8 = sp - 24 by bv_omega,
    show sp - 8 - 8 = sp - 16 by bv_omega]
  ihave P1 := ptsN_of_bytes $$ P1
  ihave P2 := ptsN_of_bytes $$ P2
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P4 := ptsN_of_bytes $$ P4
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P6 := ptsN_of_bytes $$ P6
  clear hgpr hzf hsf hpf hcf hof e1 e2 e6 e8 e14
  generalize hG1 : f .GPR = G1 at *
  -- call load_double(j, XMM0, d - 2)
  rw [show n - 7 = n - 8 + 1 by omega]
  iapply (xbd_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s) (m := Jit.loadDouble Jit.XMM0 (d - 2))
    (r := noRes) (a := 0x410535#64) (t := 0x40f2c0#64) (c := sp - 56) (by decide) hcfg hrip (by rw [hG1, x4])
    (by bv_omega)
    (fun f' hc' hr' hg' => load_double_spec (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG1] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact x7) (by omega)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact x6)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact x2)
      (by decide) (by omega) (by omega) (by omega))) $$ Hc HP HW
  iintro %f %⟨hc2, hr2, h42, hk2⟩ HW
  have xR2 := xbdR_ret hk2 (hG1 ▸ xR)
  have x15' : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by rw [hk2 15 (by decide), hG1]; exact x15
  have x5' : (f .GPR)[5]!.setWidth 32 = BitVec.ofInt 32 d := by rw [hk2 5 (by decide), hG1]; exact x5
  clear hk2 xR x2 x6 x7 hcfg hrip x15 x5
  have hs1l := (Jit.jgr_loadDouble Jit.XMM0 (d - 2)).h e.i s
  generalize hs1 : (Jit.jexec (Jit.loadDouble Jit.XMM0 (d - 2)) e.i s).2 = s1 at *
  generalize hG2 : f .GPR = G2 at *
  -- lea -1(%rbp),%edx; mov $1,%esi; mov %rbx,%rdi; call load_double(j, XMM1, d - 1)
  have hcfg := hc2
  have hrip : f .RIP = 0x41053a#64 := by rw [hr2]; decide
  clear hc2 hr2
  xstep Hc
  xstep Hc
  xstep Hc
  have yR : XbdR e d (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (f .GPR) := by
    rw [hgpr]; repeat' apply xbdR_set
    all_goals first | decide | exact xR2
  have y4 : (f .GPR)[4]! = sp - 56 := by xreg; exact h42
  have y7 : (f .GPR)[7]! = e.j := by xreg; exact xR2.r3
  have y6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 1 := by xreg; rfl
  have y2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    xreg
    have := xbg_lea1 x5'
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]
    exact this
  have y15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by xreg; exact x15'
  clear hgpr hzf hsf hpf hcf hof xR2 h42 x15' x5'
  generalize hG3 : f .GPR = G3 at *
  iapply (xbd_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s1) (m := Jit.loadDouble Jit.XMM1 (d - 1))
    (r := noRes) (a := 0x410545#64) (t := 0x40f2c0#64) (c := sp - 56) (by decide) hcfg hrip (by rw [hG3, y4])
    (by bv_omega)
    (fun f' hc' hr' hg' => load_double_spec (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG3] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact y7) (by omega)
      (by rw [hg', hG3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact y6)
      (by rw [hg', hG3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact y2)
      (by decide) (by omega) (by omega) (by omega))) $$ Hc HP HW
  iintro %f %⟨hc3, hr3, h43, hk3⟩ HW
  have xR3 := xbdR_ret hk3 (hG3 ▸ yR)
  have z15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 op := by rw [hk3 15 (by decide), hG3]; exact y15
  have hs2l := (Jit.jgr_loadDouble Jit.XMM1 (d - 1)).h e.i s1
  generalize hs2 : (Jit.jexec (Jit.loadDouble Jit.XMM1 (d - 1)) e.i s1).2 = s2 at *
  rw [show n - 8 + 1 = n - 7 by omega]
  iapply (xbd_disp (e := e) (s := s2) hn hc3 (by rw [hr3]; decide) h43 hsp hal (hsp ▸ hn8) xR3 z15 hop
    hb1 hb2 hbr' hd0 hd (by omega) (by rw [hs2l.2, hs1l.2]; exact hF) hpm)
    $$ Hc HP HW P7 P6 P5 P4 P3 P2 P1 Hr Hk

end SafeJIT.X86.Sep
