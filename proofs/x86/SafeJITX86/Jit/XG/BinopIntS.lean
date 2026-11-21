import SafeJITX86.Jit.XG.BinopIntDisp

/-! `gen_binop_int` (`src/x86_64/jit.c`): the prologue, the loads and guards of the operands,
and `gen_binop_int_spec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds emit_os_spec.Stmt] [SafeJIT.Holds deopt_if_spec.Stmt]
  [SafeJIT.Holds branch_fwd_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
  [SafeJIT.Holds store_stack_spec.Stmt] [SafeJIT.Holds box_int_spec.Stmt]
  [SafeJIT.Holds jump_to_pc_if_spec.Stmt] [SafeJIT.Holds box_bool_spec.Stmt]
  [SafeJIT.Holds load_stack_spec.Stmt] [SafeJIT.Holds guard_int_spec.Stmt]

/-- The callee-saved registers of `gen_binop_int` between the prologue and the dispatch. -/
structure XbiI (e : XGEnv) (d : Int) (op : Nat) (b1 b8 : BitVec 32) (G : Vector (BitVec 64) 16) : Prop where
  R : XbiR e d G
  r15 : G[15]!.setWidth 32 = BitVec.ofNat 32 op
  r12 : G[12]!.setWidth 32 = b1
  r14 : G[14]!.setWidth 32 = b8
  r5 : G[5]!.setWidth 32 = BitVec.ofInt 32 (d - 1)

theorem xbiI_set {e : XGEnv} {d : Int} {op : Nat} {b1 b8 : BitVec 32} {G : Vector (BitVec 64) 16} {i : Nat}
    {v : BitVec 64} (hi : i < 3 ∨ i = 4 ∨ (6 ≤ i ∧ i < 12)) (h : XbiI e d op b1 b8 G) :
    XbiI e d op b1 b8 (G.set! i v) :=
  ⟨xbiR_set (by omega) (by omega) h.R,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r15,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r12,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r14,
    by simp (disch := omega) only [vector_set!_getElem!_ne]; exact h.r5⟩

theorem xbiI_ret {e : XGEnv} {d : Int} {op : Nat} {b1 b8 : BitVec 32} {G G' : Vector (BitVec 64) 16}
    (hk : ∀ i ∈ calleeSaved, G'[i]! = G[i]!) (h : XbiI e d op b1 b8 G) : XbiI e d op b1 b8 G' :=
  ⟨xbiR_ret hk h.R, by rw [hk 15 (by decide)]; exact h.r15, by rw [hk 12 (by decide)]; exact h.r12,
    by rw [hk 14 (by decide)]; exact h.r14, by rw [hk 5 (by decide)]; exact h.r5⟩

set_option maxHeartbeats 16000000 in
spec_holds gen_binop_int_spec := by
  unfold XGSpec XGSpecR
  rw [xbi_body]
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x410900#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  have hms := e.hms
  obtain ⟨hb1, hb2⟩ := hbr
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  ihave #Hc := (gP_text.trans xbinCode_code) $$ HP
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
  -- push %r14; mov %r8d,%r14d
  rw [ptsN_eq_bytes 8 (sp - 16) w2, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[14]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e8 : gpr32 f 8 = Gr[8]!.setWidth 32 := by unfold gpr32; xreg
  xstep Hc
  rw [e8] at hgpr
  -- push %r13; lea -2(%rdx),%r13d
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[13]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  rw [xbg_lea h2] at hgpr
  -- push %r12; mov %ecx,%r12d
  rw [ptsN_eq_bytes 8 (sp - 32) w4, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[12]!)
  all_goals try (xreg; done)
  all_goals try mside
  have e1 : gpr32 f 1 = Gr[1]!.setWidth 32 := by unfold gpr32; xreg
  xstep Hc
  rw [e1] at hgpr
  -- push %rbp; lea -1(%rdx),%ebp; mov %r13d,%edx
  rw [ptsN_eq_bytes 8 (sp - 40) w5, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr[5]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  rw [xbg_lea1 h2] at hgpr
  have e13 : gpr32 f 13 = BitVec.ofInt 32 (d - 2) := by
    unfold gpr32; xreg; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  xstep Hc
  rw [e13] at hgpr
  -- push %rbx; mov %rdi,%rbx; sub $8,%rsp
  rw [ptsN_eq_bytes 8 (sp - 48) w6, show sp - 48 = sp - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P6 writes (bytesOf 8 Gr[3]!)
  all_goals try (xreg; done)
  all_goals try mside
  xstep Hc
  xstep Hc
  have x4 : (f .GPR)[4]! = sp - 56 := by xreg; bv_omega
  have xI : XbiI e d op (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (f .GPR) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> xreg
    · exact h7
    all_goals exact BitVec.setWidth_setWidth_of_le _ (by decide)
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
  clear hgpr hzf hsf hpf hcf hof e1 e6 e8 e13
  generalize hG1 : f .GPR = G1 at *
  -- call load_stack(j, RAX, d - 2)
  rw [show n - 7 = n - 8 + 1 by omega]
  iapply (xbi_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s) (m := Jit.loadStack Jit.RAX (d - 2))
    (r := noRes) (a := 0x410926#64) (t := 0x40ea70#64) (c := sp - 56) (by decide) hcfg hrip (by rw [hG1, x4])
    (by bv_omega)
    (fun f' hc' hr' hg' => load_stack_spec (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG1] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact x7) (by omega)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact x6)
      (by rw [hg', hG1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact x2)
      (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega))) $$ Hc HP HW
  iintro %f %⟨hc2, hr2, h42, hk2⟩ HW
  have xI2 := xbiI_ret hk2 (hG1 ▸ xI)
  clear hk2 xI x2 x6 x7 hcfg hrip
  have hs1l := (Jit.jgr_loadStack Jit.RAX (d - 2)).h e.i s
  generalize hs1 : (Jit.jexec (Jit.loadStack Jit.RAX (d - 2)) e.i s).2 = s1 at *
  generalize hG2 : f .GPR = G2 at *
  -- mov %ebp,%edx; mov $1,%esi; mov %rbx,%rdi; call load_stack(j, RCX, d - 1)
  have hcfg := hc2
  have hrip : f .RIP = 0x41092b#64 := by rw [hr2]; decide
  clear hc2 hr2
  have e5 : gpr32 f 5 = BitVec.ofInt 32 (d - 1) := by unfold gpr32; rw [hG2]; exact xI2.r5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  have yI : XbiI e d op (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (f .GPR) := by
    rw [hgpr]; repeat' apply xbiI_set
    all_goals first | decide | exact xI2
  have y4 : (f .GPR)[4]! = sp - 56 := by xreg; exact h42
  have y7 : (f .GPR)[7]! = e.j := by xreg; exact xI2.R.r3
  have y6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 1 := by xreg; rfl
  have y2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    xreg; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  clear hgpr hzf hsf hpf hcf hof xI2 h42 e5
  generalize hG3 : f .GPR = G3 at *
  iapply (xbi_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s1) (m := Jit.loadStack Jit.RCX (d - 1))
    (r := noRes) (a := 0x410935#64) (t := 0x40ea70#64) (c := sp - 56) (by decide) hcfg hrip (by rw [hG3, y4])
    (by bv_omega)
    (fun f' hc' hr' hg' => load_stack_spec (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG3] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact y7) (by omega)
      (by rw [hg', hG3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact y6)
      (by rw [hg', hG3]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact y2)
      (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega))) $$ Hc HP HW
  iintro %f %⟨hc3, hr3, h43, hk3⟩ HW
  have xI3 := xbiI_ret hk3 (hG3 ▸ yI)
  clear hk3 yI y2 y6 y7 hcfg hrip y4
  have hs2l := (Jit.jgr_loadStack Jit.RCX (d - 1)).h e.i s1
  generalize hs2 : (Jit.jexec (Jit.loadStack Jit.RCX (d - 1)) e.i s1).2 = s2 at *
  generalize hG4 : f .GPR = G4 at *
  -- mov %r13d,%edx; xor %esi,%esi; mov %rbx,%rdi; call guard_int(j, RAX, d - 2)
  have hcfg := hc3
  have hrip : f .RIP = 0x41093a#64 := by rw [hr3]; decide
  clear hc3 hr3
  have e13 : gpr32 f 13 = BitVec.ofInt 32 (d - 2) := by unfold gpr32; rw [hG4]; exact xI3.R.r13
  xstep Hc
  rw [e13] at hgpr
  xstep Hc
  xstep Hc
  have zI : XbiI e d op (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (f .GPR) := by
    rw [hgpr]; repeat' apply xbiI_set
    all_goals first | decide | exact xI3
  have z4 : (f .GPR)[4]! = sp - 56 := by xreg; exact h43
  have z7 : (f .GPR)[7]! = e.j := by xreg; exact xI3.R.r3
  have z6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by xreg; rfl
  have z2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 2) := by
    xreg; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  clear hgpr hzf hsf hpf hcf hof xI3 h43 e13
  generalize hG5 : f .GPR = G5 at *
  iapply (xbi_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s2) (m := Jit.guardInt Jit.RAX (d - 2))
    (r := noRes) (a := 0x410942#64) (t := 0x40d300#64) (c := sp - 56) (by decide) hcfg hrip (by rw [hG5, z4])
    (by bv_omega)
    (fun f' hc' hr' hg' => guard_int_spec (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG5] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact z7) (by omega)
      (by rw [hg', hG5]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z6)
      (by rw [hg', hG5]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact z2)
      (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega))) $$ Hc HP HW
  iintro %f %⟨hc4, hr4, h44, hk4⟩ HW
  have xI4 := xbiI_ret hk4 (hG5 ▸ zI)
  clear hk4 zI z2 z6 z7 hcfg hrip z4
  have hs3l := (Jit.jgr_guardInt Jit.RAX (d - 2)).h e.i s2
  generalize hs3 : (Jit.jexec (Jit.guardInt Jit.RAX (d - 2)) e.i s2).2 = s3 at *
  generalize hG6 : f .GPR = G6 at *
  -- mov %ebp,%edx; mov $1,%esi; mov %rbx,%rdi; call guard_int(j, RCX, d - 1)
  have hcfg := hc4
  have hrip : f .RIP = 0x410947#64 := by rw [hr4]; decide
  clear hc4 hr4
  have e5 : gpr32 f 5 = BitVec.ofInt 32 (d - 1) := by unfold gpr32; rw [hG6]; exact xI4.r5
  xstep Hc
  rw [e5] at hgpr
  xstep Hc
  xstep Hc
  have uI : XbiI e d op (Gr[1]!.setWidth 32) (Gr[8]!.setWidth 32) (f .GPR) := by
    rw [hgpr]; repeat' apply xbiI_set
    all_goals first | decide | exact xI4
  have u4 : (f .GPR)[4]! = sp - 56 := by xreg; exact h44
  have u7 : (f .GPR)[7]! = e.j := by xreg; exact xI4.R.r3
  have u6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 1 := by xreg; rfl
  have u2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 (d - 1) := by
    xreg; exact BitVec.setWidth_setWidth_of_le _ (by decide)
  clear hgpr hzf hsf hpf hcf hof xI4 h44 e5
  generalize hG7 : f .GPR = G7 at *
  iapply (xbi_cs (e := e) (Φ := Φ) (E := E) (k := n - 8) (s := s3) (m := Jit.guardInt Jit.RCX (d - 1))
    (r := noRes) (a := 0x410951#64) (t := 0x40d300#64) (c := sp - 56) (by decide) hcfg hrip (by rw [hG7, u4])
    (by bv_omega)
    (fun f' hc' hr' hg' => guard_int_spec (by
      refine ⟨hc', hr', ?_, ?_⟩ <;> rw [hg', hG7] <;> simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      · bv_omega
      · exact u7) (by omega)
      (by rw [hg', hG7]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u6)
      (by rw [hg', hG7]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u2)
      (by decide) (by omega) (by omega) (fun _ _ => by omega) (by omega))) $$ Hc HP HW
  iintro %f %⟨hc5, hr5, h45, hk5⟩ HW
  have xI5 := xbiI_ret hk5 (hG7 ▸ uI)
  have hs4l := (Jit.jgr_guardInt Jit.RCX (d - 1)).h e.i s3
  generalize hs4 : (Jit.jexec (Jit.guardInt Jit.RCX (d - 1)) e.i s3).2 = s4 at *
  rw [show n - 8 + 1 = n - 7 by omega]
  iapply (xbi_disp (e := e) (s := s4) (Gr := Gr) (w7 := w7) (ra := ra) (dq := dq) (pm := pm) hn hc5 (by rw [hr5]; decide) h45 hsp hal
    (hsp ▸ hn8) xI5.R xI5.r15 hop ⟨by rw [xI5.r12]; exact hb1, fun b hb => by rw [xI5.r14]; exact hb2 b hb⟩
    hbr' hd0 hd (by omega) (by rw [hs4l.2, hs3l.2, hs2l.2, hs1l.2]; exact hF) hpm)
    $$ Hc HP HW [P7 P6 P5 P4 P3 P2 P1] [Hr Hk]
  · unfold xbiFr
    isplitl [P7]; iexact P7; isplitl [P6]; iexact P6; isplitl [P5]; iexact P5
    isplitl [P4]; iexact P4; isplitl [P3]; iexact P3; isplitl [P2]; iexact P2; iexact P1
  · unfold xbiRet
    isplitl [Hr]; iexact Hr; iexact Hk

end SafeJIT.X86.Sep
