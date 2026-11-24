import SafeJIT.X86.Jit.XG.StubE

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
variable [SafeJIT.Holds materialize_spec.Stmt] [SafeJIT.Holds branch_fwd_spec.Stmt]
  [SafeJIT.Holds li_spec.Stmt]

theorem xst_buf_eq (i : Jit.JIn) (s : Jit.JS) (pc : Nat) :
    xstBuf i s pc = xstFin (xstPA (s.buf ++ Jit.branchFwdB none) (s.buf ++ Jit.branchFwdB none).length s.guards ++
      vsarith_stubB i s.spb s.spk s.spa s.spb (vsarith_stC i s pc) ++
      Jit.liB 0 (pc : Int) ++ Jit.liB 1 (i.fc.depthAt pc)) s.deoptExit ((s.buf ++ Jit.branchFwdB none).length - 4) := by
  simp only [xstBuf, xstFin, List.append_assoc]

set_option maxHeartbeats 16000000 in
spec_holds gen_stub_spec := by
  unfold XGSpec XGSpecR
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40d010#64 := hc.rip
  have hal := hc.al
  have h7 := hc.r7
  generalize hG : f .GPR = Gr at *
  obtain ⟨sp, hsp⟩ : ∃ sp, Gr[4]! = sp := ⟨_, rfl⟩
  rw [hsp] at hal
  iintro %ra %dq %pm %hpm #HP HW - Hr Hk
  try rw [hsp]
  ihave #Hc := (gP_text.trans xstCode_code) $$ HP
  ihave ⟨%hn8, HW⟩ := xgW_sp $$ HW
  ihave ⟨%b, %cap, %vs, %⟨hc1, hc2, hg1, hv1, hv2, ht⟩, Hb8, Hl, Hb, Hv, Hng, Hde, Kc⟩ := xst_open $$ HW
  rw [ptsN_eq_bytes 4 (e.j + 312#64)]
  xstep Hc with Hng (v := BitVec.ofNat 32 s.guards.length)
  all_goals try rw [h7]
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (e.j + 312#64)]
  ihave HW := Kc $$ %s.buf %rfl Hb8 Hl Hb Hv Hng Hde
  have n2 : gpr32 f 2 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp
  xstep Hc
  xstep Hc
  rw [n2] at hrip
  have a4 : (f .GPR)[4]! = sp := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hsp
  have ak : ∀ i ∈ calleeSaved, (f .GPR)[i]! = Gr[i]! := by
    intro i hi
    have : i ≠ 2 := by rintro rfl; simp [calleeSaved] at hi
    rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have a3 : (f .GPR)[3]! = Gr[3]! := ak 3 (by decide)
  have a5 : (f .GPR)[5]! = Gr[5]! := ak 5 (by decide)
  have a12 : (f .GPR)[12]! = Gr[12]! := ak 12 (by decide)
  have a13 : (f .GPR)[13]! = Gr[13]! := ak 13 (by decide)
  have a14 : (f .GPR)[14]! = Gr[14]! := ak 14 (by decide)
  have a15 : (f .GPR)[15]! = Gr[15]! := ak 15 (by decide)
  have a7 : (f .GPR)[7]! = e.j := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
  have a6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  by_cases hg : s.guards = []
  · rw [hg] at hrip
    simp at hrip
    have hm : Jit.jexec (Jit.genStub pc) e.i s = ((), s) := by
      simp [Jit.genStub, Jit.jexec_bind, Jit.jexec_get, hg]
    rw [hm]
    xstep Hc with Hr (v := ra)
    all_goals try (rw [a4])
    all_goals try (exact hdat.load8 hfit)
    all_goals try (simpa using hdat.readable hfit hpm (n := 8) (off := 0) (by simp [qword]))
    have hret : XRet Gr sp ra f := by
      refine ⟨hcfg, hrip, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, a4]
      · intro i hi
        have hi4 : i ≠ 4 := by rintro rfl; simp [calleeSaved] at hi
        rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm hi4), ak i hi]
    iapply Hk $$ %f %hret [HW] Hr
    isplitr
    · ipureintro; trivial
    iexact HW
  have hgn : 0 < s.guards.length := List.length_pos_iff.2 hg
  have hz : (BitVec.ofNat 32 s.guards.length == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  rw [if_pos (by rw [hz]; rfl)] at hrip
  rw [xst_model e.i s pc hg, xst_buf_eq]
  ihave #Hfr := gP_fn $$ HP
  unfold fnRo
  icases Hfr with ⟨%hwf, -⟩
  have hlen : e.fi.fc.len ≤ 65535 := hwf.1.2.1
  ihave ⟨Hf, HW⟩ := xgW_push 5 (by omega) $$ HW
  ihave ⟨⟨%w1, P1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P5⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show sp - BitVec.ofNat 64 (8 * 5) = sp - 40 by rfl, show sp - 40 + 8 = sp - 32 by bv_omega,
    show sp - 32 + 8 = sp - 24 by bv_omega, show sp - 24 + 8 = sp - 16 by bv_omega,
    show sp - 16 + 8 = sp - 8 by bv_omega]
  -- push r14
  rw [ptsN_eq_bytes 8 (sp - 8) w5]
  xstep Hc with P5 writes (bytesOf 8 Gr[14]!)
  all_goals try (rw [a4])
  all_goals try (rw [a14])
  all_goals try mside
  -- push r13
  rw [ptsN_eq_bytes 8 (sp - 16) w4, show sp - 16 = sp - 8 - 8 by bv_omega]
  xstep Hc with P4 writes (bytesOf 8 Gr[13]!)
  all_goals try (rw [a4])
  all_goals try (rw [a13])
  all_goals try mside
  -- movslq %esi,%r13
  have e6 : gpr32 f 6 = BitVec.ofNat 32 pc := by unfold gpr32; xreg; exact a6
  xstep Hc
  rw [e6] at hgpr
  -- mov $-1,%esi
  xstep Hc
  -- push r12
  rw [ptsN_eq_bytes 8 (sp - 24) w3, show sp - 24 = sp - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr[12]!)
  all_goals try (rw [a4])
  all_goals try (rw [a12])
  all_goals try mside
  -- push rbp
  rw [ptsN_eq_bytes 8 (sp - 32) w2, show sp - 32 = sp - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P2 writes (bytesOf 8 Gr[5]!)
  all_goals try (rw [a4])
  all_goals try (rw [a5])
  all_goals try mside
  -- push rbx
  rw [ptsN_eq_bytes 8 (sp - 40) w1, show sp - 40 = sp - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P1 writes (bytesOf 8 Gr[3]!)
  all_goals try (rw [a4])
  all_goals try (rw [a3])
  all_goals try mside
  -- mov rdi,rbx
  xstep Hc
  have hsx : BitVec.signExtend 64 (BitVec.ofNat 32 pc) = BitVec.ofNat 64 pc := by
    rw [BitVec.signExtend_eq_setWidth_of_msb_false]
    · apply BitVec.eq_of_toNat_eq; simp; omega
    · rw [BitVec.msb_eq_decide]; simp; omega
  have hf4 : (f .GPR)[4]! = sp - 40 := by xreg; rw [a4]; bv_omega
  have hf3 : (f .GPR)[3]! = e.j := by xreg; exact a7
  have hf13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by xreg; exact hsx
  have hf6 : (f .GPR)[6]!.setWidth 32 = 0xffffffff#32 := by xreg; rfl
  have hf15 : (f .GPR)[15]! = Gr[15]! := by xreg; exact a15
  have hf7 : (f .GPR)[7]! = e.j := by xreg; exact a7
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  rw [show n - 5 = n - 6 + 1 by omega, show sp - 8 - 8 - 8 - 8 - 8 = sp - 40 by bv_omega]
  ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
  rw [ptsN_eq_bytes 8 (sp - 40 - 8) w0]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d038#64 := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 ra1)
  all_goals try (rw [hf4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4d : (f .GPR)[4]! = sp - 40 - 8 := by xreg; rw [hf4]
  have hcl : XGC e f &branch_fwd#64 := ⟨hcfg, hrip, by rw [h4d]; bv_omega, by xreg; exact hf7⟩
  ihave HS := branch_fwd_g (e := e) (Φ := Φ) (E := E) (n := n - 6) (f := f) (s := s) (cc := none)
    hcl (by omega) (by xreg; exact hf6) (by simp) (by omega)
  iapply (xgspec_call (ra := ra1) h4d (by bv_omega)) $$ HS HP HW P0
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, hx⟩ HW
  rw [Jit.jexec_branchFwdB] at hx ⊢
  dsimp only at hx ⊢
  have u3 : (f2 .GPR)[3]! = e.j := by rw [hk2 3 (by decide)]; xreg; exact hf3
  have u13 : (f2 .GPR)[13]! = BitVec.ofNat 64 pc := by rw [hk2 13 (by decide)]; xreg; exact hf13
  have u15 : (f2 .GPR)[15]! = Gr[15]! := by rw [hk2 15 (by decide)]; xreg; exact hf15
  replace h42 : (f2 .GPR)[4]! = sp - 40 := by rw [h42]; bv_omega
  clear hgpr hk2 hcfg hrip hcl h4d
  subst hra1
  rw [show n - 6 + 1 = n - 5 by omega]
  unfold bytesAt
  rw [← ptsN_eq_bytes 8 (sp - 8) Gr[14]!, ← ptsN_eq_bytes 8 (sp - 8 - 8) Gr[13]!,
    ← ptsN_eq_bytes 8 (sp - 8 - 8 - 8) Gr[12]!, ← ptsN_eq_bytes 8 (sp - 8 - 8 - 8 - 8) Gr[5]!,
    ← ptsN_eq_bytes 8 (sp - 40) Gr[3]!, show sp - 8 - 8 - 8 - 8 = sp - 32 by bv_omega,
    show sp - 8 - 8 - 8 = sp - 24 by bv_omega, show sp - 8 - 8 = sp - 16 by bv_omega]
  generalize hL1 : s.buf ++ Jit.branchFwdB none = L1 at *
  have hL1l : L1.length = s.buf.length + 5 := by rw [← hL1, List.length_append, xst_bfl]
  have t0 : (f2 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (L1.length - 4) := hx
  ihave ⟨%b, %cap, %vs, %⟨hc1, hc2, hg1, hv1, hv2, ht⟩, Hb8, Hl, Hb, Hv, Hng, Hde, Kc⟩ := xst_open $$ HW
  dsimp only at hc1 hc2 hg1 hv2 ht
  generalize hG3 : f2 .GPR = G3 at *
  -- xor %r8d,%r8d
  xstep Hc
  have e0 : gpr32 f2 0 = BitVec.ofNat 32 (L1.length - 4) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact t0
  -- movslq %eax,%rbp
  xstep Hc
  rw [e0] at hgpr
  -- mov 0x138(%rbx),%eax
  rw [ptsN_eq_bytes 4 (e.j + 312#64)]
  xstep Hc with Hng (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [u3])
  all_goals try rw [u3]
  all_goals try pside
  have n0 : gpr32 f2 0 = BitVec.ofNat 32 s.guards.length := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; simp
  -- test; jle
  xstep Hc
  xstep Hc
  rw [n0, if_neg (xaf_pos (by omega) hgn)] at hrip
  rw [← ptsN_eq_bytes 4 (e.j + 312#64)]
  -- nopl
  xstep Hc
  have k3 : (f2 .GPR)[3]! = e.j := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u3
  have k8 : (f2 .GPR)[8]! = BitVec.ofNat 64 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; try simp
  have k5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (L1.length - 4) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact cs_sext_ofNat (by omega)
  have k4 : (f2 .GPR)[4]! = sp - 40 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h42
  have k13 : (f2 .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u13
  have k15 : (f2 .GPR)[15]! = Gr[15]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact u15
  clear hgpr
  generalize hG4 : f2 .GPR = G4 at *
  iapply (xst_gloop (gs := s.guards) (vs := vs) (M := L1.length) (L := L1.length) (cap := cap)
    (b := b) (j := e.j) hg1 hv1 hv2 ht.2.2.2.2.2.1 (by omega) (by omega) hc1 (s.guards.length - 1) 0 L1 f2
    (by omega) rfl hcfg hrip (by rw [hG4]; exact k3) (by rw [hG4]; exact k8)) $$ Hc Hb8 Hl Hv Hng Hb
  iintro %g %⟨gc, gr, gk⟩ Hb8 Hl Hv Hng Hb
  rw [List.drop_zero]
  ihave HW := Kc $$ %(xstPA L1 L1.length s.guards) %(xstPA_length _ _ _) Hb8 Hl Hb Hv Hng Hde
  have q3 : (g .GPR)[3]! = e.j := by rw [gk 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hG4, k3]
  have q4 : (g .GPR)[4]! = sp - 40 := by rw [gk 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hG4, k4]
  have q5 : (g .GPR)[5]! = BitVec.ofNat 64 (L1.length - 4) := by
    rw [gk 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hG4, k5]
  have q13 : (g .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [gk 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hG4, k13]
  have q15 : (g .GPR)[15]! = Gr[15]! := by
    rw [gk 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hG4, k15]
  iapply (vsarith_xst_run (s0 := { s with buf := xstPA L1 L1.length s.guards }) (o := L1.length - 4)
    hn gc gr q4 hsp hal hn8 q3 q5 q13 (by dsimp only; rw [xstPA_length]; omega) hpc
    (by rw [e.hfc]; exact hd0) (by dsimp only; rw [xstPA_length]; omega) q15 hpm)
    $$ Hc HP HW P1 P2 P3 P4 P5 Hr Hk

end

end SafeJIT.X86.Sep
