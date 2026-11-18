import SafeJITX86.Jit.XJcIterOpArr5H
import SafeJITX86.Jit.XJcIterOpUn
import SafeJITX86.Jit.XJcIterOpCase

/-! # `xji_case` for `GET_LENGTH` (41) (`0x40c1b6`): `loadStack(RDI, k)`, then the strategy
test, then the array branch (`xjo5a_a41`) or the helper call (`xjo5a_g41`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_array_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.box_int_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_strategy_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo5_ok41 : XjoOK 41 := ⟨by
  intro E Φ fr g os pm S p pmp fi fb n pc d hS hsl hfb hn hop hd hfk hbuf hg
  have hbl := Jit.xjo5_len_le pc 41 d (xjcIn fi fb) n
  have hTL := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  have hb0 := Nat.lt_of_le_of_lt hbl hbuf
  have hfk' : ¬ Jit.fbAt (xjcIn fi fb) pc = 0 := fun h => hfk ⟨by decide, h⟩
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by decide)
  replace hrip : g .RIP = 0x40c1b6#64 := hrip
  rw [show opSize 41 = 1 from rfl] at h12
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -, -, -, -, -⟩ := xjo5_fnro $$ Hfn
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, -, hpop, hdm, -, -, -, -, -, -, -, -⟩ := hi
  simp only [Int.toNat_natCast, FnCode.effect, hop] at hpop hdm
  simp only [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.RETURN, Op.DUP, Op.DUP2, Op.ADD, Op.SNE, Op.JMP, Op.CALL, Op.NEW_ARRAY, Op.GET_ELEM,
    Op.SET_ELEM] at hpop
  have hd1 : 1 ≤ d := by
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)] at hpop
    simpa using hpop
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  rw [Jit.xjo5a_genInsn_41 pc d _ _ hd1 hfk']
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [show (xjcIn fi fb).fc.nlocals = fi.fc.nlocals from rfl]
  have hsty : s.stype.length = fi.fc.maxStack := hTL.1
  have hel := xp_emitB_len 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8)
  have hks : d - 1 < (Jit.jexec (Jit.emit 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
      (xjcIn fi fb) s).2.stype.length := by
    simp only [Jit.jexec_emit]; omega
  have hl1 : (Jit.jexec (Jit.emit 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
      (xjcIn fi fb) s).2.buf.length + 2048 < 2 ^ 29 := by
    simp only [Jit.jexec_emit, List.length_append]; omega
  ihave #Hc := (rtCtx_text.trans xjo5a_l41_code) $$ HR
  ihave ⟨#Hcp, #Hfp, #Hcode⟩ := xjo14_fn_cf $$ Hfn
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo5_fr_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  unfold xjcPc
  icases Hpc with ⟨Hpc, Hpa⟩
  rw [ptsN_eq_bytes 4 S]
  generalize hG : g .GPR = G0 at *
  -- mov 0x60(%rsp),%rax
  xstep Hc with Hp (v := p)
  all_goals try rw [h4]
  all_goals try pside
  -- sub $1,%ebp
  have g5' : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [g5'] at hgpr
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have r0 : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r4 : (f .GPR)[4]! = S := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have r14 : (f .GPR)[14]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have r13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov $1,%edx; xor %esi,%esi; mov $1,%r9d; mov $7,%r8d
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  -- movslq %ebp,%r15
  have g5 : gpr32 f 5 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r5]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  rw [g5, xjo14_sx _ (by omega)] at hgpr
  -- mov 0x14(%rax),%ecx
  have a0 : (f .GPR)[0]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r0]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [a0]
  all_goals try rw [r0]
  all_goals try pside
  -- add %ebp,%ecx; mov %ecx,%eax; mov $0x8b,%ecx; shl $3,%eax
  have g1 : gpr32 f 1 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp)
  have g5b : gpr32 f 5 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r5]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have g1' : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g1, g5b]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g1']
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, g0]
    exact xjo14_shl3 _ (by omega)
  have s4 : (f .GPR)[4]! = S := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r4]
  have s6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals first | rfl | (apply BitVec.eq_of_toNat_eq; simp)
  have s2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have s1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have s8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have s9 : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have s5 : (f .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r5]
  have s15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have s14 : (f .GPR)[14]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r14]
  have s13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r13]
  have s3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r3]
  have s12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r12]
  clear hgpr
  generalize hF : f .GPR = F1 at *
  -- push %rax; push $3; lea 0x70(%rsp),%rdi; call emit
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)))
  all_goals try (rw [s4]; (try rw [hrax]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [s4, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40c1f0#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [s4, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, s4]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s4]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s6]
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s2]
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s1]
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s8]
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, s9]
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F1[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8) := by
    rw [show (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8) = (((fi.fc.nlocals + (d - 1)) * 8 : Nat) : Int) by
      omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = F1[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have h4' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c hcfg hrip h43 M
  generalize (Jit.jexec (Jit.emit 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 1) : Nat) : Int) * 8))
    (xjcIn fi fb) s).2 = s1 at *
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG3 : f3 .GPR = G3 at *
  -- mov 0x70(%rsp),%rax; mov 0x10(%rsp),%edx; mov 0x50(%rax),%rsi; mov 0x20(%rax),%rdi
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4', show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
  all_goals try (rw [h4', show S - 16#64 + 16#64 = S by bv_omega])
  all_goals try pside
  rw [ptsN_eq_bytes 8 (p + 80#64) fi.fbP, ptsN_eq_bytes 8 (p + 32#64) fi.codeP]
  xstep Hc with Hfp (v := fi.fbP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  xstep Hc with Hcp (v := fi.codeP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']; bv_omega
  generalize hG4 : f .GPR = G4 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c206#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = fi.codeP := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h6c : (f .GPR)[6]! = fi.fbP := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have M := xh_strategy_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm)
    (pm := pm) (dqc := .discard) (dqf := .own 1) (i := xjcIn fi fb) (pc := pc)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h2c
    hn (by show pc < fb.length; omega) (by have := hwf.2.1; omega)
  rw [h4c, h7c, h6c] at M
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl, show (xjcIn fi fb).fb = fb from rfl] at M
  iapply M $$ HR HΦ Hcode Hfb Ha
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%⟨hst0, hpres⟩, -, Hfb⟩ Ha
  subst hra1
  ihave Ha := xji_slot $$ Ha
  ihave ⟨%wa, Ha⟩ := xjo5_cell $$ Ha
  have q4 : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  have hP : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → (f2 .GPR)[k]! = G4[k]! := by
    intro k a b c d' e; rw [hpres k a b c d' e, hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm d')]
  have hG4k : ∀ k, k ≠ 0 → k ≠ 2 → k ≠ 6 → k ≠ 7 → G4[k]! = G3[k]! := by
    intro k a b c e; rw [e1]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have p5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by
    rw [hP 5 (by decide) (by decide) (by decide) (by decide) (by decide),
      hG4k 5 (by decide) (by decide) (by decide) (by decide), hk3' 5 (by simp [calleeSaved]), s5]
  have p15 : (f2 .GPR)[15]! = BitVec.ofNat 64 (d - 1) := by
    rw [hP 15 (by decide) (by decide) (by decide) (by decide) (by decide),
      hG4k 15 (by decide) (by decide) (by decide) (by decide), hk3' 15 (by simp [calleeSaved]), s15]
  have p14 : (f2 .GPR)[14]! = p := by
    rw [hP 14 (by decide) (by decide) (by decide) (by decide) (by decide),
      hG4k 14 (by decide) (by decide) (by decide) (by decide), hk3' 14 (by simp [calleeSaved]), s14]
  have p13 : (f2 .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hP 13 (by decide) (by decide) (by decide) (by decide) (by decide),
      hG4k 13 (by decide) (by decide) (by decide) (by decide), hk3' 13 (by simp [calleeSaved]), s13]
  have p3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hP 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      hG4k 3 (by decide) (by decide) (by decide) (by decide), hk3' 3 (by simp [calleeSaved]), s3]
  have p12 : (f2 .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hP 12 (by decide) (by decide) (by decide) (by decide) (by decide),
      hG4k 12 (by decide) (by decide) (by decide) (by decide), hk3' 12 (by simp [calleeSaved]), s12]
  clear hP M hk2 hpres hG4k
  generalize hG5 : f2 .GPR = G5 at *
  -- pop %rdx; pop %rcx
  xstep Hc with Hb (v := wb)
  all_goals try (rw [q4])
  all_goals try pside
  xstep Hc with Hcc (v := wc)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q4])
  all_goals try (rw [q4])
  all_goals try (rw [show S - 16#64 + 8 = S - 8#64 by bv_omega])
  all_goals try pside
  ihave Hs := xjo14_relay $$ [Hs0 Hs28 Ha Hb Hcc Hz]
  · iframe
  ihave Hfr := Kfr $$ Hp H8 Hs
  rw [← xjo14_pc_eq]
  ihave Hpc := xjo14_pc_mk $$ [Hpc Hpa]
  · iframe
  have hslt := Jit.xjo14_strat_lt (xjcIn fi fb) pc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hst0
  have t4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q4]
    all_goals bv_omega
  have t5 : (f .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p5]
  have t15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p15]
  have t14 : (f .GPR)[14]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p14]
  have t13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p13]
  have t3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p3]
  have t12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, p12]
  clear hgpr
  generalize hG6 : f .GPR = G6 at *
  -- cmp $4,%eax; je
  xstep Hc
  rw [g0, xjo14_cmpz _ _ (by omega) (by omega)] at hzf
  xstep Hc
  have hkn : fi.fc.nlocals + (d - 1) < 2 ^ 20 := by omega
  by_cases hq : Jit.strategy (xjcIn fi fb) pc = 4
  · simp only [hq, _root_.decide_true, ↓reduceIte] at hrip
    rw [if_pos hq]
    have T := xjo5a_a41 (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi)
      (fb := fb) (pc := pc) (k := d - 1) (s := s1) (S := S) (p := p) hS hsl hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t5])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t15])
      hks hkn hl1
    unfold xjoGoal at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  · simp only [hq, _root_.decide_false, Bool.false_eq_true, ↓reduceIte] at hrip
    rw [if_neg hq]
    have T := xjo5a_g41 (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi)
      (fb := fb) (pc := pc) (k := d - 1) (s := s1) (S := S) (p := p) hS hsl hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t5])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t15])
      hks hkn (by omega)
    unfold xjoGoal at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K⟩

end

end SafeJIT.X86.Sep
