import SafeJITX86.Jit.XJcIterOpArr5V
import SafeJITX86.Jit.XJcIterOpArr5W
import SafeJITX86.Jit.XJcIterOpUn
import SafeJITX86.Jit.XJcIterOpCase

/-! # `xji_case` for `SET_ELEM` (40) (`0x40c27e`): three `loadStack`s (`RDI`, `RSI`, `RDX`), the
strategy test, then the array branch (`xjo5a_a40`) or the helper call (`xjo5a_g40`). -/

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_array_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_elem_addr_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_strategy_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xjo5_ok40 : XjoOK 40 := ⟨by
  intro E Φ fr g os pm S p pmp fi fb n pc d hS hsl hfb hn hop hd hfk hbuf hg
  have hbl := Jit.xjo5_len_le pc 40 d (xjcIn fi fb) n
  have hTL := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  have hb0 := Nat.lt_of_le_of_lt hbl hbuf
  have hfk' : ¬ Jit.fbAt (xjcIn fi fb) pc = 0 := fun h => hfk ⟨by decide, h⟩
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by decide)
  replace hrip : g .RIP = 0x40c27e#64 := hrip
  rw [show opSize 40 = 1 from rfl] at h12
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
  have hd3 : 3 ≤ d := by
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos trivial] at hpop
    simpa using hpop
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  rw [Jit.xjo5a_genInsn_40 pc d _ _ hd3 hfk']
  dsimp only
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [show (xjcIn fi fb).fc.nlocals = fi.fc.nlocals from rfl]
  have hsty : s.stype.length = fi.fc.maxStack := hTL.1
  have hT1 : (Jit.jexec (Jit.emit 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8))
      (xjcIn fi fb) s).2.stype = s.stype := by simp only [Jit.jexec_emit]
  have hB1 : (Jit.jexec (Jit.emit 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8))
      (xjcIn fi fb) s).2.buf.length ≤ s.buf.length + 10 := by
    have := xp_emitB_len 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8)
    simp only [Jit.jexec_emit, List.length_append]; omega
  ihave #Hc := (rtCtx_text.trans xjo5a_l40_code) $$ HR
  ihave ⟨#Hcp, #Hfp, #Hcode⟩ := xjo14_fn_cf $$ Hfn
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, Hs8, Hs16, Hs, Kfr⟩ := xjo14_fr_open2 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  ihave ⟨%x8, %y8, Hx8, Hy8⟩ := xji_sl4 $$ Hs8
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  unfold xjcPc
  icases Hpc with ⟨Hpc, Hpa⟩
  rw [ptsN_eq_bytes 4 S]
  generalize hG : g .GPR = G0 at *
  -- lea -2(%rbp),%eax; lea -3(%rbp),%r15d; mov $0x8b,%ecx; mov $1,%r9d
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 (d - 2) := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
    rw [show BitVec.ofNat 64 d + 18446744073709551614#64 = BitVec.ofNat 64 (d - 2) by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hsp0 : (f .GPR)[4]! = S := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = BitVec.ofNat 32 (d - 2) := ⟨_, rfl⟩
  xstep Hc with Hx8 writes (bytesOf 4 w1)
  all_goals try (first | rw [hsp0] | rw [h4])
  all_goals try (rw [hx0]; subst hw1; xjo5_wside)
  all_goals try xjo5_wside
  subst hw1
  have r4 : (f .GPR)[4]! = S := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have r5 : (f .GPR)[5]! = BitVec.ofNat 64 d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
  have r15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
    rw [show BitVec.ofNat 64 d + 18446744073709551613#64 = BitVec.ofNat 64 (d - 3) by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have r1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r9 : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have r14 : (f .GPR)[14]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have r13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h13]
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  -- mov 0x60(%rsp),%rax; mov $1,%edx
  xstep Hc with Hp (v := p)
  all_goals try rw [r4]
  all_goals try pside
  xstep Hc
  -- sub $1,%ebp
  have g5' : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r5]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [g5'] at hgpr
  -- mov $7,%r8d; mov 0x14(%rax),%esi
  xstep Hc
  have a0 : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [a0]
  all_goals try pside
  -- add %r15d,%esi; mov %esi,%eax; xor %esi,%esi; shl $3,%eax
  have g6 : gpr32 f 6 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp)
  have g15 : gpr32 f 15 = BitVec.ofNat 32 (d - 3) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r15]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have g6' : gpr32 f 6 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 3)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g6, g15]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 3)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g6']
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 3)) * 8) := by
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
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r1]
  have s8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have s9 : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r9]
  have s5 : (f .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have s15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, r15]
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
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 3)) * 8)))
  all_goals try (rw [s4]; (try rw [hrax]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [s4, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40c2c1#64 := ⟨_, rfl⟩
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
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 3)) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8) := by
    rw [show (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8) = (((fi.fc.nlocals + (d - 3)) * 8 : Nat) : Int) by
      omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 3)) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8))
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
  have u5 : (f3 .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by rw [hk3' 5 (by simp [calleeSaved]), s5]
  have u15 : (f3 .GPR)[15]! = BitVec.ofNat 64 (d - 3) := by rw [hk3' 15 (by simp [calleeSaved]), s15]
  have u14 : (f3 .GPR)[14]! = p := by rw [hk3' 14 (by simp [calleeSaved]), s14]
  have u13 : (f3 .GPR)[13]! = BitVec.ofNat 64 pc := by rw [hk3' 13 (by simp [calleeSaved]), s13]
  have u3 : (f3 .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by rw [hk3' 3 (by simp [calleeSaved]), s3]
  have u12 : (f3 .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by rw [hk3' 12 (by simp [calleeSaved]), s12]
  clear hk3 hk1 hk3' h6c h7c h4c h2c h1c h8c h9c hcfg hrip h43 M
  generalize (Jit.jexec (Jit.emit 0 1 0x8b 7 true 3 (((fi.fc.nlocals + (d - 3) : Nat) : Int) * 8))
    (xjcIn fi fb) s).2 = st1 at *
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 33 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega]
  trace_state
  sorry⟩

end

end SafeJIT.X86.Sep
