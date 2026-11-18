import SafeJITX86.Jit.XJcIterOpCond4

/-! # `xji_case` for `JMP_IF_FALSE`/`JMP_IF_TRUE` (`0x40be66`): `genCondJump` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- Bounds on the state after `xjo14CjPre` from a step's prefix state. -/
theorem xjo14_cj_facts (pc : Nat) (d : Int) (i : JIn) (n : Nat) :
    (jexec (xjo14CjPre pc d) i (xjPreInsn pc i (xjTraj i n).2)).2.pcMap.length = i.fc.len ∧
    4 * (jexec (xjo14CjPre pc d) i (xjPreInsn pc i (xjTraj i n).2)).2.fix.length ≤
      (jexec (xjo14CjPre pc d) i (xjPreInsn pc i (xjTraj i n).2)).2.buf.length ∧
    (xjPreInsn pc i (xjTraj i n).2).buf.length ≤
      (jexec (xjo14CjPre pc d) i (xjPreInsn pc i (xjTraj i n).2)).2.buf.length := by
  obtain ⟨hf, hb, -, hg, -, -, -⟩ := xjPreInsn_facts pc i (xjTraj i n).2
  have h0 : XPre (xjSnap (xjPreInsn pc i (xjTraj i n).2) (pc + 1)) (xjPreInsn pc i (xjTraj i n).2) :=
    ⟨xj_pfx_snap _ _ (by unfold XFixOK; rw [hf, hb]; exact xjtraj_ok i n), by simp [xjSnap], by simp [hg],
      by simp [hg, XGuardW]⟩
  obtain ⟨⟨h1, -, h3, -, -, -, ⟨h7, h8, -⟩, -⟩, -⟩ :=
    xj_triple_jexec (xjo14_cjPre_spec pc d _) i _ h0
  refine ⟨?_, ?_, ?_⟩
  · rw [h3]; simp only [xjSnap]; exact xjo5_pcMap_len pc i n
  · have := xjo5_pw_len (((jexec (xjo14CjPre pc d) i (xjPreInsn pc i (xjTraj i n).2)).2.fix).map Prod.fst) 0 _
      (Nat.zero_le _) (fun x hx' => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx'
        exact ⟨Nat.zero_le _, h7 f hf⟩) h8
    simpa using this
  · simpa [xjSnap] using h1.length_le

theorem xjo14_strat_lt (i : JIn) (pc : Nat) : strategy i pc < 8 := by
  unfold strategy; dsimp only
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> decide

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xjo14_fn_cf {p : Addr} {fi : FnInfo} [HeapGS] : fnRo p fi ⊢
    ptsN (p + 32#64) .discard rwPerm 8 fi.codeP ∗ ptsN (p + 80#64) .discard rwPerm 8 fi.fbP ∗
      bytesQ fi.codeP .discard rwPerm fi.fc.code := by
  unfold fnRo
  iintro ⟨-, -, -, -, Hc, -, -, -, -, -, Hf, Hcode, -⟩
  iframe

theorem xjo14_shl3 (x : Nat) (hx : x < 2^20) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x <<< (3#8 &&& 31#8)) = BitVec.ofNat 64 (x * 8) := by
  have : (3#8 &&& 31#8) = 3#8 := by decide
  rw [this, BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reduceMod, Nat.reducePow]
  omega

theorem xjo14_sx (n : Nat) (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h0 : ∀ b : BitVec 32, b < 0x80000000#32 → BitVec.signExtend 64 b = BitVec.setWidth 64 b := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem xjo14_cmpz (x c : Nat) (hx : x < 2 ^ 32) (hc : c < 2 ^ 32) :
    (BitVec.ofNat 32 x - BitVec.ofNat 32 c == 0) = decide (x = c) := by
  by_cases h : x = c
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro he
    have h2 : BitVec.ofNat 32 x = BitVec.ofNat 32 c := by bv_omega
    have := congrArg BitVec.toNat h2; simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc] at this; exact h this

theorem xjo14_pc_eq {S : Addr} {pc : Nat} :
    xjcPc S pc = iprop(bytesQ S (.own 1) rwPerm (bytesOf 4 (BitVec.ofNat 32 pc)) ∗ anyBytes (S + 4#64) 4) := by
  unfold xjcPc; rw [ptsN_eq_bytes]

theorem xjo14_pc_mk {S : Addr} {pc : Nat} :
    bytesQ S (.own 1) rwPerm (bytesOf 4 (BitVec.ofNat 32 pc)) ∗ anyBytes (S + 4#64) 4 ⊢ xjcPc S pc := by
  rw [xjo14_pc_eq]

theorem xjo14_relay {S : Addr} {wa wb wc : BitVec 64} :
    slots (S - 264#64) 2 ∗ slots (S - 248#64) 28 ∗ bytesAt (S - 24#64) rwPerm (bytesOf 8 wa) ∗
      bytesAt (S - 16#64) rwPerm (bytesOf 8 wb) ∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wc) ∗
      slots (S - 24#64 + 24#64) 0 ⊢ slots (S - 264#64) 33 := by
  iintro ⟨H0, H28, Ha, Hb, Hc, Hz⟩
  ihave Ha := xjo5_uncell $$ Ha
  ihave Hb := xjo5_uncell $$ Hb
  ihave Hc := xjo5_uncell $$ Hc
  rw [show S - 16#64 = S - 24#64 + 8#64 by bv_omega, show S - 8#64 = S - 24#64 + 16#64 by bv_omega]
  ihave H3 := xjo5_slots3 (a := S - 24#64) $$ [Ha Hb Hc]
  · iframe
  ihave H31 := (slots_split (a := S - 248#64) (b := S - 24#64) 28 3 (by bv_omega)).2 $$ [H28 H3]
  · iframe
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  iapply U
  iframe

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_jump_to_pc_if_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_bool_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_strategy_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- **`JMP_IF_FALSE`/`JMP_IF_TRUE`** (`0x40be66`): `genCondJump`. -/
theorem xjo14_cj {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc op d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hfb : fb.length = fi.fc.len)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = op) (hb : op = 34 ∨ op = 35)
    (hd : fi.fc.depthAt pc = (d : Int))
    (hfk : ¬ (Jit.collectsFeedback op = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0))
    (hbuf : (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc op d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc op
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  obtain ⟨hzp, hzf, hzb⟩ := Jit.xjo14_cj_facts pc d (xjcIn fi fb) n
  have htl := (Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)).1
  rw [Jit.xjo14_genInsn_cj pc op d _ _ hb hfk] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  rw [Jit.jexec_jumpToPcIf] at hbuf
  simp only [List.length_append] at hbuf
  generalize hZ : (Jit.jexec (Jit.xjo14CjPre pc d) (xjcIn fi fb) s).2 = Z at *
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl, show (xjcIn fi fb).tgts = fi.tgts from rfl] at *
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by omega)
  replace hrip : g .RIP = 0x40be66#64 := by rcases hb with rfl | rfl <;> rw [hrip] <;> rfl
  have hs3 : opSize op = 3 := by rcases hb with rfl | rfl <;> rfl
  rw [hs3] at h12
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -, -, htgl, -, -⟩ := xjo5_fnro $$ Hfn
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, hpop, hdm, -, -, -, -, -, hjt, -, -⟩ := hi
  simp only [Int.toNat_natCast, FnCode.effect, hop] at hsz hpop hdm hjt
  rw [hs3] at hsz
  have hd1 : 1 ≤ d := by
    rcases hb with rfl | rfl <;>
      simpa [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL, Op.JMP_IF_FALSE,
        Op.JMP_IF_TRUE] using hpop
  have hu := hjt (by simp only [Op.JMP, Op.JMP_IF_FALSE, Op.JMP_IF_TRUE]; omega)
  have hul : fi.fc.u16 (pc + 1) < fi.fc.len := by
    unfold FnCode.depthAt at hu; split at hu <;> omega
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  ihave #Hc := (rtCtx_text.trans xjo14_cj_code) $$ HR
  ihave ⟨#Hcp, #Hfp, #Hcode⟩ := xjo14_fn_cf $$ Hfn
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave #Hu := xjo5_code_u16 (i := pc + 1) (by omega) $$ Hfn
  ihave ⟨Hp, Hs8, Hs16, Hs, Kfr⟩ := xjo14_fr_open2 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  ihave ⟨%x8, %y8, Hx8, Hy8⟩ := xji_sl4 $$ Hs8
  ihave ⟨%x16, %y16, Hx16, Hy16⟩ := xji_sl4 $$ Hs16
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  unfold xjcPc
  icases Hpc with ⟨Hpc, Hpa⟩
  rw [ptsN_eq_bytes 4 S]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hp (v := p)
  all_goals try rw [h4]
  all_goals try pside
  xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
  all_goals try rw [h4]
  all_goals try pside
  have g10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h10]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hx16 writes (bytesOf 4 (BitVec.ofNat 32 op))
  all_goals try rw [h4]
  all_goals try rw [g10]
  all_goals try xji_side
  have g5' : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [g5'] at hgpr
  have g5 : gpr32 f 5 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals try rw [h11]
  all_goals try pside
  xstep Hc
  rw [ptsN_eq_bytes 8 (p + 80#64) fi.fbP, ptsN_eq_bytes 8 (p + 32#64) fi.codeP]
  xstep Hc with Hfp (v := fi.fbP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  xstep Hc with Hcp (v := fi.codeP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have e1 := hgpr
  have h4s : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by rw [h4s]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40be8d#64 := ⟨_, rfl⟩
  xstep Hc with Hcc writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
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
  iapply M $$ HR HΦ Hcode Hfb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨%⟨hst0, hpres⟩, -, Hfb⟩ Hcc
  subst hra1
  ihave Hcc := xji_slot $$ Hcc
  ihave ⟨%wc, Hcc⟩ := xjo5_cell $$ Hcc
  have q4 : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  have hP : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → (f2 .GPR)[k]! = G1[k]! := by
    intro k a b c d' e; rw [hpres k a b c d' e, hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm d')]
  have p8 : (f2 .GPR)[8]! = p := by
    rw [hP 8 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have p9 : (f2 .GPR)[9]! = 1#64 := by
    rw [hP 9 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have p15 : (f2 .GPR)[15]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    rw [hP 15 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have := Jit.xjo5_u16_lt fi.fc (pc + 1)
    apply BitVec.eq_of_toNat_eq; simp; omega
  have p5 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (d - 1) := by
    rw [hP 5 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have p14 : (f2 .GPR)[14]! = p := by
    rw [hP 14 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have p13 : (f2 .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hP 13 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, h13]
  have p3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hP 3 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have p12 : (f2 .GPR)[12]! = BitVec.ofNat 64 (pc + 3) := by
    rw [hP 12 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  clear hP M hk2 hpres
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [p8]
  all_goals try pside
  xstep Hc
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hst0
  have hs4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  xstep Hc with Hx8 writes (bytesOf 4 (BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc)))
  all_goals try rw [q4]
  all_goals try rw [hs4]
  all_goals try rw [g0]
  all_goals try xji_side
  xstep Hc
  have g2 : gpr32 f 2 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have g5 : gpr32 f 5 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact p5
  have hs4' : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  xstep Hc
  have g2' : gpr32 f 2 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g2, g5]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have hrdx : (f .GPR)[2]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g2']
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); mside)
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40beb9#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, p9]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G2[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)).setWidth 32 =
      BitVec.ofInt 32 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8) := by
    rw [show (((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8 = (((fi.fc.nlocals + (d - 1)) * 8 : Nat) : Int) by
      simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)) (rm := 3)
    (disp := (((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G2[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have h4' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Hb (v := wb)
  all_goals try (rw [h4'])
  all_goals try pside
  xstep Hc with Hcc (v := wc)
  all_goals try (rw [h4'])
  all_goals try (rw [show S - 16#64 + 8 = S - 8#64 by bv_omega])
  all_goals try pside
  ihave Hs := xjo14_relay $$ [Hs0 Hs28 Ha Hb Hcc Hz]
  · iframe
  have q4' : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have g5c : gpr32 f 5 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk3' 5 (by simp [calleeSaved])]; exact p5
  xstep Hc
  xstep Hc with Hx8 (v := BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc))
  all_goals try (rw [h4', show S - 16#64 + 8 + 8 + 8#64 = S + 8#64 by bv_omega])
  all_goals try pside
  xstep Hc with Hx16 (v := BitVec.ofNat 32 op)
  all_goals try (rw [h4', show S - 16#64 + 8 + 8 + 16#64 = S + 16#64 by bv_omega])
  all_goals try pside
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hslt := Jit.xjo14_strat_lt (xjcIn fi fb) pc
  xstep Hc
  rw [g0, xjo14_cmpz _ _ (by omega) (by omega)] at hzf
  xstep Hc
  have sx := xjo14_sx (d - 1) (by omega)
  have hu16 := Jit.xjo5_u16_lt fi.fc (pc + 1)
  have t14 : G3[14]! = p := (hk3' 14 (by simp [calleeSaved])).trans p14
  have t13 : G3[13]! = BitVec.ofNat 64 pc := (hk3' 13 (by simp [calleeSaved])).trans p13
  have t3 : G3[3]! = BitVec.ofNat 64 (pc + 1) := (hk3' 3 (by simp [calleeSaved])).trans p3
  have t12 : G3[12]! = BitVec.ofNat 64 (pc + opSize op) := by
    rw [hs3]; exact (hk3' 12 (by simp [calleeSaved])).trans p12
  have t15 : G3[15]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := (hk3' 15 (by simp [calleeSaved])).trans p15
  have t5 : G3[5]!.setWidth 32 = BitVec.ofNat 32 (d - 1) := by
    rw [hk3' 5 (by simp [calleeSaved])]; exact p5
  have hel1 := xp_emitB_len 0 1 0x39 15 false 7 0
  have hel2 := xp_emitB_len 0 0 0x85 7 false 7 0
  have hel3 := xp_emitB_len 0 0 0x85 0 false 0 0
  have hel4 := xp_emitB_len 0 0 0xfb6 0 false 0 0
  have hcml : (Jit.callMB 13 16).length ≤ 10 := xp_emitB_len 0 0 0xff 2 true 13 16
  rw [Jit.xjo14_cjPre_eq] at hZ
  dsimp only at hZ
  have hs1b : (Jit.jexec (Jit.emit 0 1 139 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8))
      (xjcIn fi fb) s).2.buf.length ≤ s.buf.length + 10 := by
    rw [Jit.jexec_emit]; simp only [List.length_append]
    have := xp_emitB_len 0 1 139 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8); omega
  have hs1t : (Jit.jexec (Jit.emit 0 1 139 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8))
      (xjcIn fi fb) s).2.stype = s.stype := by rw [Jit.jexec_emit]
  generalize (Jit.jexec (Jit.emit 0 1 139 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8))
      (xjcIn fi fb) s).2 = s1 at *
  have hdk : ((d : Int) - 1) = ((d - 1 : Nat) : Int) := by omega
  rw [hdk] at hZ
  simp only [Int.toNat_natCast] at hZ
  have hk : d - 1 < s1.stype.length := by rw [hs1t, htl]; omega
  rw [← xjo14_pc_eq]
  ihave Hpc := xjo14_pc_mk $$ [Hpc Hpa]
  · iframe
  ihave Hs16 := xji_sl4c (a := S + 16#64) (x := BitVec.ofNat 32 op) (y := y16) $$ [Hx16 Hy16]
  · iframe Hx16; iexact Hy16
  by_cases hq3 : Jit.strategy (xjcIn fi fb) pc = 3
  · simp only [hq3, _root_.decide_true, ↓reduceIte] at hrip
    rw [if_pos (Or.inl hq3)] at hZ
    subst hZ
    simp only [Jit.jexec_emit, List.length_append] at hzp hzf hbuf hzb
    have r4 : (f .GPR)[4]! = S := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
    have r10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals (apply BitVec.eq_of_toNat_eq; simp)
    have r2 : (f .GPR)[2]! = BitVec.ofNat 64 (d - 1) := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g5c, sx]
    ihave Hfr := Kfr $$ %(BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc)) Hp Hx8 [Hy8] Hs16 Hs
    · iexists y8; iexact Hy8
    ihave Hfr := xjo14_fr8_close $$ Hfr
    have T := xjo14_cjBo (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb) (pc := pc) (op := op) (p := p) (S := S)
      (s := s1) (k := d - 1) (t := fi.fc.u16 (pc + 1)) hS hsl hcfg hrip r4
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t12]) r10
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t15])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t5]) r2 hb hk (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold xjoGoal at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  simp only [hq3, _root_.decide_false, Bool.false_eq_true, ↓reduceIte] at hrip
  try rw [if_neg (by decide)] at hrip
  ihave ⟨%ps, %hT, Pps, Bk, Kst⟩ := xjo14_sty (pmp := pmp) hk $$ Hst
  rw [show S + 96#64 + 320#64 = S + 0x1a0#64 by bv_omega]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4', show S - 16#64 + 8 + 8 + 416#64 = S + 0x1a0#64 by bv_omega])
  all_goals try mside
  all_goals try pside
  xstep Hc with Bk (v := (BitVec.ofNat 8 (s1.stype.getD (d - 1) 0) : BitVec (8 * 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, g5c, sx])
  all_goals try mside
  all_goals try pside
  have hq : (BitVec.ofNat 8 (s1.stype.getD (d - 1) 0) - 3#8 == 0) = decide (s1.stype.getD (d - 1) 0 = 3) := by
    by_cases h : s1.stype.getD (d - 1) 0 = 3
    · rw [h]; decide
    · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro he
      have h2 : BitVec.ofNat 8 (s1.stype.getD (d - 1) 0) = 3#8 := by bv_omega
      have := congrArg BitVec.toNat h2; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hT] at this; exact h this
  rw [hq] at hzf
  xstep Hc
  ihave Hst := Kst $$ Pps Bk
  by_cases h3s : s1.stype.getD (d - 1) 0 = 3
  · simp only [h3s, _root_.decide_true, ↓reduceIte] at hrip
    rw [if_pos (Or.inr h3s), Jit.xjo14_gb_id 7 _ _ s1 (by simpa using h3s)] at hZ
    subst hZ
    simp only [Jit.jexec_emit, List.length_append] at hzp hzf hbuf hzb
    have r4 : (f .GPR)[4]! = S := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
    have r10 : (f .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      all_goals (apply BitVec.eq_of_toNat_eq; simp)
    ihave Hfr := Kfr $$ %(BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc)) Hp Hx8 [Hy8] Hs16 Hs
    · iexists y8; iexact Hy8
    ihave Hfr := xjo14_fr8_close $$ Hfr
    have T := xjo14_cjB (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb) (pc := pc) (op := op) (p := p) (S := S)
      (s := s1) (t := fi.fc.u16 (pc + 1)) hS hsl hcfg hrip r4
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t12]) r10
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t15])
      hb (by omega) (by omega) (by omega) (by omega)
    unfold xjoGoal at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  simp only [h3s, _root_.decide_false, Bool.false_eq_true, ↓reduceIte] at hrip
  try rw [if_neg (by decide)] at hrip
  rw [if_neg (by rintro (h | h) <;> contradiction)] at hZ
  have g10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp)
  xstep Hc with Hx8 writes (bytesOf 4 (BitVec.ofNat 32 op))
  all_goals try (rw [h4', show S - 16#64 + 8 + 8 + 8#64 = S + 8#64 by bv_omega])
  all_goals try rw [g10]
  all_goals try xji_side
  have g0' : gpr32 f 0 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp)
  xstep Hc
  rw [g0', xjo14_cmpz _ _ (by omega) (by omega)] at hzf
  xstep Hc
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  ihave Hfr := Kfr $$ %(BitVec.ofNat 32 op) Hp Hx8 [Hy8] Hs16 Hs
  · iexists y8; iexact Hy8
  by_cases hq1 : Jit.strategy (xjcIn fi fb) pc = 1
  · simp only [hq1, _root_.decide_true, ↓reduceIte] at hrip
    rw [if_pos hq1] at hZ
    subst hZ
    simp only [Jit.jexec_emit, List.length_append] at hzp hzf hbuf hzb
    have T := xjo14_cjI (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb) (pc := pc) (op := op) (p := p) (S := S)
      (s := s1) (k := d - 1) (t := fi.fc.u16 (pc + 1)) hS hsl hcfg hrip r4
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t5])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t15])
      hb hk (by omega) (by omega) (by omega) (by omega) (by omega)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  simp only [hq1, _root_.decide_false, Bool.false_eq_true, ↓reduceIte] at hrip
  try rw [if_neg (by decide)] at hrip
  rw [if_neg hq1] at hZ
  subst hZ
  simp only [Jit.jexec_emit, Jit.jexec_CALL_M, List.length_append] at hzp hzf hbuf hzb
  have T := xjo14_cjG (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb) (pc := pc) (op := op) (p := p) (S := S)
    (s := s1) (t := fi.fc.u16 (pc + 1)) hS hsl hcfg hrip r4
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t14])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t13])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t3])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t12])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, t15])
    hb (by omega) (by omega) (by omega) (by omega)
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
