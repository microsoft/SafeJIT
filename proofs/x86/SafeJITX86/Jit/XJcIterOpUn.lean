import SafeJITX86.Jit.XJcIterOpCond5

/-! # `xji_case` for the unary operators `NEG` … `DEC` (27–32, `0x410340` → `0x4105ca`): `genUnop`

The common prefix (the `strategy` call and the four-way split) is proved here; the four strategy
branches are stated as `xjo14UnInt`, `xjo14UnBool`, `xjo14UnDbl` and `xjo14UnGen` and taken as
hypotheses of `xjo14_un`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xjo14_genInsn_un (pc op : Nat) (d : Int) (i : JIn) (s : JS) (hb : 27 ≤ op ∧ op ≤ 32)
    (hfk : ¬ (collectsFeedback op = true ∧ fbAt i pc = 0)) :
    jexec (genInsn pc op d) i s = (0, (jexec (genUnop pc op d) i s).2) := by
  have h1 : isBinop op = false := by simp [isBinop, Sep.Op.ADD, Sep.Op.SNE]; omega
  have hcf : collectsFeedback op = true := by
    simp [collectsFeedback, Sep.Op.NEG, Sep.Op.DEC]; omega
  have hfk' : ¬ fbAt i pc = 0 := fun e => hfk ⟨hcf, e⟩
  have hs : opSize op = 1 := by unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  have hn : ¬ (op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 33 ∨
    op = 34 ∨ op = 35 ∨ op = 36 ∨ op = 37 ∨ op = 38 ∨ op = 39 ∨ op = 40 ∨ op = 41 ∨ (42 ≤ op ∧ op ≤ 44)) := by
    omega
  simp only [not_or] at hn
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7, n33, n34, n35, n36, n37, n38, n39, n40, n41, n42⟩ := hn
  simp only [genInsn, jexec_bind, jexec_read, hcf, hfk', hs, h1, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP,
    Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, n0, n1, n2, n3, n4, n5, n6, n7, n33, n34, n35,
    n36, n37, n38, n39, n40, n41, n42, and_false, false_and, if_false, if_true, ite_false, ite_true,
    true_and, and_true, false_or, or_false, not_false_eq_true, not_true_eq_false, Bool.false_eq_true]
  simp [jexec_bind]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo14UnCode : List Byte :=
  [0x4c, 0x8b, 0x44, 0x24, 0x60, 0x8b, 0x14, 0x24, 0x44, 0x8d, 0x5d, 0xff, 0x48, 0x89, 0x4c, 0x24,
   0x10, 0x44, 0x89, 0x5c, 0x24, 0x08, 0x49, 0x63, 0xeb, 0x49, 0x8b, 0x70, 0x50, 0x49, 0x8b, 0x78,
   0x20, 0xe8, 0xc0, 0xb3, 0xff, 0xff, 0x48, 0x8b, 0x4c, 0x24, 0x10, 0x83, 0xf8, 0x01, 0x0f, 0x84,
   0xa4, 0x06, 0x00, 0x00, 0x83, 0xf8, 0x03, 0x0f, 0x84, 0xba, 0x07, 0x00, 0x00, 0x83, 0xf8, 0x02,
   0x0f, 0x85, 0x5a, 0x05, 0x00, 0x00]

theorem xjo14_un_code : textCode ⊢ codeAt 0x4105ca#64 xjo14UnCode := textCode_code (by decide +kernel)

theorem xjo14_ja26 (op : Nat) (h : 27 ≤ op ∧ op ≤ 32) :
    BitVec.ofBool ((BitVec.ofNat 32 (op - 8)).usubOverflow 18#32) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 (op - 8) - 18#32 == 0) = 0#1 := by
  rw [xjo14_ja]
  simp only [BitVec.toNat_ofNat]
  omega

theorem xjo14_dec64 (d : Nat) (h1 : 1 ≤ d) (h2 : d < 2 ^ 31) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 d + 18446744073709551615#64)) =
      BitVec.ofNat 64 (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega]
  bv_omega

theorem xjo14_dec32 (d : Nat) (h1 : 1 ≤ d) (h2 : d < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 d + 18446744073709551615#64))) =
      BitVec.ofNat 32 (d - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega]
  bv_omega

section
variable [HG : HeapGS]

/-- A strategy branch of `genUnop` at `tgt`, entered with `P (strategy pc)`: the registers after
`strategy` returned (`r8 = fn`, `rbp = r11 = d - 1`, `rcx = pc_map`, `rsi = fb`, `eax = strategy`),
and the spill at `S + 8` holding `d - 1`. -/
def xjo14UnBr (tgt : BitVec 64) (P : Nat → Prop) : Prop :=
  ∀ {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc op d : Nat},
    S.toNat % 16 = 0 → 2056 ≤ S.toNat → fb.length = fi.fc.len →
    pc < fi.fc.len → fi.fc.byte pc = op → (27 ≤ op ∧ op ≤ 32) → fi.fc.depthAt pc = (d : Int) →
    ¬ (Jit.collectsFeedback op = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0) →
    (Jit.jexec (Jit.genUnop pc op d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27 →
    P (Jit.strategy (xjcIn fi fb) pc) →
    Cfg g → g .RIP = tgt → (g .GPR)[4]! = S → (g .GPR)[14]! = p →
    (g .GPR)[13]! = BitVec.ofNat 64 pc → (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1) →
    (g .GPR)[12]! = BitVec.ofNat 64 (pc + 1) →
    (g .GPR)[5]! = BitVec.ofNat 64 (d - 1) → (g .GPR)[11]! = BitVec.ofNat 64 (d - 1) →
    (g .GPR)[1]! = pmp → (g .GPR)[8]! = p → (g .GPR)[6]! = fi.fbP →
    (g .GPR)[10]! = BitVec.ofNat 64 op → (g .GPR)[15]! = BitVec.ofNat 64 op →
    gpr32 g 0 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) →
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 (d - 1))
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (0, (Jit.jexec (Jit.genUnop pc op d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2)

/-- `S_INT` (`0x410ca2`). -/
def xjo14UnInt : Prop := xjo14UnBr 0x410ca2#64 (· = 1)
/-- `S_BOOL` (`0x410dc1`). -/
def xjo14UnBool : Prop := xjo14UnBr 0x410dc1#64 (· = 3)
/-- `S_DOUBLE` (`0x410610`). -/
def xjo14UnDbl : Prop := xjo14UnBr 0x410610#64 (· = 2)
/-- Any other strategy (`0x410b6a`): the `H_UNOP` helper call. -/
def xjo14UnGen : Prop := xjo14UnBr 0x410b6a#64 (fun s => s ≠ 1 ∧ s ≠ 3 ∧ s ≠ 2)

variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_strategy_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- **`NEG` … `DEC`** (`0x410340` → `0x4105ca`): `genUnop`, from its four strategy branches. -/
theorem xjo14_un {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc op d : Nat}
    (HI : xjo14UnInt) (HB : xjo14UnBool) (HD : xjo14UnDbl) (HG : xjo14UnGen)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hfb : fb.length = fi.fc.len)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = op) (hb : 27 ≤ op ∧ op ≤ 32)
    (hd : fi.fc.depthAt pc = (d : Int))
    (hfk : ¬ (Jit.collectsFeedback op = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0))
    (hbuf : (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc op d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc op
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc op d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  unfold xjo14UnInt xjo14UnBr at HI
  unfold xjo14UnBool xjo14UnBr at HB
  unfold xjo14UnDbl xjo14UnBr at HD
  unfold xjo14UnGen xjo14UnBr at HG
  rw [Jit.xjo14_genInsn_un pc op d _ _ hb hfk] at hbuf ⊢
  simp only at hbuf
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by omega)
  replace hrip : g .RIP = 0x410340#64 := by
    rw [hrip, xjo14_jt op (by omega) (by omega)]
  have hs1 : opSize op = 1 := by
    simp only [opSize, opArgBytes]; rw [if_neg (by omega), if_neg (by omega)]
  rw [hs1] at h12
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
  have hms := hwf.2.2.2.1
  ihave #Hc := (rtCtx_text.trans xjo14_bin_code) $$ HR
  ihave #Hc2 := (rtCtx_text.trans xjo14_un_code) $$ HR
  ihave ⟨#Hcp, #Hfp, #Hcode⟩ := xjo14_fn_cf $$ Hfn
  ihave ⟨Hp, Hs8, Hs16, Hs, Kfr⟩ := xjo14_fr_open2 1 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 1) = 8#64 from rfl]
  ihave ⟨%x8, %y8, Hx8, Hy8⟩ := xji_sl4 $$ Hs8
  ihave ⟨%w16, Hs16⟩ := xjo5_cell $$ Hs16
  ihave ⟨%wc, Hcc⟩ := xjo5_cell $$ Hs
  unfold xjcPc
  icases Hpc with ⟨Hpc, Hpa⟩
  rw [ptsN_eq_bytes 4 S]
  generalize hG : g .GPR = G0 at *
  xstep Hc
  have ga : gpr32 f 0 = BitVec.ofNat 32 (op - 8) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h10]
    exact xjo14_ga op (by omega)
  xstep Hc
  xstep Hc
  have hr : f .RIP = 0x4105ca#64 := by
    rw [hrip, ga, if_pos (xjo14_ja26 op hb)]
  have hk0 : ∀ k, k ≠ 0 → (f .GPR)[k]! = G0[k]! := by
    intro k hk; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  have q4 : (f .GPR)[4]! = S := by rw [hk0 4 (by decide), h4]
  have q14 : (f .GPR)[14]! = p := by rw [hk0 14 (by decide), h14]
  have q13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by rw [hk0 13 (by decide), h13]
  have q3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by rw [hk0 3 (by decide), h3]
  have q12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by rw [hk0 12 (by decide), h12]
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 d := by rw [hk0 5 (by decide), h5]
  have q1 : (f .GPR)[1]! = pmp := by rw [hk0 1 (by decide), h1]
  have q10 : (f .GPR)[10]! = BitVec.ofNat 64 op := by rw [hk0 10 (by decide), h10]
  have q15 : (f .GPR)[15]! = BitVec.ofNat 64 op := by rw [hk0 15 (by decide), h15]
  clear hk0 ga hrip hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc2 with Hp (v := p)
  all_goals try rw [q4]
  all_goals try pside
  xstep Hc2 with Hpc (v := BitVec.ofNat 32 pc)
  all_goals try rw [q4]
  all_goals try pside
  xstep Hc2
  have g4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  have g1 : (f .GPR)[1]! = pmp := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q1]
  have g11r : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (G1[5]! + 18446744073709551615#64))) =
      BitVec.ofNat 32 (d - 1) := by
    rw [q5]; exact xjo14_dec32 d hd1 (by omega)
  xstep Hc2 with Hs16 writes (bytesOf 8 pmp)
  all_goals try rw [q4]
  all_goals try rw [q1]
  all_goals try mside
  have g11b : gpr32 f 11 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact g11r
  xstep Hc2 with Hx8 writes (bytesOf 4 (BitVec.ofNat 32 (d - 1)))
  all_goals try rw [q4]
  all_goals try rw [g11b]
  all_goals try xji_side
  have g11c : gpr32 f 11 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact g11r
  xstep Hc2
  rw [g11c, xjo14_sx _ (by omega)] at hgpr
  rw [ptsN_eq_bytes 8 (p + 80#64) fi.fbP, ptsN_eq_bytes 8 (p + 32#64) fi.codeP]
  xstep Hc2 with Hfp (v := fi.fbP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  xstep Hc2 with Hcp (v := fi.codeP)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have e1 := hgpr
  have h4s : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by rw [h4s]; rfl
  generalize hG2 : f .GPR = G2 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4105f0#64 := ⟨_, rfl⟩
  xstep Hc2 with Hcc writes (bytesOf 8 ra1)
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
  have r4 : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  have hP : ∀ k, k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 4 → k ≠ 7 → (f2 .GPR)[k]! = G2[k]! := by
    intro k a b c d' e; rw [hpres k a b c d' e, hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm d')]
  have r8 : (f2 .GPR)[8]! = p := by
    rw [hP 8 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r6 : (f2 .GPR)[6]! = fi.fbP := by
    rw [hP 6 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (d - 1) := by
    rw [hP 5 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have r11 : (f2 .GPR)[11]! = BitVec.ofNat 64 (d - 1) := by
    rw [hP 11 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, q5]
    exact xjo14_dec64 d hd1 (by omega)
  have r14 : (f2 .GPR)[14]! = p := by
    rw [hP 14 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, q14]
  have r13 : (f2 .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hP 13 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, q13]
  have r3 : (f2 .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hP 3 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, q3]
  have r12 : (f2 .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hP 12 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, q12]
  have r10 : (f2 .GPR)[10]! = BitVec.ofNat 64 op := by
    rw [hP 10 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, q10]
  have r15 : (f2 .GPR)[15]! = BitVec.ofNat 64 op := by
    rw [hP 15 (by decide) (by decide) (by decide) (by decide) (by decide), e1]
    simp (disch := decide) only [vector_set!_getElem!_ne, q15]
  clear hP M hk2 hpres
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc2 with Hs16 (v := pmp)
  all_goals try rw [r4]
  all_goals try pside
  ihave Hs16 := xjo5_uncell $$ Hs16
  ihave Hfr := Kfr $$ %(BitVec.ofNat 32 (d - 1)) Hp Hx8 [Hy8] Hs16 Hcc
  · iexists y8; iexact Hy8
  rw [← xjo14_pc_eq]
  ihave Hpc := xjo14_pc_mk $$ [Hpc Hpa]
  · iframe
  have hslt := Jit.xjo14_strat_lt (xjcIn fi fb) pc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) := (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hst0)
  xstep Hc2
  rw [g0, xjo14_cmpz _ _ (by omega) (by omega)] at hzf
  xstep Hc2
  by_cases hq1 : Jit.strategy (xjcIn fi fb) pc = 1
  · simp only [hq1, _root_.decide_true, ↓reduceIte] at hrip
    have T := HI (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
      (n := n) (pc := pc) (op := op) (d := d) (p := p) (S := S)
      hS hsl hfb hn hop hb hd hfk hbuf hq1 hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r5])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r11])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r8])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r6])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r10])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r15])
      (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hst0)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  simp only [hq1, _root_.decide_false, Bool.false_eq_true, ↓reduceIte] at hrip
  try rw [if_neg (by decide)] at hrip
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) := (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hst0)
  xstep Hc2
  rw [g0, xjo14_cmpz _ _ (by omega) (by omega)] at hzf
  xstep Hc2
  by_cases hq3 : Jit.strategy (xjcIn fi fb) pc = 3
  · simp only [hq3, _root_.decide_true, ↓reduceIte] at hrip
    have T := HB (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
      (n := n) (pc := pc) (op := op) (d := d) (p := p) (S := S)
      hS hsl hfb hn hop hb hd hfk hbuf hq3 hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r5])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r11])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r8])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r6])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r10])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r15])
      (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hst0)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  simp only [hq3, _root_.decide_false, Bool.false_eq_true, ↓reduceIte] at hrip
  try rw [if_neg (by decide)] at hrip
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (Jit.strategy (xjcIn fi fb) pc) := (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hst0)
  xstep Hc2
  rw [g0, xjo14_cmpz _ _ (by omega) (by omega)] at hzf
  xstep Hc2
  by_cases hq2 : Jit.strategy (xjcIn fi fb) pc = 2
  · simp only [hq2, _root_.decide_true, ↓reduceIte] at hrip
    try rw [if_neg (by decide)] at hrip
    have T := HD (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
      (n := n) (pc := pc) (op := op) (d := d) (p := p) (S := S)
      hS hsl hfb hn hop hb hd hfk hbuf hq2 hcfg hrip
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r4])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r14])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r13])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r3])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r12])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r5])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r11])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r8])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r6])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r10])
      (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r15])
      (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hst0)
    unfold xjoGoal8 at T
    iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
  simp only [hq2, _root_.decide_false, Bool.false_eq_true, ↓reduceIte] at hrip
  try rw [if_pos (by decide)] at hrip
  have T := HG (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fi := fi) (fb := fb)
    (n := n) (pc := pc) (op := op) (d := d) (p := p) (S := S)
    hS hsl hfb hn hop hb hd hfk hbuf ⟨hq1, hq3, hq2⟩ hcfg hrip
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r4])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r14])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r13])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r3])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r12])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r5])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r11])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_self])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r8])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r6])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r10])
    (by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, r15])
      (by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hst0)
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
