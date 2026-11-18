import SafeJITX86.Jit.XJcIterOpEm
import SafeJITX86.Jit.XJcIterHd1
import SafeJITX86.Jit.XJcIterHd2
import SafeJITX86.Jit.XJcIterClr
import SafeJITX86.Sep.InterpCode

/-! # `xji_case` for the binary operators `ADD` … `SNE` (`0x40ce40`): `gen_binop`, fused with a
following conditional jump for the comparisons. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xjo14_genInsn_bin (pc op : Nat) (d : Int) (i : JIn) (s : JS) (hb : 8 ≤ op ∧ op ≤ 26)
    (hfk : ¬ (collectsFeedback op = true ∧ fbAt i pc = 0)) :
    jexec (genInsn pc op d) i s =
      if isCompare op = true ∧ pc + 1 < i.fc.len ∧
          (i.fc.byte (pc + 1) = 34 ∨ i.fc.byte (pc + 1) = 35) ∧ i.tgts.getD (pc + 1) 0 = 0 then
        (opSize (i.fc.byte (pc + 1)), (jexec (setPcMap (pc + 1) (-1)) i
          (jexec (genBinop pc op d (some (i.fc.byte (pc + 1), i.fc.u16 (pc + 1 + 1)))) i s).2).2)
      else (0, (jexec (genBinop pc op d none) i s).2) := by
  have h1 : isBinop op = true := by simp [isBinop, Sep.Op.ADD, Sep.Op.SNE]; omega
  have hcf : collectsFeedback op = true := by simp [collectsFeedback, h1]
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
    true_and, and_true, false_or, or_false, not_false_eq_true, not_true_eq_false]
  split <;> simp [jexec_bind]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo14BinCode : List Byte :=
  [0x41, 0x8d, 0x42, 0xf8, 0x83, 0xf8, 0x12, 0x0f, 0x87, 0x7d, 0x02, 0x00, 0x00, 0x45, 0x39, 0x66,
   0x28, 0x7e, 0x29, 0x41, 0x8d, 0x42, 0xed, 0x83, 0xf8, 0x07, 0x77, 0x20, 0x4d, 0x63, 0xfc, 0x46,
   0x0f, 0xb6, 0x04, 0x3e, 0x41, 0x8d, 0x40, 0xde, 0x83, 0xf8, 0x01, 0x77, 0x0f, 0x49, 0x8b, 0x46,
   0x48, 0x42, 0x80, 0x3c, 0x38, 0x00, 0x0f, 0x84, 0xde, 0x08, 0x00, 0x00, 0x8b, 0x34, 0x24, 0x45,
   0x31, 0xc9, 0x41, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x89, 0xe9, 0x44, 0x89, 0xd2, 0x48, 0x8d, 0x7c,
   0x24, 0x60, 0xe8, 0x39, 0xd5, 0xff, 0xff, 0x8b, 0x84, 0x24, 0x98, 0x01, 0x00, 0x00, 0xe9, 0x7d,
   0xe8, 0xff, 0xff]

def xjo14BinFCode : List Byte :=
  [0x46, 0x0f, 0xb7, 0x4c, 0x3e, 0x01, 0x8b, 0x34, 0x24, 0x89, 0xe9, 0x44, 0x89, 0xd2, 0x48, 0x8d,
   0x7c, 0x24, 0x60, 0x44, 0x89, 0x44, 0x24, 0x08, 0xe8, 0x59, 0xcc, 0xff, 0xff, 0x48, 0x8b, 0x44,
   0x24, 0x78, 0x4c, 0x63, 0x44, 0x24, 0x08, 0x42, 0xc7, 0x04, 0xb8, 0xff, 0xff, 0xff, 0xff, 0x42,
   0x8b, 0x04, 0x85, 0xa0, 0x31, 0x41, 0x00, 0x45, 0x8d, 0x64, 0x04, 0x01, 0x8b, 0x84, 0x24, 0x98,
   0x01, 0x00, 0x00, 0xe9, 0x7e, 0xdf, 0xff, 0xff]

theorem xjo14_bin_code : textCode ⊢ codeAt 0x40ce40#64 xjo14BinCode := textCode_code (by decide +kernel)
theorem xjo14_binf_code : textCode ⊢ codeAt 0x40d75a#64 xjo14BinFCode := textCode_code (by decide +kernel)

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_gen_binop_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The unfused case (`0x40ce7c`): `gen_binop(j, pc, op, d, -1, 0)`. -/
theorem xjo14_bin_nf {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op d : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40ce7c#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op)) (h5 : (g .GPR)[5]! = BitVec.ofNat 64 d)
    (h10 : (g .GPR)[10]! = BitVec.ofNat 64 op) (hop : Jit.isBinop op = true)
    (hpc : pc < fi.fc.len) (hpfb : pc < fb.length) (hpc' : pc < 2 ^ 31)
    (hd : 2 ≤ d) (hds : d ≤ s.stype.length) (hnl : fi.fc.nlocals + d < 2 ^ 20)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc op s
      (0, (Jit.jexec (Jit.genBinop pc op d none) (xjcIn fi fb) s).2) := by
  have hop' : op < 2 ^ 32 := by simp [Jit.isBinop, Sep.Op.SNE] at hop; omega
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo14_bin_code) $$ HR
  unfold xjcPc
  icases Hpc with ⟨Hpc, Hpc4⟩
  rw [ptsN_eq_bytes 4 S]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
  all_goals try rw [h4]
  all_goals try pside
  xstep Hc
  xstep Hc
  have g5 : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [g5] at hgpr
  have g10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h10]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [g10] at hgpr
  xstep Hc
  have e1 := hgpr
  ihave ⟨Hj, Hs8, Hs, Kfr⟩ := xjo5_fr_open 55 (by decide) $$ Hfr
  ihave ⟨Hs54, Hs1⟩ := (slots_split (b := S - 8#64) 54 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (S - 8#64) w0]
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ce97#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, ]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 d := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, ]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have h8c : (f .GPR)[8]!.setWidth 32 = 0xffffffff#32 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xh_gen_binop_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (p := p) (pmp := pmp) (dq := .own 1) (dqf := .own 1) (fi := fi) (fb := fb)
    (i := xjcIn fi fb) (s := s) (pc := pc) (op := op) (d := d) (br := none) hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c rfl rfl hop hpc hpfb hpc'
    hd hds hnl (by simp) hF hl
  rw [h4c, show S - 8#64 - 432 = S - BitVec.ofNat 64 (8 * 55) by bv_omega] at M
  ihave Hj := ptsN_of_bytes $$ Hj
  iapply M $$ HR HΦ Hfn Hs54 Hj Hfb Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs54, Hj, Hfb, Hos, Hst⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c h8c hs8 e1 hcfg hrip h42 M
  ihave ⟨Hn, Hst⟩ := xjo5_ng $$ Hst
  rw [show S + 0x60#64 + 312#64 = S + 0x198#64 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hn (v := BitVec.ofNat 32 (Jit.jexec (Jit.genBinop pc op d none) (xjcIn fi fb) s).2.guards.length)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc
  have hf : ∀ i, i ≠ 0 → (f .GPR)[i]! = G2[i]! := by
    intro i h0
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0)]
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    rw [hf i (by rintro rfl; simp [calleeSaved] at hi), this]
  have q4 : (f .GPR)[4]! = S := by rw [hf 4 (by decide), h4']
  have g0 : gpr32 f 0 = BitVec.ofNat 32
      (Jit.jexec (Jit.genBinop pc op d none) (xjcIn fi fb) s).2.guards.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave Hst := Hst $$ Hn
  ihave Hs := (slots_split (a := S - BitVec.ofNat 64 (8 * 55)) (b := S - 8#64) 54 1 (by bv_omega)).2 $$ [Hs54 H0]
  · iframe
  rw [ptsN_eq_bytes 8 (S + 0x60#64) p]
  ihave Hfr := Kfr $$ Hj Hs8 Hs
  simp only [Nat.add_zero]
  iapply K $$ %f %⟨hcfg, q4, (hcs 14 (by simp [calleeSaved])).trans h14,
    (hcs 13 (by simp [calleeSaved])).trans h13, (hcs 3 (by simp [calleeSaved])).trans h3,
    (hcs 12 (by simp [calleeSaved])).trans h12, .inr (.inl ⟨hrip, g0⟩)⟩ [Hpc Hpc4] Hfr Hos Hfb Hst
  iframe

/-- `pc_map` and the pointer to it in the compiler state. -/
theorem xjo14_st_pmp {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ bytesAt (j + 24#64) rwPerm (bytesOf 8 pmp) ∗
      bytesAt pmp rwPerm (xjI32 (s.pcMap.map (BitVec.ofInt 32))) ∗
      (∀ P : List Int, ⌜P.length = s.pcMap.length⌝ -∗ bytesAt (j + 24#64) rwPerm (bytesOf 8 pmp) -∗
        bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗ xjSt j pmp { s with pcMap := P }) := by
  have e : xjSt j pmp s = iprop(⌜∀ x ∈ s.fix, x.2 < s.pcMap.length⌝ ∗ xjBuf j s.buf ∗
      (ptsN (j + 24#64) (.own 1) rwPerm 8 pmp ∗
        mblock pmp (4 * s.pcMap.length) (xjI32 (s.pcMap.map (BitVec.ofInt 32)))) ∗
      xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
      xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed) := rfl
  rw [e]
  iintro ⟨%hfx, Hb, ⟨Hp8, Hm⟩, Hfx, Hde, Hg, Ht, Hf⟩
  unfold mblock
  icases Hm with ⟨%hm, Hh16, Hpad, Hby⟩
  rw [ptsN_eq_bytes 8 (j + 24#64) pmp]
  iframe Hby Hp8
  iintro %P %hP Hp8 Hby
  have e' : xjSt j pmp { s with pcMap := P } = iprop(⌜∀ x ∈ s.fix, x.2 < P.length⌝ ∗ xjBuf j s.buf ∗
      (ptsN (j + 24#64) (.own 1) rwPerm 8 pmp ∗
        mblock pmp (4 * P.length) (xjI32 (P.map (BitVec.ofInt 32)))) ∗
      xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
      xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed) := rfl
  rw [e']
  isplitr
  · ipureintro; rw [hP]; exact hfx
  isplitl [Hb]
  · iexact Hb
  isplitl [Hp8 Hh16 Hpad Hby]
  · isplitl [Hp8]
    · rw [ptsN_eq_bytes 8 (j + 24#64) pmp]; iexact Hp8
    unfold mblock
    rw [hP]
    isplitr
    · ipureintro
      obtain ⟨a1, a2, a3, a4⟩ := hm
      refine ⟨a1, a2, a3, by simp [xjf_I32_length, hP]⟩
    iframe
  iframe

theorem xjo14_ea (a : BitVec 64) {k : Nat} (_hk : k < 2 ^ 31) :
    a + BitVec.ofNat 64 k <<< 2#2 = a + BitVec.ofNat 64 (4 * k) := by
  rw [BitVec.shiftLeft_eq']; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem xjo14_eb {k : Nat} (hk : k < 45) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k) <<< 2#2 + 4272544#64 = BitVec.ofNat 64 (0x4131a0 + 4 * k) := by
  rw [cs_sext_ofNat (by omega)]
  have key : ∀ x : BitVec 64, x <<< 2#2 + 4272544#64 = 4272544#64 + x * 4#64 := by
    intro x; bv_decide
  rw [key, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 8000000 in
/-- The fused case (`0x40d75a`): `gen_binop(j, pc, op, d, nop, t)`, `pc_map[pc + 1] = -1` and
skipping the conditional jump. -/
theorem xjo14_bin_fu {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op d nop : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d75a#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + 1)) (h5 : (g .GPR)[5]! = BitVec.ofNat 64 d)
    (h10 : (g .GPR)[10]! = BitVec.ofNat 64 op) (h6 : (g .GPR)[6]! = fi.codeP)
    (h15 : (g .GPR)[15]! = BitVec.ofNat 64 (pc + 1)) (h8 : (g .GPR)[8]! = BitVec.ofNat 64 nop)
    (hop : Jit.isBinop op = true) (hcmp : Jit.isCompare op = true) (hs1 : opSize op = 1)
    (hnop : nop = 34 ∨ nop = 35)
    (hpc : pc + 3 < fi.fc.len) (hpfb : pc < fb.length) (hpc' : pc + 3 < 2 ^ 31)
    (hd : 2 ≤ d) (hds : d ≤ s.stype.length) (hnl : fi.fc.nlocals + d < 2 ^ 20)
    (ht : fi.fc.u16 (pc + 1 + 1) < s.pcMap.length) (hpm : pc + 1 < s.pcMap.length)
    (hpl : (Jit.jexec (Jit.genBinop pc op d (some (nop, fi.fc.u16 (pc + 1 + 1)))) (xjcIn fi fb) s).2.pcMap.length
      = s.pcMap.length)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc op s
      (opSize nop, (Jit.jexec (Jit.setPcMap (pc + 1) (-1)) (xjcIn fi fb)
        (Jit.jexec (Jit.genBinop pc op d (some (nop, fi.fc.u16 (pc + 1 + 1)))) (xjcIn fi fb) s).2).2) := by
  have hop' : op < 2 ^ 32 := by simp [Jit.isBinop, Sep.Op.SNE] at hop; omega
  have hu := Jit.xjo5_u16_lt fi.fc (pc + 1 + 1)
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo14_binf_code) $$ HR
  ihave #Hu := xjo5_code_u16 (i := pc + 1 + 1) (by omega) $$ Hfn
  unfold xjcPc
  icases Hpc with ⟨Hpc, Hpc4⟩
  rw [ptsN_eq_bytes 4 S]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1 + 1)))
  all_goals try (rw [h6, h15, show fi.codeP + BitVec.ofNat 64 (pc + 1) + 1#64 =
    fi.codeP + BitVec.ofNat 64 (pc + 1 + 1) by bv_omega])
  all_goals try pside
  xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
  all_goals try rw [h4]
  all_goals try pside
  have g5 : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h5]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [g5] at hgpr
  have g10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h10]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [g10] at hgpr
  xstep Hc
  ihave ⟨Hj, Hs8, Hs, Kfr⟩ := xjo5_fr_open 55 (by decide) $$ Hfr
  ihave ⟨%x8, %y8, Hx8, Hy8⟩ := xji_sl4 $$ Hs8
  have g8 : gpr32 f 8 = BitVec.ofNat 32 nop := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h8]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have hs4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  xstep Hc with Hx8 writes (bytesOf 4 (BitVec.ofNat 32 nop))
  all_goals try rw [h4]
  all_goals try rw [g8]
  all_goals try xji_side
  have e1 := hgpr
  ihave ⟨Hs54, Hs1⟩ := (slots_split (b := S - 8#64) 54 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ Hs1
  rw [ptsN_eq_bytes 8 (S - 8#64) w0]
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d777#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    bv_omega
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 d := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 nop ∧
      (f .GPR)[9]!.setWidth 32 = BitVec.ofNat 32 (fi.fc.u16 (pc + 1 + 1)) := by
    constructor
    · rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h8]
      apply BitVec.eq_of_toNat_eq; simp; try omega
    · rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp; try omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xh_gen_binop_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (p := p) (pmp := pmp) (dq := .own 1) (dqf := .own 1) (fi := fi) (fb := fb)
    (i := xjcIn fi fb) (s := s) (pc := pc) (op := op) (d := d) (br := some (nop, fi.fc.u16 (pc + 1 + 1)))
    hcfg hrip rfl
    (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c rfl rfl hop (by omega) hpfb (by omega)
    hd hds hnl (by
      intro o t h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hcmp, by simp only [Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE]; omega, ht, by omega⟩) hF hl
  rw [h4c, show S - 8#64 - 432 = S - BitVec.ofNat 64 (8 * 55) by bv_omega] at M
  ihave Hj := ptsN_of_bytes $$ Hj
  iapply M $$ HR HΦ Hfn Hs54 Hj Hfb Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs54, Hj, Hfb, Hos, Hst⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  have h15' : (f2 .GPR)[15]! = BitVec.ofNat 64 (pc + 1) := (hk2' 15 (by simp [calleeSaved])).trans h15
  have h12' : (f2 .GPR)[12]! = BitVec.ofNat 64 (pc + 1) := (hk2' 12 (by simp [calleeSaved])).trans h12
  clear hk2 hk1 h6c h7c h4c h2c h1c h8c hs8 e1 hcfg hrip h42 M
  generalize hs' : (Jit.jexec (Jit.genBinop pc op d (some (nop, fi.fc.u16 (pc + 1 + 1)))) (xjcIn fi fb) s).2 = s' at hpl ⊢
  ihave ⟨Hpp, Hpm, Kpm⟩ := xjo14_st_pmp $$ Hst
  rw [show S + 0x60#64 + 24#64 = S + 0x78#64 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hpp (v := pmp)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc with Hx8 (v := BitVec.ofNat 32 nop)
  all_goals try rw [h4']
  all_goals try pside
  have hnl' : nop < 2 ^ 31 := by omega
  ihave ⟨Hx, Kx⟩ := xji_ints_set (p := pmp) (ws := s'.pcMap.map (BitVec.ofInt 32)) (pc + 1) (by simp; omega) $$ Hpm
  obtain ⟨w1, hw1⟩ : ∃ v : BitVec 32, v = 0xffffffff#32 := ⟨_, rfl⟩
  have ea : pmp + G2[15]! <<< 2#2 = pmp + BitVec.ofNat 64 (4 * (pc + 1)) := by
    rw [h15', xjo14_ea _ (by omega)]
  xstep Hc with Hx writes (bytesOf 4 w1)
  all_goals try rw [ea]
  all_goals try (subst hw1; xji_side)
  ihave #Hab := (vb_ab (pm := pm) (op := nop) (by omega)) $$ HR
  ihave %hpmr := rtCtx_pm $$ HR
  have eb := xjo14_eb (k := nop) (by omega)
  xstep Hc with Hab (v := BitVec.ofNat 32 (opArgBytes nop))
  all_goals try rw [eb]
  all_goals try (simpa using hdat.readable hfit hpmr (n := 4) (off := 0) (by simp [bytesOf]))
  all_goals try pside
  have hab2 : opArgBytes nop = 2 := by unfold opArgBytes; rw [if_pos (by omega)]
  have hsn : opSize nop = 3 := by unfold opSize; omega
  xstep Hc
  ihave Hpm := Kx $$ [Hx]
  · subst hw1; iexact Hx
  subst hw1
  rw [xji_m1, ← List.map_set]
  ihave Hst := Kpm $$ %(s'.pcMap.set (pc + 1) (-1)) %(by simp) Hpp Hpm
  simp only [Jit.xjexec_setPcMap]
  ihave ⟨Hn, Hst⟩ := xjo5_ng $$ Hst
  rw [show S + 0x60#64 + 312#64 = S + 0x198#64 by bv_omega]
  xstep Hc with Hn (v := BitVec.ofNat 32 s'.guards.length)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc
  have g12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op + opSize nop) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h12', hab2]
    rw [hs1, hsn]; apply BitVec.eq_of_toNat_eq; simp; omega
  have hf : ∀ i, i ≠ 0 → i ≠ 8 → i ≠ 12 → (f .GPR)[i]! = G2[i]! := by
    intro i h0 h8 h12
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h12),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h8),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0)]
  have hcs : ∀ i ∈ [3, 13, 14], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i (by simp [calleeSaved] at hi ⊢; omega)
    rw [hf i (by simp at hi; omega) (by simp at hi; omega) (by simp at hi; omega), this]
  have q4 : (f .GPR)[4]! = S := by rw [hf 4 (by decide) (by decide) (by decide), h4']
  have g0 : gpr32 f 0 = BitVec.ofNat 32 s'.guards.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave Hst := Hst $$ Hn
  ihave Hs8 := xji_sl4c $$ [Hx8 Hy8]
  · iframe
  ihave Hs := (slots_split (a := S - BitVec.ofNat 64 (8 * 55)) (b := S - 8#64) 54 1 (by bv_omega)).2 $$ [Hs54 H0]
  · iframe
  rw [ptsN_eq_bytes 8 (S + 0x60#64) p]
  ihave Hfr := Kfr $$ Hj Hs8 Hs
  iapply K $$ %f %⟨hcfg, q4, (hcs 14 (by simp)).trans h14,
    (hcs 13 (by simp)).trans h13, (hcs 3 (by simp)).trans h3,
    g12, .inr (.inl ⟨hrip, g0⟩)⟩ [Hpc Hpc4] Hfr Hos Hfb Hst
  iframe
  done

end

end SafeJIT.X86.Sep
