import SafeJITX86.Jit.XJcIterOpEm

/-! # `xji_case` for `SET_GLOBAL` (`0x40fa0e`) and `GET_GLOBAL` -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xjo5_genInsn_sg (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (genInsn pc 7 d) i s = (0, (jexec (emit 0 1 0x89 11 true 12 ((i.fc.u16 (pc + 1) : Int) * 8)) i
      (jexec (emit 0 1 0x8b 11 true 3 (((i.fc.nlocals : Int) + (d - 1)) * 8)) i s).2).2) := by
  simp [genInsn, jexec_bind, collectsFeedback, isBinop, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, jexec_emit,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, loadStack, stackOff, STORE, T0, R_GLOBALS,
    R_SLOTS, R11, R12, RBX]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjo5_lea32 (a d : Nat) (hd : 1 ≤ d) (hd2 : d < 2^16) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.ofNat 32 a) + BitVec.ofNat 64 d + 18446744073709551615#64))) =
    BitVec.ofNat 32 (a + (d - 1)) := by
  have : (18446744073709551615#64) = - 1#64 := by decide
  rw [this, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem xjo5_shl3 (x : Nat) (hx : x < 2^20) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x <<< (3#8 &&& 31#8)) = BitVec.ofNat 64 (x * 8) := by
  have : (3#8 &&& 31#8) = 3#8 := by decide
  rw [this, BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reduceMod, Nat.reducePow]
  omega

variable [G : EngineGS]

def xjoSgCode : List Byte :=
  [0x48, 0x8b, 0x44, 0x24, 0x60, 0x4c, 0x89, 0x5c, 0x24, 0x08, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x31,
   0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00,
   0x00, 0x00, 0x8b, 0x40, 0x14, 0x8d, 0x44, 0x28, 0xff, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48,
   0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x79, 0xc3, 0xff, 0xff, 0x4c, 0x8b, 0x5c, 0x24, 0x18, 0x41, 0xb9,
   0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00, 0xba,
   0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x41, 0x0f, 0xb7, 0x03, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x0c,
   0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8, 0x45, 0xc3, 0xff, 0xff, 0x8b, 0x84, 0x24,
   0xb8, 0x01, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x20, 0xe9, 0x95, 0xf1, 0xff, 0xff]

theorem xjo5_sg_code : textCode ⊢ codeAt 0x40fa0e#64 xjoSgCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo5_sg {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 7) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 7 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 7 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 7
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 7 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hbl := Jit.xjo5_len_le pc 7 d (xjcIn fi fb) n
  rw [Jit.xjo5_genInsn_sg] at hbuf hbl ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [Jit.jexec_emit, List.length_append] at hbuf hbl
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by decide)
  replace hrip : g .RIP = 0x40fa0e#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  ihave #Hc := (rtCtx_text.trans xjo5_sg_code) $$ HR
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, hpop, hdm, -, -, -, -, hgl, -, -⟩ := hi
  simp only [Int.toNat_natCast] at hsz hpop hdm hgl
  simp only [FnCode.effect, hop] at hpop
  rw [hop] at hsz hgl
  have hgl' : fi.fc.u16 (pc + 1) < 4096 := hgl (.inr rfl)
  have hsz' : pc + 3 ≤ fi.fc.len := hsz
  have hd1 : 1 ≤ d := by simpa [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL] using hpop
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := xjo5_fr_open 33 (by decide) $$ Hfr
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨%w8, Hsp⟩ := xjo5_cell $$ Hsp
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hp (v := p)
  all_goals try rw [h4]
  all_goals try pside
  xstep Hc with Hsp writes (bytesOf 8 G0[11]!)
  all_goals try rw [h4]
  all_goals try mside
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have eN := hgpr
  xstep Hc
  have hlea : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self, h5]
    exact xjo5_lea32 _ _ hd1 (by omega)
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hlea]
    exact xjo5_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); rw [show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fa47#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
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
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 11 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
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
    (ra := ra1) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)) (rm := 3)
    (disp := (((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra1
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h42 M
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 33 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 40#64 + 16#64 = S - 24#64 by bv_omega, show S - 40#64 + 24#64 = S - 16#64 by bv_omega]
  ihave ⟨Hs16, Hs8⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hz
  ihave ⟨%wd, Hd⟩ := xjo5_cell $$ Hs16
  ihave ⟨%we, He⟩ := xjo5_cell $$ Hs8
  ihave #Hu := xjo5_code_u16 (i := pc + 1) (by omega) $$ Hfn
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hsp (v := G0[11]!)
  all_goals try (rw [h4']; rw [show S - 16#64 + 24#64 = S + 8#64 by bv_omega])
  all_goals try pside
  have eR := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals try rw [h11]
  all_goals try pside
  have hu16 := Jit.xjo5_u16_lt fi.fc (pc + 1)
  have hz : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.u16 (pc + 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hz]
    exact xjo5_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 (fi.fc.u16 (pc + 1) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); rw [show S - 16#64 - 8 = S - 24#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (12#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 40#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40fa7b#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 11 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 (fi.fc.u16 (pc + 1) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((xjcIn fi fb).fc.u16 (pc + 1) : Int) * 8) := by
    rw [show ((xjcIn fi fb).fc.u16 (pc + 1) : Int) * 8 = ((fi.fc.u16 (pc + 1) * 8 : Nat) : Int) by
      simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8))
      (xjcIn fi fb) s).2)
    (ra := ra2) (va := 12#64) (vd := BitVec.ofNat 64 (fi.fc.u16 (pc + 1) * 8)) (rm := 12)
    (disp := ((xjcIn fi fb).fc.u16 (pc + 1) : Int) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega) (by simp only [Jit.jexec_emit, List.length_append]; omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega,
    show S - 40#64 + 16#64 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have h4'' : (f3 .GPR)[4]! = S - 32#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M hk2' h4' hsp hrax hz
  generalize (Jit.jexec (Jit.emit 0 1 0x89 11 true 12 (((xjcIn fi fb).fc.u16 (pc + 1) : Int) * 8)) (xjcIn fi fb)
    (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8))
      (xjcIn fi fb) s).2).2 = s2
  ihave ⟨Hn, Hst⟩ := xjo5_ng $$ Hst
  rw [show S + 0x60#64 + 312#64 = S + 0x198#64 by bv_omega]
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Hn (v := BitVec.ofNat 32 s2.guards.length)
  all_goals try (rw [h4'']; rw [show S - 32#64 + 440#64 = S + 0x198#64 by bv_omega])
  all_goals try pside
  have e3 := hgpr
  xstep Hc
  xstep Hc
  have hcs : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk3' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4'']; bv_omega
  have g0 : gpr32 f 0 = BitVec.ofNat 32 s2.guards.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave Hst := Hst $$ Hn
  ihave Hd := xjo5_uncell $$ Hd
  ihave He := xjo5_uncell $$ He
  ihave Hz := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).2 $$ [Hd He]
  · iframe
  have U := xjo5_unlay (S := S) 33 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  rw [show S - 40#64 + 24#64 = S - 16#64 by bv_omega] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  ihave Hsp := xjo5_uncell $$ Hsp
  ihave Hfr := Hfr $$ Hp Hsp Hs
  simp only [Nat.add_zero, show (xjcIn fi fb).fc = fi.fc from rfl]
  iapply K $$ %f %⟨hcfg, q4, (hcs 14 (by simp [calleeSaved])).trans h14,
    (hcs 13 (by simp [calleeSaved])).trans h13, (hcs 3 (by simp [calleeSaved])).trans h3,
    (hcs 12 (by simp [calleeSaved])).trans h12, .inr (.inl ⟨hrip, g0⟩)⟩ Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
