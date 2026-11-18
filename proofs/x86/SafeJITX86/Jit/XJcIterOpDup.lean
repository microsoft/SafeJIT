import SafeJITX86.Jit.XJcIterOpDupT

/-! # `xji_case` for `DUP` (`0x40c867`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xjo5_genInsn_dup (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (genInsn pc 2 d) i s = (0,
      let s2 := (jexec (emit 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + d) * 8)) i
        (jexec (emit 0 1 0x8b 11 true 3 (((i.fc.nlocals : Int) + (d - 1)) * 8)) i s).2).2
      { s2 with stype := s2.stype.set d.toNat (s2.stype.getD (d - 1).toNat 0),
                ssrc := s2.ssrc.set d.toNat (s2.ssrc.getD (d - 1).toNat (-1)) }) := by
  simp [genInsn, jexec_bind, collectsFeedback, isBinop, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, jexec_emit,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, loadStack, storeStack, stackOff, STORE, LOAD, T0,
    R_GLOBALS, R_SLOTS, R11, R12, RBX, AT_UNKNOWN]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjo5_leam1 (a b : Nat) (hb : 1 ≤ b) (h : a + b < 2 ^ 20) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.ofNat 32 a) + BitVec.ofNat 64 b + 18446744073709551615#64))) =
    BitVec.ofNat 32 (a + b - 1) := by
  have e : BitVec.setWidth 64 (BitVec.ofNat 32 a) + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b - 1) + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [e]
  have e2 : ∀ y : BitVec 64, y + 1#64 + 18446744073709551615#64 = y := by intro y; bv_decide
  rw [e2]
  apply BitVec.eq_of_toNat_eq; simp

variable [G : EngineGS]

def xjoDupCode : List Byte :=
  [0x48, 0x8b, 0x54, 0x24, 0x60, 0x89, 0x44, 0x24, 0x08, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x31, 0xf6,
   0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0x8b, 0x52, 0x14, 0x8d,
   0x54, 0x2a, 0xff, 0xc1, 0xe2, 0x03, 0x52, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x03, 0x48, 0x8d,
   0x7c, 0x24, 0x70, 0xe8, 0x21, 0xc0, 0xff, 0xff, 0x48, 0x8b, 0x54, 0x24, 0x70, 0xb9, 0x89, 0x00,
   0x00, 0x00, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00,
   0x03, 0x6a, 0x14, 0x8d, 0x14, 0xed, 0x00, 0x00, 0x00, 0x00, 0x52, 0xba, 0x01, 0x00, 0x00, 0x00,
   0x6a, 0x03, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8, 0xea, 0xbf, 0xff, 0xff, 0x8b,
   0x44, 0x24, 0x28]

theorem xjo5_dup_code : textCode ⊢ codeAt 0x40c867#64 xjoDupCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo5_dup {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 2) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 2 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 2 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 2
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 2 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hbl := Jit.xjo5_len_le pc 2 d (xjcIn fi fb) n
  have hTL := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  rw [Jit.xjo5_genInsn_dup] at hbuf hbl ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [Jit.jexec_emit, List.length_append] at hbuf hbl
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  replace hrip : g .RIP = 0x40c867#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  ihave #Hc := (rtCtx_text.trans xjo5_dup_code) $$ HR
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, hpop, -, hd', -, -, -, -, -, -⟩ := hi
  simp only [Int.toNat_natCast] at hsz hd' hpop
  simp [FnCode.effect, hop, Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL,
    Op.JMP_IF_FALSE, Op.JMP_IF_TRUE, Op.RETURN, Op.DUP] at hd' hpop
  have hd1 : 1 ≤ d := hpop
  have hdm : d + 1 ≤ fi.fc.maxStack := by omega
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := xjo5_fr_open 33 (by decide) $$ Hfr
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨%wl, %wh, Hsl, Hsh⟩ := xjo5_cell4 $$ Hsp
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4]; rw [show S + 96#64 = S + 0x60#64 by rfl])
  all_goals try pside
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0]
    apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = BitVec.ofNat 32 d := ⟨_, rfl⟩
  xstep Hc with Hsl writes (bytesOf 4 w1)
  all_goals try (rw [h4])
  all_goals try (rw [hx0]; subst hw1; xjo5_wside)
  all_goals try xjo5_wside
  subst hw1
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hrdx : (f .GPR)[2]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hrdx])
  all_goals try pside
  xstep Hc
  have hz : gpr32 f 2 = BitVec.ofNat 32 (fi.fc.nlocals + d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h5]
    exact xjo5_leam1 _ _ hd1 (by omega)
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  xstep Hc
  have hrdx : (f .GPR)[2]! = BitVec.ofNat 64 ((fi.fc.nlocals + d - 1) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hz]
    exact xjo5_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + d - 1) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); rw [show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c89f#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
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
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + d - 1) * 8)).setWidth 32 =
      BitVec.ofInt 32 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8) := by
    rw [show (((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8 = (((fi.fc.nlocals + d - 1) * 8 : Nat) : Int) by
      simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra1) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + d - 1) * 8)) (rm := 3)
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
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4']; rw [show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  have eR := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hrdx2 : (f .GPR)[2]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hb5 : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk2' 5 (by simp [calleeSaved]), h5]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hrdx2])
  all_goals try pside
  xstep Hc
  rw [hb5, xjo5_lea8 _ _ (by omega)] at hgpr
  have eF := hgpr
  have hrdx : (f .GPR)[2]! = BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); rw [show S - 16#64 - 8 = S - 40#64 + 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 40#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40c8d6#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 11 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h5'
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl h5' | (rw [hgpr, eF, ← this]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8)).setWidth 32 =
      BitVec.ofInt 32 ((((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8) := by
    rw [show (((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8 = (((fi.fc.nlocals + d) * 8 : Nat) : Int) by
      simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) (xjcIn fi fb) s).2)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8)) (rm := 3)
    (disp := (((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega) (by simp only [Jit.jexec_emit, List.length_append]; omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, i ≠ 5 → (f3 .GPR)[i]! = G0[i]! := fun i hi h => (hk3 i hi).trans (hk1 i hi h)
  have h4'' : (f3 .GPR)[4]! = S - 32#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M hk2' h4' hsp hrdx
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Hsl (v := BitVec.ofNat 32 d)
  all_goals try (rw [h4'']; rw [show S - 32#64 + 40#64 = S + 8#64 by bv_omega])
  all_goals try xjo5_wside
  have hcs : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h5'
    have := hk3' i hi h5'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h5' | simp (disch := decide) only [vector_set!_getElem!_ne]
  have q4 : (f .GPR)[4]! = S - 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']
  have q0 : (f .GPR)[0]! = BitVec.setWidth 64 (BitVec.ofNat 32 d) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have hk : d < (Jit.jexec (Jit.emit 0 1 137 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8)) (xjcIn fi fb)
    (Jit.jexec (Jit.emit 0 1 139 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) (xjcIn fi fb) s).2).2.stype.length := by
    simp only [Jit.jexec_emit]; have := hTL.1; simp only [show (xjcIn fi fb).fc = fi.fc from rfl] at this; omega
  generalize (Jit.jexec (Jit.emit 0 1 137 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8)) (xjcIn fi fb)
    (Jit.jexec (Jit.emit 0 1 139 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) (xjcIn fi fb) s).2).2 = s2 at *
  iapply (xjo5_dupt (S := S) (pm := pm) hcfg hrip q4 q0 hd1 (by omega) hk) $$ HR Hst
  iintro %f4 %⟨hcfg4, hrip4, h44, hg4, hk4⟩ Hst
  ihave Hsp := xjo5_uncell4 $$ [Hsl Hsh]
  · iframe
  have U := xjo5_unlay (S := S) 33 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  ihave Hfr := Hfr $$ Hp Hsp Hs
  have hcs' : ∀ i ∈ calleeSaved, i ≠ 5 → (f4 .GPR)[i]! = G0[i]! := by
    intro i hi h5'
    refine (hk4 i ?_ ?_ ?_ ?_).trans (hcs i hi h5') <;>
      (simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega)
  have ed : ((d : Int) - 1).toNat = d - 1 := by omega
  simp only [Nat.add_zero, show (xjcIn fi fb).fc = fi.fc from rfl, Int.toNat_natCast, ed]
  iapply K $$ %f4 %⟨hcfg4, h44, (hcs' 14 (by simp [calleeSaved]) (by decide)).trans h14,
    (hcs' 13 (by simp [calleeSaved]) (by decide)).trans h13, (hcs' 3 (by simp [calleeSaved]) (by decide)).trans h3,
    (hcs' 12 (by simp [calleeSaved]) (by decide)).trans h12, .inr (.inl ⟨hrip4, hg4⟩)⟩ Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
