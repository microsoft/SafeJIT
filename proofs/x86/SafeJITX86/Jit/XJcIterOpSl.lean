import SafeJITX86.Jit.XJcIterOpSlT
import SafeJITX86.Jit.XJcIterOpGL

/-! # `xji_case` for `SET_LOCAL` (`0x40faff`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xjo5_genInsn_sl (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (genInsn pc 5 d) i s = (0,
      let s2 := (jexec (emit 0 1 0x89 11 true 3 ((i.fc.u16 (pc + 1) : Int) * 8)) i
        (jexec (emit 0 1 0x8b 11 true 3 (((i.fc.nlocals : Int) + (d - 1)) * 8)) i s).2).2
      { s2 with
        ssrc := (List.range s2.ssrc.length).map fun (k : Nat) =>
          if (k : Int) < d - 1 ∧ s2.ssrc.getD k (-1) = (i.fc.u16 (pc + 1) : Int) then -1 else s2.ssrc.getD k (-1)
        ltype := s2.ltype.set (i.fc.u16 (pc + 1)) (s2.stype.getD (d - 1).toNat 0) }) := by
  simp [genInsn, jexec_bind, collectsFeedback, isBinop, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, jexec_emit,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, loadStack, storeStack, stackOff, STORE, LOAD, T0,
    R_GLOBALS, R_SLOTS, R11, R12, RBX, AT_UNKNOWN, localOff]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Opening `jit_compile`'s frame with the spill slots at `S + 8`, `S + 16` and `S + 24`. -/
theorem xjo5_fr_open3 {S : Addr} {f : Regs} {p : Addr} (m : Nat) (hm : m ≤ 257) :
    xjcFr0 S f p ⊢ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) ∗ slots (S + 8#64) 1 ∗ slots (S + 16#64) 1 ∗
      slots (S + 24#64) 1 ∗ slots (S - BitVec.ofNat 64 (8 * m)) m ∗
      (bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S + 8#64) 1 -∗ slots (S + 16#64) 1 -∗
        slots (S + 24#64) 1 -∗ slots (S - BitVec.ofNat 64 (8 * m)) m -∗ xjcFr0 S f p) := by
  have e := slots_split_top (a := S - 2056#64) (b := S - BitVec.ofNat 64 (8 * m)) (k := 257) m hm
    (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)
  have e2 := slots_split (a := S + 8#64) (b := S + 16#64) 1 10 (by bv_omega)
  have e3 := slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)
  have e4 := slots_split (a := S + 24#64) (b := S + 32#64) 1 8 (by bv_omega)
  unfold xjcFr0 xjcFr1
  iintro ⟨Ha, Hs, Hp, Hr⟩
  ihave ⟨Hs1, Hs2⟩ := e.1 $$ Hs
  ihave ⟨Ha1, Ha2⟩ := e2.1 $$ Ha
  ihave ⟨Hb1, Hb2⟩ := e3.1 $$ Ha2
  ihave ⟨Hc1, Hc2⟩ := e4.1 $$ Hb2
  rw [ptsN_eq_bytes]
  iframe Hs2 Hp Ha1 Hb1 Hc1
  iintro Hp Ha1 Hb1 Hc1 Hs2
  isplitl [Ha1 Hb1 Hc1 Hc2]
  · iapply e2.2; iframe Ha1; iapply e3.2; iframe Hb1; iapply e4.2; iframe
  isplitl [Hs1 Hs2]
  · iapply e.2; iframe
  iframe

def xjoSlCode : List Byte :=
  [0x48, 0x8b, 0x54, 0x24, 0x60, 0x44, 0x8d, 0x55, 0xff, 0x89, 0x44, 0x24, 0x18, 0x31, 0xf6, 0x44,
   0x89, 0xd0, 0x45, 0x0f, 0xb7, 0x3b, 0x44, 0x89, 0x54, 0x24, 0x08, 0x41, 0xb9, 0x01, 0x00, 0x00,
   0x00, 0x03, 0x42, 0x14, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x89,
   0xc2, 0x44, 0x89, 0x7c, 0x24, 0x10, 0xc1, 0xe2, 0x03, 0x52, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a,
   0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0x76, 0xc2, 0xff, 0xff, 0x42, 0x8d, 0x14, 0xfd, 0x00,
   0x00, 0x00, 0x00, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x52, 0x41, 0xb8, 0x0b, 0x00,
   0x00, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x03, 0x48, 0x8d,
   0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8, 0x46, 0xc2, 0xff, 0xff, 0x44, 0x8b, 0x54, 0x24, 0x28,
   0x48, 0x83, 0xc4, 0x20, 0x44, 0x8b, 0x5c, 0x24, 0x10, 0x8b, 0x44, 0x24, 0x18]

theorem xjo5_sl_code : textCode ⊢ codeAt 0x40faff#64 xjoSlCode := textCode_code (by decide +kernel)

theorem xjo5_dm1 (d : Nat) (h1 : 1 ≤ d) (h2 : d < 2 ^ 15) :
    BitVec.setWidth 32 (BitVec.ofNat 64 d + 18446744073709551615#64) = BitVec.ofNat 32 (d - 1) := by
  have e : BitVec.ofNat 64 d = BitVec.ofNat 64 (d - 1) + 1#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [e, show BitVec.ofNat 64 (d - 1) + 1#64 + 18446744073709551615#64 = BitVec.ofNat 64 (d - 1) by bv_decide]
  apply BitVec.eq_of_toNat_eq; simp

theorem xjo5_shl8 (a b : Nat) (h : a + b < 2 ^ 20) :
    BitVec.setWidth 64 ((BitVec.ofNat 32 a + BitVec.ofNat 32 b) <<< (3#8 &&& 31#8)) = BitVec.ofNat 64 ((b + a) * 8) := by
  rw [show (3#8 &&& 31#8) = 3#8 by decide, BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_add,
    Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
  omega

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo5_sl {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 5) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 5 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 5 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 5
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 5 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hbl := Jit.xjo5_len_le pc 5 d (xjcIn fi fb) n
  have hTL := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  rw [Jit.xjo5_genInsn_sl] at hbuf hbl ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [Jit.jexec_emit, List.length_append] at hbuf hbl
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by decide)
  replace hrip : g .RIP = 0x40faff#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  ihave #Hc := (rtCtx_text.trans xjo5_sl_code) $$ HR
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, hpop, hdm, -, -, -, hloc, -, -, -⟩ := hi
  simp only [Int.toNat_natCast] at hsz hpop hdm hloc
  simp only [FnCode.effect, hop] at hpop
  rw [hop] at hsz hloc
  have hloc' : fi.fc.u16 (pc + 1) < fi.fc.nlocals := hloc (.inr rfl)
  have hsz' : pc + 3 ≤ fi.fc.len := hsz
  have hd1 : 1 ≤ d := by simpa [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL] using hpop
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  have hd2 : d < 2 ^ 15 := by omega
  have hu16 := Jit.xjo5_u16_lt fi.fc (pc + 1)
  ihave ⟨Hp, Hsp, Hsp2, Hsp3, Hs, Hfr⟩ := xjo5_fr_open3 33 (by decide) $$ Hfr
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave #Hu := xjo5_code_u16 (i := pc + 1) (by omega) $$ Hfn
  ihave ⟨%wl, %wh, Hsl, Hsh⟩ := xjo5_cell4 $$ Hsp
  ihave ⟨%wl2, %wh2, Hdl, Hdh⟩ := xjo5_cell4 $$ Hsp2
  ihave ⟨%wl3, %wh3, Hel, Heh⟩ := xjo5_cell4 $$ Hsp3
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4]; rw [show S + 96#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  xstep Hc
  rw [h5, xjo5_dm1 d hd1 hd2] at hgpr
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0]
    apply BitVec.eq_of_toNat_eq; simp
  have h4F : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have eU := hgpr
  generalize hF0 : f .GPR = F0 at *
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = BitVec.ofNat 32 d := ⟨_, rfl⟩
  xstep Hc with Hel writes (bytesOf 4 w1)
  all_goals try (rw [h4F])
  all_goals try (rw [hx0]; subst hw1; xjo5_wside)
  all_goals try xjo5_wside
  subst hw1
  xstep Hc
  have hx10a : gpr32 f 10 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, eU, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx10a] at hgpr
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, eU, h11])
  all_goals try pside
  have hx10 : gpr32 f 10 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, eU, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hr15 : (f .GPR)[15]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have h4G : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4F]
  have hrdx : (f .GPR)[2]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, eU, vector_set!_getElem!_self]
  have hx0' : gpr32 f 0 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have eV := hgpr
  generalize hF1 : f .GPR = F1 at *
  obtain ⟨w2, hw2⟩ : ∃ w : BitVec 32, w = BitVec.ofNat 32 (d - 1) := ⟨_, rfl⟩
  xstep Hc with Hsl writes (bytesOf 4 w2)
  all_goals try (rw [h4G])
  all_goals try (rw [hx10]; subst hw2; xjo5_wside)
  all_goals try xjo5_wside
  subst hw2
  xstep Hc
  have hx0b : gpr32 f 0 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, eV, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hrdx])
  all_goals try pside
  rw [hx0b] at hgpr
  xstep Hc
  xstep Hc
  have hx0c : gpr32 f 0 = BitVec.ofNat 32 (d - 1) + BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx0c] at hgpr
  obtain ⟨w3, hw3⟩ : ∃ w : BitVec 32, w = BitVec.ofNat 32 (fi.fc.u16 (pc + 1)) := ⟨_, rfl⟩
  have hx15 : gpr32 f 15 = w3 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hr15]
    subst hw3; apply BitVec.eq_of_toNat_eq; simp
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4G]
  xstep Hc with Hdl writes (bytesOf 4 w3)
  all_goals try (rw [h4G])
  all_goals try (rw [hx15]; xjo5_wside)
  all_goals try xjo5_wside
  subst hw3
  have hx2 : gpr32 f 2 = BitVec.ofNat 32 (d - 1) + BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx2, xjo5_shl8 _ _ (by omega)] at hgpr
  have hrdx1 : (f .GPR)[2]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have hsp1 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4G]
  have hr15a : (f .GPR)[15]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hr15]
  have hk0 : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eV, eU]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h15' | simp (disch := decide) only [vector_set!_getElem!_ne]
  have h6a : (f .GPR)[6]! = 0#64 := by
    rw [hgpr, eV]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h8a : (f .GPR)[8]! = 11#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h9a : (f .GPR)[9]! = 1#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h1a : (f .GPR)[1]! = 139#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hx2 hx15 hsp hx0c hx0b hx0' hx10a hx10 hrdx
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  have eF := hgpr
  generalize hF : f .GPR = F2 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)))
  all_goals try (rw [hsp1]; (try rw [hrdx1]); rw [show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp1, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fb4a#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp1, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp1]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp1]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h6a]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h1a]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 11 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h8a]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h9a]; rfl
  have h15c : (f .GPR)[15]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr15a
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    have := hk0 i hi h15'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h15' | simp (disch := decide) only [vector_set!_getElem!_ne]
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
  have hk2' : ∀ i ∈ calleeSaved, i ≠ 15 → (f2 .GPR)[i]! = G0[i]! := fun i hi h => (hk2 i hi).trans (hk1 i hi h)
  have hr15' : (f2 .GPR)[15]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := (hk2 15 (by simp [calleeSaved])).trans h15c
  have h4' : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h42 M h15c
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 33 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have hrdx : (f .GPR)[2]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hr15']
    exact xjo5_lea8l _ (by omega)
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  have eF := hgpr
  generalize hF : f .GPR = F3 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 (fi.fc.u16 (pc + 1) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); rw [show S - 16#64 - 8 = S - 40#64 + 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 40#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40fb7a#64 := ⟨_, rfl⟩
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
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 11 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h15c : (f .GPR)[15]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hr15'
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    have := hk2' i hi h15'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl h15' | (rw [hgpr, eF, ← this]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have hvd : (BitVec.ofNat 64 (fi.fc.u16 (pc + 1) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((xjcIn fi fb).fc.u16 (pc + 1) : Int) * 8) := by
    rw [show (((xjcIn fi fb).fc.u16 (pc + 1) : Int) * 8) = ((fi.fc.u16 (pc + 1) * 8 : Nat) : Int) by
      simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) (xjcIn fi fb) s).2)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 (fi.fc.u16 (pc + 1) * 8)) (rm := 3)
    (disp := ((xjcIn fi fb).fc.u16 (pc + 1) : Int) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega) (by simp only [Jit.jexec_emit, List.length_append]; omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, i ≠ 15 → (f3 .GPR)[i]! = G0[i]! := fun i hi h => (hk3 i hi).trans (hk1 i hi h)
  have hr15'' : (f3 .GPR)[15]! = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := (hk3 15 (by simp [calleeSaved])).trans h15c
  have h4'' : (f3 .GPR)[4]! = S - 32#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M hk2' h4' hsp hrdx h15c hr15'
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Hsl (v := BitVec.ofNat 32 (d - 1))
  all_goals try (rw [h4'']; rw [show S - 32#64 + 40#64 = S + 8#64 by bv_omega])
  all_goals try xjo5_wside
  xstep Hc
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']; bv_omega
  xstep Hc with Hdl (v := BitVec.ofNat 32 (fi.fc.u16 (pc + 1)))
  all_goals try (rw [h4'', show S - 32#64 + 32#64 + 16#64 = S + 16#64 by bv_omega])
  all_goals try xjo5_wside
  xstep Hc with Hel (v := BitVec.ofNat 32 d)
  all_goals try (rw [h4'', show S - 32#64 + 32#64 + 24#64 = S + 24#64 by bv_omega])
  all_goals try xjo5_wside
  have hcs : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    have := hk3' i hi h15'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h15' | simp (disch := decide) only [vector_set!_getElem!_ne]
  have q4' : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']; bv_omega
  have q0 : (f .GPR)[0]! = BitVec.setWidth 64 (BitVec.ofNat 32 d) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have q11 : (f .GPR)[11]! = BitVec.setWidth 64 (BitVec.ofNat 32 (fi.fc.u16 (pc + 1))) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q10 : gpr32 f 10 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have q5 : (f .GPR)[5]! = BitVec.ofNat 64 d := by
    rw [hcs 5 (by simp [calleeSaved]) (by decide), h5]
  have q15 : gpr32 f 15 = BitVec.ofNat 32 (fi.fc.u16 (pc + 1)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hr15'']
    apply BitVec.eq_of_toNat_eq; simp
  have hk : d ≤ (Jit.jexec (Jit.emit 0 1 137 11 true 3 (((xjcIn fi fb).fc.u16 (pc + 1) : Int) * 8)) (xjcIn fi fb)
    (Jit.jexec (Jit.emit 0 1 139 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) (xjcIn fi fb) s).2).2.stype.length := by
    simp only [Jit.jexec_emit]; have := hTL.1; simp only [show (xjcIn fi fb).fc = fi.fc from rfl] at this; omega
  have hl : fi.fc.u16 (pc + 1) < (Jit.jexec (Jit.emit 0 1 137 11 true 3 (((xjcIn fi fb).fc.u16 (pc + 1) : Int) * 8)) (xjcIn fi fb)
    (Jit.jexec (Jit.emit 0 1 139 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) (xjcIn fi fb) s).2).2.ltype.length := by
    simp only [Jit.jexec_emit]; have := hTL.2.2; simp only [show (xjcIn fi fb).fc = fi.fc from rfl] at this; omega
  generalize (Jit.jexec (Jit.emit 0 1 137 11 true 3 (((xjcIn fi fb).fc.u16 (pc + 1) : Int) * 8)) (xjcIn fi fb)
    (Jit.jexec (Jit.emit 0 1 139 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) (xjcIn fi fb) s).2).2 = s2 at *
  ihave #Hc2 := (rtCtx_text.trans xjo5_slt_code) $$ HR
  iapply (xjo5_slt (S := S) (pmp := pmp) hcfg hrip q4' q0 q11 q10 q5 q15 hd1 (by omega) (by omega) hk hl) $$ Hc2 Hst
  iintro %f4 %⟨hcfg4, hrip4, hg4, hk4⟩ Hst
  ihave Hsp := xjo5_uncell4 $$ [Hsl Hsh]
  · iframe
  ihave Hsp2 := xjo5_uncell4 $$ [Hdl Hdh]
  · iframe
  ihave Hsp3 := xjo5_uncell4 $$ [Hel Heh]
  · iframe
  have U := xjo5_unlay (S := S) 33 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  ihave Hfr := Hfr $$ Hp Hsp Hsp2 Hsp3 Hs
  have hcs' : ∀ i ∈ calleeSaved, i ≠ 15 → (f4 .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    refine (hk4 i ?_ ?_ ?_ ?_).trans (hcs i hi h15') <;>
      (simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega)
  have h44 : (f4 .GPR)[4]! = S := (hk4 4 (by decide) (by decide) (by decide) (by decide)).trans q4'
  have hdt : ((d : Int) - 1).toNat = d - 1 := by omega
  simp only [Nat.add_zero, show (xjcIn fi fb).fc = fi.fc from rfl, hdt]
  unfold xjoSlSrc
  iapply K $$ %f4 %⟨hcfg4, h44, (hcs' 14 (by simp [calleeSaved]) (by decide)).trans h14,
    (hcs' 13 (by simp [calleeSaved]) (by decide)).trans h13, (hcs' 3 (by simp [calleeSaved]) (by decide)).trans h3,
    (hcs' 12 (by simp [calleeSaved]) (by decide)).trans h12, .inr (.inl ⟨hrip4, hg4⟩)⟩ Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
