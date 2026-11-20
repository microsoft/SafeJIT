import SafeJITX86.Jit.XJcIterOpD2T
import SafeJITX86.Jit.XJcIterOpDup

/-! # `xji_case`: one iteration of the `DUP2` loop (`0x40fcb8`)

`LOAD T0, slot(k - 2); STORE slot(k), T0`, then the type/source copy (`xjo5_d2t`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- Copy operand stack slot `a` to slot `b` (one half of `DUP2`). -/
def xjoD2 (i : JIn) (a b : Int) (s : JS) : JS :=
  let s2 := (jexec (emit 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + b) * 8)) i
    (jexec (emit 0 1 0x8b 11 true 3 (((i.fc.nlocals : Int) + a) * 8)) i s).2).2
  { s2 with stype := s2.stype.set b.toNat (s2.stype.getD a.toNat 0),
            ssrc := s2.ssrc.set b.toNat (s2.ssrc.getD a.toNat (-1)) }

theorem xjo5_genInsn_dup2 (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (genInsn pc 3 d) i s = (0, xjoD2 i (d - 1) (d + 1) (xjoD2 i (d - 2) d s)) := by
  simp [genInsn, jexec_bind, collectsFeedback, isBinop, Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP,
    Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, jexec_emit,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.NEG, Sep.Op.DEC, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, loadStack, storeStack, stackOff, STORE, LOAD, T0,
    R_GLOBALS, R_SLOTS, R11, R12, RBX, AT_UNKNOWN, xjoD2]

theorem xjo5_d2_buf (i : JIn) (a b : Int) (s : JS) :
    (xjoD2 i a b s).buf.length = s.buf.length +
      (emitB 0 1 0x8b 11 true 3 (((i.fc.nlocals : Int) + a) * 8)).length +
      (emitB 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + b) * 8)).length := by
  simp [xjoD2, jexec_emit]; omega

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjo5_lea2 (a b : Nat) (hb : 2 ≤ b) (h : a + b < 2 ^ 20) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 b + BitVec.setWidth 64 (BitVec.ofNat 32 a) + 18446744073709551614#64))) =
    BitVec.ofNat 32 (a + b - 2) := by
  have e : BitVec.ofNat 64 b + BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 (a + b - 2) + 2#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  rw [e]
  have e2 : ∀ y : BitVec 64, y + 2#64 + 18446744073709551614#64 = y := by intro y; bv_decide
  rw [e2]
  apply BitVec.eq_of_toNat_eq; simp

variable [G : EngineGS]

def xjoD2Code : List Byte :=
  [0x48, 0x8b, 0x44, 0x24, 0x60, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00,
   0x00, 0x31, 0xf6, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x8b, 0x40, 0x14,
   0x41, 0x8d, 0x44, 0x07, 0xfe, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70,
   0xe8, 0xd3, 0xc0, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24, 0x70, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31,
   0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0x8b, 0x48, 0x14,
   0x44, 0x01, 0xf9, 0x41, 0x83, 0xc7, 0x01, 0x89, 0xc8, 0xb9, 0x89, 0x00, 0x00, 0x00, 0xc1, 0xe0,
   0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8, 0x97, 0xc0, 0xff,
   0xff]

theorem xjo5_d2_code : textCode ⊢ codeAt 0x40fcb8#64 xjoD2Code := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo5_d2it {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {s : Jit.JS} {j : Nat} {a b : Int}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fcb8#64) (h4 : (f .GPR)[4]! = S)
    (h5 : (f .GPR)[5]! = BitVec.ofNat 64 j) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 j)
    (hj1 : 2 ≤ j) (hj2 : j < 2 ^ 15) (hnl : fi.fc.nlocals ≤ 65535)
    (ha : a = (j : Int) - 2) (hb : b = (j : Int)) (hk : j < s.stype.length)
    (hbuf : (Jit.xjoD2 (xjcIn fi fb) a b s).buf.length < 2 ^ 27) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      slots (S - 264#64) 33 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40fd50#64 ∧ (f' .GPR)[4]! = S ∧ (f' .GPR)[5]! = BitVec.ofNat 64 (j + 1) ∧
          (f' .GPR)[15]! = BitVec.ofNat 64 (j + 1) ∧
          ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 15 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S - 264#64) 33 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp (Jit.xjoD2 (xjcIn fi fb) a b s) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst ha hb
  have hbl := Jit.xjo5_d2_buf (xjcIn fi fb) ((j : Int) - 2) j s
  unfold Jit.xjoD2 at hbuf ⊢
  simp only [Jit.jexec_emit, List.length_append] at hbuf
  iintro #HR #HΦ #Hfn Hp Hs Hos Hst K
  ihave #Hc := (rtCtx_text.trans xjo5_d2_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  generalize hG : f .GPR = G0 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4]; rw [show S + 96#64 = S + 0x60#64 by rfl])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hrax : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hrax])
  all_goals try pside
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + j - 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h15]
    exact xjo5_lea2 _ _ hj1 (by omega)
  xstep Hc
  rw [hx0, xjo5_shl3 _ (by omega)] at hgpr
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + j - 2) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + j - 2) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); rw [show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fced#64 := ⟨_, rfl⟩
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
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + j - 2) * 8)).setWidth 32 =
      BitVec.ofInt 32 ((((xjcIn fi fb).fc.nlocals : Int) + ((j : Int) - 2)) * 8) := by
    rw [show (((xjcIn fi fb).fc.nlocals : Int) + ((j : Int) - 2)) * 8 = (((fi.fc.nlocals + j - 2) * 8 : Nat) : Int) by
      simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra1) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + j - 2) * 8)) (rm := 3)
    (disp := (((xjcIn fi fb).fc.nlocals : Int) + ((j : Int) - 2)) * 8)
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
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hrax2 : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hrax2])
  all_goals try pside
  have hx1 : gpr32 f 1 = BitVec.ofNat 32 fi.fc.nlocals := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hx15 : gpr32 f 15 = BitVec.ofNat 32 j := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk2' 15 (by simp [calleeSaved]), h15]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx1, hx15] at hgpr
  have hx15b : gpr32 f 15 = BitVec.ofNat 32 j := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk2' 15 (by simp [calleeSaved]), h15]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx15b] at hgpr
  have hx1b : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + j) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx1b] at hgpr
  xstep Hc
  have hx0b : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + j) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  rw [hx0b, xjo5_shl3 _ (by omega)] at hgpr
  have eF := hgpr
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + j) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  have h15c : (f .GPR)[15]! = BitVec.ofNat 64 (j + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + j) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); rw [show S - 16#64 - 8 = S - 40#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 40#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40fd29#64 := ⟨_, rfl⟩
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
  have h15d : (f .GPR)[15]! = BitVec.ofNat 64 (j + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15c
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl h15' | (rw [hgpr, eF, ← this]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + j) * 8)).setWidth 32 =
      BitVec.ofInt 32 ((((xjcIn fi fb).fc.nlocals : Int) + (j : Int)) * 8) := by
    rw [show (((xjcIn fi fb).fc.nlocals : Int) + (j : Int)) * 8 = (((fi.fc.nlocals + j) * 8 : Nat) : Int) by
      simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.emit 0 1 0x8b 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((j : Int) - 2)) * 8)) (xjcIn fi fb) s).2)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + j) * 8)) (rm := 3)
    (disp := (((xjcIn fi fb).fc.nlocals : Int) + (j : Int)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega) (by simp only [Jit.jexec_emit, List.length_append]; omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, i ≠ 15 → (f3 .GPR)[i]! = G0[i]! := fun i hi h => (hk3 i hi).trans (hk1 i hi h)
  have h15e : (f3 .GPR)[15]! = BitVec.ofNat 64 (j + 1) := (hk3 15 (by simp [calleeSaved])).trans h15d
  have h4'' : (f3 .GPR)[4]! = S - 32#64 := by rw [h43]; bv_omega
  have h5e : (f3 .GPR)[5]! = BitVec.ofNat 64 j := by
    rw [hk3' 5 (by simp [calleeSaved]) (by decide), h5]
  have hk' : j < (Jit.jexec (Jit.emit 0 1 137 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + (j : Int)) * 8)) (xjcIn fi fb)
    (Jit.jexec (Jit.emit 0 1 139 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((j : Int) - 2)) * 8)) (xjcIn fi fb) s).2).2.stype.length := by
    simp only [Jit.jexec_emit]; exact hk
  have hjt : ((j : Int) - 2).toNat = j - 2 := by omega
  simp only [Int.toNat_natCast, hjt]
  generalize (Jit.jexec (Jit.emit 0 1 137 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + (j : Int)) * 8)) (xjcIn fi fb)
    (Jit.jexec (Jit.emit 0 1 139 11 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((j : Int) - 2)) * 8)) (xjcIn fi fb) s).2).2 = s2 at *
  iapply (xjo5_d2t (S := S) (pm := pm) hcfg3 hrip3 h4'' h5e hj1 hj2 hk') $$ HR Hst
  iintro %f4 %⟨hcfg4, hrip4, h44, h54, hk4⟩ Hst
  have U := xjo5_unlay (S := S) 33 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  iapply K $$ %f4 %⟨hcfg4, hrip4, h44, h54, (hk4 15 (by decide) (by decide) (by decide) (by decide)).trans h15e, ?_⟩ Hp Hs Hos Hst
  intro i hi h5' h15'
  rw [hk4 i (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega)
    (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega)
    (by simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega) h5',
    hk3' i hi h15']

end

end SafeJIT.X86.Sep
