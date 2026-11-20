import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpGG
import SafeJITX86.Jit.XJcIterOpCstH
import SafeJITX86.Jit.XJcIterOpCstT

/-! # `xji_case` for `CONST` (`0x40fe0d`) -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xjo5_genInsn_const0 (pc : Nat) (d : Int) :
    genInsn pc 0 d = (do
      let i ← read
      LI T0 (constVal (i.consts.getD (i.fc.u16 (pc + 1)) 0)).toInt
      storeStack T0 d (xjoCT (i.consts.getD (i.fc.u16 (pc + 1)) 0))
      pure 0) := rfl

theorem xjo5_genInsn_const (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (genInsn pc 0 d) i s = (0,
      let s2 := (jexec (emit 0 1 0x89 11 true 3 (((i.fc.nlocals : Int) + d) * 8)) i
        (jexec (LI 11 (constVal (i.consts.getD (i.fc.u16 (pc + 1)) 0)).toInt) i s).2).2
      { s2 with stype := s2.stype.set d.toNat (xjoCT (i.consts.getD (i.fc.u16 (pc + 1)) 0)),
                ssrc := s2.ssrc.set d.toNat (-1) }) := by
  rw [xjo5_genInsn_const0]
  simp [jexec_bind, jexec_emit, storeStack, stackOff, STORE, T0, R_SLOTS, R11, RBX, -List.getD_eq_getElem?_getD]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoCstMCode : List Byte :=
  [0x48, 0x8d, 0x7c, 0x24, 0x60, 0xbe, 0x0b, 0x00, 0x00, 0x00, 0x89, 0x44, 0x24, 0x08, 0xe8, 0x69,
   0xc4, 0xff, 0xff, 0x48, 0x8b, 0x54, 0x24, 0x60, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6,
   0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x03, 0x6a, 0x14, 0x8d, 0x14,
   0xed, 0x00, 0x00, 0x00, 0x00, 0x52, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x03, 0x48, 0x8d, 0x7c,
   0x24, 0x70, 0xe8, 0x25, 0xbf, 0xff, 0xff]

theorem xjo5_cstm_code : textCode ⊢ codeAt 0x40fe54#64 xjoCstMCode := textCode_code (by decide +kernel)

theorem xjo5_ct_lt (v : BitVec 64) : Jit.xjoCT v < 256 := by
  unfold Jit.xjoCT; split <;> (try split) <;> (try split) <;> decide

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

/-- `LI` on the compiler state. -/
theorem xjo5_li {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {j pmp : Addr}
    {i : Jit.JIn} {s : Jit.JS} {ra : BitVec 64} {d : Nat} {v : Int}
    (hcfg : Cfg f) (hrip : f .RIP = &LI#64)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 312 ≤ (f .GPR)[4]!.toNat)
    (h7 : (f .GPR)[7]! = j) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 d)
    (h2 : (f .GPR)[2]! = BitVec.ofInt 64 v)
    (hd : d < 16) (hv1 : -2 ^ 63 ≤ v) (hv2 : v < 2 ^ 63) (hl : s.buf.length + 16 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 304#64) 38 -∗ xjOs os -∗ xjSt j pmp s -∗
      bytesAt (f .GPR)[4]! rwPerm (bytesOf 8 ra) -∗
      (∀ f', ⌜XRet (f .GPR) (f .GPR)[4]! ra f'⌝ -∗ slots ((f .GPR)[4]! - 304#64) 39 -∗ xjOs os -∗
        xjSt j pmp (Jit.jexec (Jit.LI d v) i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos Hst Hra K
  ihave ⟨Hb, Hst⟩ := xjo5_st_buf $$ Hst
  rw [bytesOf_qword ra]
  iapply li_spec (os := os) (pm := pm) (ra := ra) (dq' := .own 1) (pm' := rwPerm) (E := E) (Φ := Φ)
    hcfg hrip rfl hal hsl h7 h6 h2 hd hv1 hv2 hl $$ HR HΦ Hs Hos Hb Hra
  iintro %f' %hr ⟨Hs, Hos, Hb⟩ Hra
  ihave Hst := Hst $$ %_ Hb
  ihave Hra := xji_slot $$ Hra
  ihave Hs := (slots_split (a := (f .GPR)[4]! - 304#64) (b := (f .GPR)[4]!) 38 1 (by bv_omega)).2 $$ [Hs Hra]
  · iframe
  iapply K $$ %f' %hr Hs Hos
  rw [Jit.jexec_LI]
  iexact Hst


set_option maxHeartbeats 8000000 in
theorem xjo5_const {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 0) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 0 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 0 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 0
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 0 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hTL := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  rw [Jit.xjo5_genInsn_const] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [Jit.jexec_emit, Jit.jexec_LI, List.length_append] at hbuf
  simp only [show (xjcIn fi fb).fc = fi.fc from rfl, show (xjcIn fi fb).consts = fi.consts from rfl] at hbuf ⊢
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, hlo⟩ := hg
  obtain ⟨h11, h2, h7⟩ := hlo (by decide)
  replace hrip : g .RIP = 0x40fe0d#64 := hrip
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -, hcl, -⟩ := xjo5_fnro $$ Hfn
  ihave #Hc := (rtCtx_text.trans xjo5_cstm_code) $$ HR
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, -, -, hd', -, hcst, -⟩ := hi
  simp only [Int.toNat_natCast] at hsz hd' hcst
  simp only [FnCode.effect, hop] at hd'
  rw [hop] at hsz hcst
  have hsz' : pc + 3 ≤ fi.fc.len := hsz
  have hu : fi.fc.u16 (pc + 1) < fi.consts.length := by rw [hcl]; exact hcst rfl
  have hdm : d + 1 ≤ fi.fc.maxStack := by
    simpa [Op.CONST, Op.GET_LOCAL, Op.GET_GLOBAL, Op.POP, Op.SET_LOCAL, Op.SET_GLOBAL] using hd'
  have hms := hwf.2.2.2.1
  have hnl := hwf.2.2.1
  iapply xjo5_csth (E := E) (Φ := Φ) hcfg hrip h11 h14 (by omega) hu $$ HR Hfn
  iintro %f1 %⟨hcfg1, hrip1, hrdx1, hr151, hk1⟩
  generalize hv : fi.consts.getD (fi.fc.u16 (pc + 1)) 0 = v at *
  generalize hG : g .GPR = G0 at *
  generalize hG1 : f1 .GPR = G1 at *
  have g4 : G1[4]! = S := by rw [hk1 4 (by decide) (by decide) (by decide), h4]
  have g0 : G1[0]! = BitVec.ofNat 64 d := by rw [hk1 0 (by decide) (by decide) (by decide), h0]
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := xjo5_fr_open 39 (by decide) $$ Hfr
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨%wl, %wh, Hsl, Hsh⟩ := xjo5_cell4 $$ Hsp
  xstep Hc
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g0]
    apply BitVec.eq_of_toNat_eq; simp
  have hsp0 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = BitVec.ofNat 32 d := ⟨_, rfl⟩
  xstep Hc with Hsl writes (bytesOf 4 w1)
  all_goals try (first | rw [hsp0] | rw [g4])
  all_goals try (rw [hx0]; subst hw1; xjo5_wside)
  all_goals try xjo5_wside
  subst hw1
  ihave ⟨Hs38, H1⟩ := (slots_split (a := S - BitVec.ofNat 64 (8 * 39)) (b := S - 8#64) 38 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%wr, Hr⟩ := xjo5_cell $$ H1
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]
  generalize hF : f .GPR = F1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40fe67#64 := ⟨_, rfl⟩
  xstep Hc with Hr writes (bytesOf 8 ra1)
  all_goals try (rw [hsp]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; try bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 11 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]! = BitVec.ofInt 64 (Jit.constVal v).toInt := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hrdx1,
      BitVec.ofInt_toInt]
  have hkL : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G1[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_li (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra1) (d := 11) (v := (Jit.constVal v).toInt)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide)
    (by have := BitVec.le_toInt (Jit.constVal v); simpa using this)
    (by have := BitVec.toInt_lt (x := Jit.constVal v); simpa using this) (by omega)
  rw [h4c, show S - 8#64 - 304#64 = S - 312#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs38 Hos Hst Hr
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hos Hst
  subst hra1
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G1[i]! := fun i hi => (hk2 i hi).trans (hkL i hi)
  have h4' : (f2 .GPR)[4]! = S := by first | (rw [h42]; bv_omega) | (rw [h42, h4c]; bv_omega)
  clear hk2 hkL h6c h7c h4c h2c eF hcfg hrip h42 M
  have L := xjo5_lay (S := S) 39 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4'])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hrdx2 : (f .GPR)[2]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hb5 : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk2' 5 (by simp [calleeSaved]), hk1 5 (by decide) (by decide) (by decide), h5]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hrdx2])
  all_goals try pside
  xstep Hc
  rw [hb5, xjo5_lea8 _ _ (by omega)] at hgpr
  have eF := hgpr
  have hrdx : (f .GPR)[2]! = BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); rw [show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40fe9b#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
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
  have hk1' : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = G1[i]! := by
    intro i hi h5'
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact absurd rfl h5' | (rw [hgpr, eF, ← this]; simp (disch := decide) only [vector_set!_getElem!_ne])
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals : Int) + (d : Int)) * 8) := by
    rw [show ((fi.fc.nlocals : Int) + (d : Int)) * 8 = (((fi.fc.nlocals + d) * 8 : Nat) : Int) by
      omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.LI 11 (Jit.constVal v).toInt) (xjcIn fi fb) s).2)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8)) (rm := 3)
    (disp := ((fi.fc.nlocals : Int) + (d : Int)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega)
    (by simp only [Jit.jexec_LI, List.length_append]; omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, i ≠ 5 → (f3 .GPR)[i]! = G1[i]! := fun i hi h => (hk3 i hi).trans (hk1' i hi h)
  have h4'' : (f3 .GPR)[4]! = S - 16#64 := by first | (rw [h43]; bv_omega) | (rw [h43, h4c]; bv_omega)
  clear hk3 hk1' h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M hk2' h4' hsp hrdx
  ihave ⟨Hs29, Hs2⟩ := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).1 $$ Hs31
  ihave ⟨Hq1, Hq2⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨%q1, Hq1⟩ := xjo5_cell $$ Hq1
  ihave ⟨%q2, Hq2⟩ := xjo5_cell $$ Hq2
  have h15c : (f3 .GPR)[15]!.setWidth 8 = BitVec.ofNat 8 (Jit.xjoCT v) := by
    rw [hk3' 15 (by simp [calleeSaved]) (by decide)]; exact hr151
  have hk : d < (Jit.jexec (Jit.emit 0 1 137 11 true 3 (((fi.fc.nlocals : Int) + (d : Int)) * 8)) (xjcIn fi fb)
      (Jit.jexec (Jit.LI 11 (Jit.constVal v).toInt) (xjcIn fi fb) s).2).2.stype.length := by
    simp only [Jit.jexec_emit, Jit.jexec_LI]; have := hTL.1
    simp only [show (xjcIn fi fb).fc = fi.fc from rfl] at this; omega
  generalize (Jit.jexec (Jit.emit 0 1 137 11 true 3 (((fi.fc.nlocals : Int) + (d : Int)) * 8)) (xjcIn fi fb)
      (Jit.jexec (Jit.LI 11 (Jit.constVal v).toInt) (xjcIn fi fb) s).2).2 = s2 at *
  iapply (xjo5_cstt (S := S) (pm := pm) hcfg3 hrip3 h4'' h15c (xjo5_ct_lt v) (by omega) hk) $$ HR Hst Hsl Hq1 Hq2
  iintro %f4 %⟨hcfg4, hrip4, h44, hg4, hk4⟩ Hst Hsl Hq1 Hq2
  ihave Hsp := xjo5_uncell4 $$ [Hsl Hsh]
  · iframe
  ihave Hq1 := xjo5_uncell $$ Hq1
  ihave Hq2 := xjo5_uncell $$ Hq2
  ihave Hs2 := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).2 $$ [Hq1 Hq2]
  · iframe
  ihave Hs31 := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).2 $$ [Hs29 Hs2]
  · iframe
  have U := xjo5_unlay (S := S) 39 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  ihave Hfr := Hfr $$ Hp Hsp Hs
  have hcs' : ∀ i ∈ calleeSaved, i ≠ 5 → i ≠ 15 → (f4 .GPR)[i]! = G0[i]! := by
    intro i hi h5' h15'
    refine (hk4 i ?_ ?_ ?_ ?_ ?_).trans ((hk3' i hi h5').trans (hk1 i ?_ ?_ h15')) <;>
      (simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega)
  simp only [Nat.add_zero, Int.toNat_natCast]
  iapply K $$ %f4 %⟨hcfg4, h44, (hcs' 14 (by simp [calleeSaved]) (by decide) (by decide)).trans h14,
    (hcs' 13 (by simp [calleeSaved]) (by decide) (by decide)).trans h13,
    (hcs' 3 (by simp [calleeSaved]) (by decide) (by decide)).trans h3,
    (hcs' 12 (by simp [calleeSaved]) (by decide) (by decide)).trans h12, .inr (.inl ⟨hrip4, hg4⟩)⟩
    Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
