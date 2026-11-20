import SafeJITX86.Jit.XJcIterOpUnDblU5

/-! # `xji_case`, unary operators with double feedback, `TONUM` (`0x410610` with `op = TONUM`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

theorem xjo15_tonum_eq (t k : Nat) (i : JIn) (s : JS) (ht : ¬ (t = 1 ∨ t = 2)) :
    (jexec (xbUnTonum t (k : Int)) i s).2 =
      (jexec (deoptIf (some 7)) i
        { (jexec (emit 0 0 0x81 7 false 11 0) i (jexec (tagOf 0) i
            (jexec (emit 0 1 0x8b 0 true 3 (((i.fc.nlocals : Int) + k) * 8)) i s).2).2).2 with
          buf := (jexec (emit 0 0 0x81 7 false 11 0) i (jexec (tagOf 0) i
            (jexec (emit 0 1 0x8b 0 true 3 (((i.fc.nlocals : Int) + k) * 8)) i s).2).2).2.buf ++
            [0xf9#8, 0xff#8, 0#8, 0#8] }).2 := by
  have h1 : t ≠ AT_INT := fun h => ht (.inl h)
  have h2 : t ≠ AT_DOUBLE := fun h => ht (.inr h)
  simp only [xbUnTonum, h1, h2, _root_.or_false, if_false, jexec_bind, loadStack, LOAD, stackOff,
    ALUI, TAG_INT, ALU_CMP, T0, R11, RAX, R_SLOTS, RBX, CC_A, jexec_read]
  simp [jexec_bind, jexec_emit, jexec_tagOf, le32]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]

theorem xjo15_shl3 (x : Nat) (hx : x < 2^20) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x <<< (3#8 &&& 31#8)) = BitVec.ofNat 64 (x * 8) := by
  have : (3#8 &&& 31#8) = 3#8 := by decide
  rw [this, BitVec.shiftLeft_eq']
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reduceMod, Nat.reducePow]
  omega

theorem xjo15_jbe (t : Nat) (ht : t < 256) :
    (BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 t - 1#32))).usubOverflow 1#8) = 1#1 ∨
      BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 t - 1#32)) - 1#8 == 0) = 1#1) ↔
    (t = 1 ∨ t = 2) := by
  have H : ∀ t, t < 256 →
      ((BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 t - 1#32))).usubOverflow 1#8) = 1#1 ∨
        BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.ofNat 32 t - 1#32)) - 1#8 == 0) = 1#1) ↔
      (t = 1 ∨ t = 2)) := by decide +kernel
  exact H t ht

set_option maxHeartbeats 16000000 in
/-- `0x410610` for `op = TONUM`: skip if the operand is known a number, else `load_stack`, the tag
check and `deopt_if`. -/
theorem xjo15_tP {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x410610#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (h10 : (g .GPR)[10]! = BitVec.ofNat 64 op)
    (h1 : (g .GPR)[1]! = pmp) (h8 : (g .GPR)[8]! = p)
    (hop : op = 30) (hnx : pc + opSize op < 2 ^ 32) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hg0 : s.guards = []) (hl : s.buf.length + 300 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.xbUnTonum (s.stype.getD k 0) (k : Int)) (xjcIn fi fb) s).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo15_tn_code) $$ HR
  ihave ⟨%ps, %hT, Pps, Bk, Kst⟩ := xjo14_sty (pmp := pmp) hk $$ Hst
  rw [show S + 0x60#64 + 320#64 = S + 0x1a0#64 by bv_omega]
  generalize hG : g .GPR = G0 at *
  have g10 : gpr32 g 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hG, h10]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  xstep Hc
  rw [g10, hop, if_neg (by decide)] at hrip
  clear hzf hcf
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4])
  all_goals try mside
  all_goals try pside
  xstep Hc with Bk (v := (BitVec.ofNat 8 (s.stype.getD k 0) : BitVec (8 * 1)))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h5])
  all_goals try mside
  all_goals try pside
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (s.stype.getD k 0) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    have hT' : s.stype[k]?.getD 0 < 256 := by simpa using hT
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  rw [g0] at hgpr
  xstep Hc
  xstep Hc
  simp only [Functions.RAX] at hrip
  simp (disch := decide) only [vector_set!_getElem!_self] at hrip
  have hcs : ∀ i, i ≠ 0 → (f .GPR)[i]! = G0[i]! := by
    intro i h0; rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0)]
  ihave Hst := Kst $$ Pps Bk
  by_cases h12s : s.stype.getD k 0 = 1 ∨ s.stype.getD k 0 = 2
  · rw [if_pos ((xjo15_jbe _ hT).2 h12s)] at hrip
    have e : (Jit.jexec (Jit.xbUnTonum (s.stype.getD k 0) (k : Int)) (xjcIn fi fb) s).2 = s := by
      simp only [Jit.xbUnTonum, Jit.AT_INT, Jit.AT_DOUBLE, if_pos h12s, Jit.jexec_pure]
    rw [e]
    ihave Hfr := xjo14_fr8_close $$ Hfr
    iapply K $$ %f %⟨hcfg, by rw [hcs 4 (by decide), h4], by rw [hcs 14 (by decide), h14],
      by rw [hcs 13 (by decide), h13], by rw [hcs 3 (by decide), h3],
      by rw [hcs 12 (by decide), h12, Nat.add_zero],
      .inr (.inr (.inr (.inl ⟨hrip, by rw [hcs 1 (by decide), h1], hg0⟩)))⟩ Hpc Hfr Hos Hfb Hst
  rw [if_neg (fun h => h12s ((xjo15_jbe _ hT).1 h))] at hrip
  rw [Jit.xjo15_tonum_eq _ _ _ _ h12s]
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  ihave #Hnl := xjo5_nlocals $$ Hfn
  have hs4 : (f .GPR)[4]! = S := by rw [hcs 4 (by decide), h4]
  have hs8 : (f .GPR)[8]! = p := by rw [hcs 8 (by decide), h8]
  clear hzf hcf
  xstep Hc with H8 (v := BitVec.ofNat 32 k)
  all_goals try rw [h4]
  all_goals try xji_side
  have g0 : gpr32 f 0 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs8])
  all_goals try (rw [hcs 8 (by decide), h8])
  all_goals try (rw [h8])
  all_goals try pside
  rw [g0] at hgpr
  xstep Hc
  xstep Hc
  have hlea : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hlea]
    exact xjo15_shl3 _ (by omega)
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hrax' : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hlea]
    exact xjo15_shl3 _ (by omega)
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax']); rw [show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x41065e#64 := ⟨_, rfl⟩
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
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)).setWidth 32 =
      BitVec.ofInt 32 ((((xjcIn fi fb).fc.nlocals : Int) + (k : Int)) * 8) := by
    rw [show (((xjcIn fi fb).fc.nlocals : Int) + (k : Int)) * 8 = (((fi.fc.nlocals + k) * 8 : Nat) : Int) by
      simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra1) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)) (rm := 3)
    (disp := (((xjcIn fi fb).fc.nlocals : Int) + (k : Int)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra1
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  ihave Hfr := Kfr $$ Hp H8 Hs
  have hel := xp_emitB_len 0 1 0x8b 0 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + (k : Int)) * 8)
  have T := xjo15_tB (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := op)
    (S := S) (p := p) (pc := pc) (fi := fi) (v := BitVec.ofNat 32 k)
    (s := (Jit.jexec (Jit.emit 0 1 0x8b 0 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + (k : Int)) * 8))
      (xjcIn fi fb) s).2)
    hS hsl hcfg2 hrip2 (by rw [h42]; bv_omega)
    (by rw [hk2' 14 (by decide), h14]) (by rw [hk2' 13 (by decide), h13]) (by rw [hk2' 3 (by decide), h3])
    (by rw [hk2' 12 (by decide), h12]) hnx
    (by rw [Jit.jexec_emit]; simp; omega) (by rw [Jit.jexec_emit, hg0]; decide)
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
