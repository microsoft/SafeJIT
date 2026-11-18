import SafeJITX86.Jit.XJcIterOpUnDblW

/-! # `xji_case`, unary operators with double feedback: the shared tail (`0x40daaa`)

`canon_nan(j)`, `store_stack(j, RAX, k, AT_DOUBLE)` and back to the loop's tail. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem xjo15_stEq (k t : Nat) (i : JIn) (s : JS) :
    (jexec (storeStack RAX (k : Int) t) i s).2 =
      { (jexec (emit 0 1 0x89 0 true 3 (((i.fc.nlocals : Int) + (k : Int)) * 8)) i s).2 with
        stype := s.stype.set k t, ssrc := s.ssrc.set k (-1) } := by
  simp [storeStack, STORE, stackOff, jexec_bind, jexec_emit, R_SLOTS, RBX, RAX]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xjo15_relay {S : Addr} {wa wb wc : BitVec 64} :
    slots (S - 360#64) 14 ∗ slots (S - 248#64) 28 ∗ bytesAt (S - 24#64) rwPerm (bytesOf 8 wa) ∗
      bytesAt (S - 16#64) rwPerm (bytesOf 8 wb) ∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wc) ∗
      slots (S - 24#64 + 24#64) 0 ⊢ slots (S - 360#64) 45 := by
  iintro ⟨H0, H28, Ha, Hb, Hc, Hz⟩
  ihave Ha := xjo5_uncell $$ Ha
  ihave Hb := xjo5_uncell $$ Hb
  ihave Hc := xjo5_uncell $$ Hc
  rw [show S - 16#64 = S - 24#64 + 8#64 by bv_omega, show S - 8#64 = S - 24#64 + 16#64 by bv_omega]
  ihave H3 := xjo5_slots3 (a := S - 24#64) $$ [Ha Hb Hc]
  · iframe
  ihave H31 := (slots_split (a := S - 248#64) (b := S - 24#64) 28 3 (by bv_omega)).2 $$ [H28 H3]
  · iframe
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  iapply U
  iframe

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.canon_nan_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40daaa`: `canon_nan(j)`, `store_stack(j, RAX, k, AT_DOUBLE)`, back to the loop's tail. -/
theorem xjo15_T {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40daaa#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.storeStack Jit.RAX (k : Int) 2) (xjcIn fi fb)
        (Jit.jexec (Jit.canonNan Jit.RAX) (xjcIn fi fb) s).2).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo15_db_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 45 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 45) = 360#64 from rfl]
  ihave ⟨Hs32, ⟨%w0, H0⟩⟩ := x14_top 44 (a := S - 360#64) (b := S - 8#64) (by bv_omega) $$ Hs
  generalize hG : g .GPR = G0 at *
  xstep Hc
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40dab4#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have hk1 : xpK G0 f := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo15_cn (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := S - 360#64) (s := S)
    (ra := ra1) (n := 44) (pmp := pmp) (i := xjcIn fi fb) (st := s) hcfg hrip (by rw [h4c]; rfl) hk1
    (by bv_omega) (by decide) (by decide) hS (by omega) h7c (by omega)
  iapply M $$ HR HΦ Hs32 H0 Hos Hst
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hos Hst
  subst hra1
  clear M hk1 h7c h4c hs8 e1 hcfg hrip
  have hb1 : (Jit.jexec (Jit.canonNan Jit.RAX) (xjcIn fi fb) s).2.buf.length ≤ s.buf.length + 64 := by
    rw [Jit.xjo15_canonNan]; simp only [List.length_append]
    have : (Jit.canonNanB Jit.RAX).length ≤ 64 := by decide
    omega
  have hb1t : (Jit.jexec (Jit.canonNan Jit.RAX) (xjcIn fi fb) s).2.stype = s.stype := by rw [Jit.xjo15_canonNan]
  have hdisp : (((xjcIn fi fb).fc.nlocals : Int) + (k : Int)) * 8 = (((fi.fc.nlocals + k) * 8 : Nat) : Int) := by
    simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega
  rw [Jit.xjo15_stEq, hdisp]
  generalize hs1 : (Jit.jexec (Jit.canonNan Jit.RAX) (xjcIn fi fb) s).2 = s1 at *
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  have q4 : (f2 .GPR)[4]! = S := by rw [h42]; try bv_omega
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [q4])
  all_goals try pside
  have r0 : (f .GPR)[0]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc with H8 (v := BitVec.ofNat 32 k)
  all_goals try (rw [q4])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g1 : gpr32 f 1 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have r0' : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [r0']
  all_goals try pside
  rw [g1] at hgpr
  have g1' : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  rw [g1'] at hgpr
  xstep Hc
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g0]
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, q4]
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40dae7#64 := ⟨_, rfl⟩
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
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G2[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + k) * 8 : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s1)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + k) * 8 : Nat) : Int))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G2[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have h4' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  have hk2' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := by
    intro i hi; rw [hk3' i hi, ← hG2]; exact hk2 i hi
  have t5 : (f3 .GPR)[5]! = BitVec.ofNat 64 k := by rw [hk2' 5 (by simp [calleeSaved])]; exact h5
  have hks1 : k < s1.stype.length := by rw [hb1t]; exact hk
  have T := xjo15_stD (E := E) (Φ := Φ) (pm := pm) (pmp := pmp)
    (s := (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k) * 8 : Nat) : Int)) (xjcIn fi fb) s1).2)
    (wb := wb) (wc := wc) hcfg3 hrip3 h4' t5 (by rw [Jit.jexec_emit]; exact hks1)
  iapply T $$ HR Hst Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, h04, hk4⟩ Hst Hb Hcc
  ihave Hs := xjo15_relay $$ [Hs0 Hs28 Ha Hb Hcc Hz]
  · iframe
  ihave Hfr := Kfr $$ Hp H8 Hs
  ihave Hfr := xjo14_fr8_close $$ Hfr
  have hc : ∀ i, i ∈ calleeSaved → (f4 .GPR)[i]! = G0[i]! := by
    intro i hi
    have : i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 8 ∧ i ≠ 9 := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    rw [hk4 i this.1 this.2.1 this.2.2.1 this.2.2.2]; exact hk2' i hi
  simp only [Nat.add_zero, show (xjcIn fi fb).fc = fi.fc from rfl]
  have hs2t : (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k) * 8 : Nat) : Int)) (xjcIn fi fb)
      s1).2.stype = s1.stype := by rw [Jit.jexec_emit]
  have hs2s : (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k) * 8 : Nat) : Int)) (xjcIn fi fb)
      s1).2.ssrc = s1.ssrc := by rw [Jit.jexec_emit]
  rw [← hs2t, ← hs2s]
  iapply K $$ %f4 %⟨hcfg4, h44, (hc 14 (by simp [calleeSaved])).trans h14,
    (hc 13 (by simp [calleeSaved])).trans h13, (hc 3 (by simp [calleeSaved])).trans h3,
    (hc 12 (by simp [calleeSaved])).trans h12, .inr (.inl ⟨hrip4, h04⟩)⟩ Hpc Hfr Hos Hfb
  iexact Hst

end

end SafeJIT.X86.Sep
