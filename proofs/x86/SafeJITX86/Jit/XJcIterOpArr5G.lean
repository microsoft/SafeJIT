import SafeJITX86.Jit.XJcIterOpArr5T

/-! # `xji_case` for `GET_LENGTH` (41) without the array strategy (`0x40c211`):
`callHelper(H_GET_LENGTH)`, `storeStack(RAX, k, AT_UNKNOWN)` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

theorem xjo5a_lea8 (k n : Nat) (h : n + k < 2 ^ 20) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 k + BitVec.ofNat 32 n) <<< 3#2 + 0#64)) =
      BitVec.ofNat 64 ((n + k) * 8) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo5a_g41 {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40c211#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + 1))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 k)
    (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 41 s
      (0, Jit.xjo5aSst (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb)
          (Jit.jexec (Jit.CALL_M 13 40) (xjcIn fi fb) s).2).2 k 0) := by
  have hcl := Jit.jexec_CALL_M 13 40 (xjcIn fi fb) s
  have hcml : (Jit.callMB 13 40).length ≤ 10 := xp_emitB_len 0 0 0xff 2 true 13 40
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo5a_l41_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo5_fr_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  ihave ⟨Hs8, Hs25⟩ := (slots_split (a := S - 264#64) (b := S - 200#64) 8 25 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs24, Hs1⟩ := (slots_split (a := S - 200#64) (b := S - 8#64) 24 1 (by bv_omega)).1 $$ Hs25
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ Hs1
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c220#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 40 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo7_callm (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (ra := ra1) (s := s) (off := 40)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c (by decide) (by decide) (by omega)
  rw [h4c, show S - 8#64 - BitVec.ofNat 64 (8 * 24) = S - 200#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs24 Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs25 Hos Hst
  subst hra1
  rw [show ({ s with buf := s.buf ++ Jit.callMB Jit.R_HELPERS 40 } : Jit.JS) =
    (Jit.jexec (Jit.CALL_M 13 40) (xjcIn fi fb) s).2 by rw [hcl]; rfl]
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c hs8 e1 hcfg hrip h42 M
  ihave Hs := (slots_split (a := S - 264#64) (b := S - 200#64) 8 25 (by bv_omega)).2 $$ [Hs8 Hs25]
  · iframe
  generalize hs1 : (Jit.jexec (Jit.CALL_M 13 40) (xjcIn fi fb) s).2 = s1 at *
  have hl1 : s1.buf.length + 48 < 2 ^ 29 := by rw [← hs1, hcl]; simp only [List.length_append]; omega
  have hk1' : k < s1.stype.length := by rw [← hs1, hcl]; exact hk
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4'])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have r0 : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g5a : gpr32 f 5 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne]
    all_goals try rw [hk2' 5 (by decide), h5]
    all_goals try (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [r0]
  all_goals try pside
  rw [g5a] at hgpr
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo5a_lea8 k fi.fc.nlocals (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40c251#64 := ⟨_, rfl⟩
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
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = G2[i]! := by
    intro i hi h5'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; exact h5' rfl) | simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + k : Nat) : Int) * 8) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s1)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + k : Nat) : Int) * 8))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, i ≠ 5 → (f3 .GPR)[i]! = G0[i]! := fun i hi h =>
    (hk3 i hi).trans ((hk1 i hi h).trans (hG2 ▸ hk2' i hi))
  have h4'' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  have t15 : (f3 .GPR)[15]! = BitVec.ofNat 64 k := by
    rw [hk3' 15 (by simp [calleeSaved]) (by decide)]; exact h15
  have T := xjo5a_t41G (E := E) (Φ := Φ) (pm := pm) (pmp := pmp)
    (s := (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb) s1).2)
    (wb := wb) (wc := wc) hcfg3 hrip3 h4'' t15 (by rw [Jit.jexec_emit]; exact hk1')
  iapply T $$ HR Hst Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, h04, hk4⟩ Hst Hb Hcc
  ihave Hs := xjo14_relay $$ [Hs0 Hs28 Ha Hb Hcc Hz]
  · iframe
  rw [show (264#64 : BitVec 64) = BitVec.ofNat 64 (8 * 33) from rfl]
  ihave Hfr := Kfr $$ Hp H8 Hs
  have hc : ∀ i, i ∈ calleeSaved → i ≠ 5 → (f4 .GPR)[i]! = G0[i]! := by
    intro i hi h5'
    have : i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 10 ∧ i ≠ 11 := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    rw [hk4 i this.1 this.2.1 this.2.2.1 this.2.2.2, hk3' i hi h5']
  have hos : opSize 41 = 1 := by decide
  simp only [Nat.add_zero, hos]
  iapply K $$ %f4 %⟨hcfg4, h44, (hc 14 (by simp [calleeSaved]) (by decide)).trans h14,
    (hc 13 (by simp [calleeSaved]) (by decide)).trans h13, (hc 3 (by simp [calleeSaved]) (by decide)).trans h3,
    (hc 12 (by simp [calleeSaved]) (by decide)).trans h12, .inr (.inl ⟨hrip4, h04⟩)⟩ Hpc Hfr Hos Hfb
  iexact Hst

end

end SafeJIT.X86.Sep
