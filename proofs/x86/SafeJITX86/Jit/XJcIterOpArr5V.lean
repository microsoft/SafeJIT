import SafeJITX86.Jit.XJcIterOpArr5U
import SafeJITX86.Jit.XJcIterOpArr5G
import SafeJITX86.Jit.XJcIterOpUn

/-! # `xji_case` for `SET_ELEM` (40) without the array strategy (`0x40f869`):
`callHelper(H_SET_ELEM)`, `storeStack(RAX, k, stype[d-1])` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo5a_g40 {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc k t : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40f869#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + 1))
    (h0 : (g .GPR)[0]! = BitVec.ofNat 64 k) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 k)
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 t) (ht : t < 256)
    (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 40 s
      (0, Jit.xjo5aSst (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb)
          (Jit.jexec (Jit.CALL_M 13 32) (xjcIn fi fb) s).2).2 k t) := by
  have hcl := Jit.jexec_CALL_M 13 32 (xjcIn fi fb) s
  have hcml : (Jit.callMB 13 32).length ≤ 10 := xp_emitB_len 0 0 0xff 2 true 13 32
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo5a_l40_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo5_fr_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  ihave ⟨%w8, H8⟩ := xjo5_cell $$ H8
  ihave ⟨Hs8, Hs25⟩ := (slots_split (a := S - 264#64) (b := S - 200#64) 8 25 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs24, Hs1⟩ := (slots_split (a := S - 200#64) (b := S - 8#64) 24 1 (by bv_omega)).1 $$ Hs25
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ Hs1
  generalize hG : g .GPR = G0 at *
  -- lea 0x60(%rsp),%rdi; mov $0x20,%esi; mov %rax,0x8(%rsp)
  xstep Hc
  xstep Hc
  xstep Hc with H8 writes (bytesOf 8 (BitVec.ofNat 64 k))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4, h0])
  all_goals try (rw [h4])
  all_goals try (rw [h0])
  all_goals try mside
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f87d#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 32 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo7_callm (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (ra := ra1) (s := s) (off := 32)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c (by decide) (by decide) (by omega)
  rw [h4c, show S - 8#64 - BitVec.ofNat 64 (8 * 24) = S - 200#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs24 Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs25 Hos Hst
  subst hra1
  rw [show ({ s with buf := s.buf ++ Jit.callMB Jit.R_HELPERS 32 } : Jit.JS) =
    (Jit.jexec (Jit.CALL_M 13 32) (xjcIn fi fb) s).2 by rw [hcl]; rfl]
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c hs8 e1 hcfg hrip h42 M
  ihave Hs := (slots_split (a := S - 264#64) (b := S - 200#64) 8 25 (by bv_omega)).2 $$ [Hs8 Hs25]
  · iframe
  generalize hs1 : (Jit.jexec (Jit.CALL_M 13 32) (xjcIn fi fb) s).2 = s1 at *
  have hl1 : s1.buf.length + 48 < 2 ^ 29 := by rw [← hs1, hcl]; simp only [List.length_append]; omega
  have hk1' : k < s1.stype.length := by rw [← hs1, hcl]; exact hk
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  -- mov 0x60(%rsp),%rdx; xor %esi,%esi; xor %r8d,%r8d; mov $1,%r9d; mov $0x89,%ecx
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4'])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have r2 : (f .GPR)[2]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g15 : gpr32 f 15 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne]
    all_goals try rw [hk2' 15 (by decide), h15]
    all_goals try (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  -- add 0x14(%rdx),%r15d
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [r2]
  all_goals try (rw [hG2] at hk2'; rw [hk2' 15 (by decide)])
  all_goals try pside
  rw [g15] at hgpr
  have g15' : gpr32 f 15 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  -- mov %r15d,%edx; shl $3,%edx
  xstep Hc
  have g2 : gpr32 f 2 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g15']
    all_goals (apply BitVec.eq_of_toNat_eq; simp <;> omega)
  xstep Hc
  have hrdx : (f .GPR)[2]! = BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g2]
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F1 at *
  -- push %rdx; mov $1,%edx; push $3; lea 0x70(%rsp),%rdi; call emit
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); mside)
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try (rw [hsp])
  all_goals try (rw [show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40f8ae#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp])
  all_goals try (rw [hsp])
  all_goals try (rw [show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G2[i]! := by
    intro i hi h15'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; exact h15' rfl) | simp (disch := decide) only [vector_set!_getElem!_ne]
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
  have hk3' : ∀ i ∈ calleeSaved, i ≠ 15 → (f3 .GPR)[i]! = G0[i]! := fun i hi h =>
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
  have t5 : (f3 .GPR)[5]! = BitVec.ofNat 64 t := by
    rw [hk3' 5 (by simp [calleeSaved]) (by decide)]; exact h5
  have T := xjo5a_t40G (E := E) (Φ := Φ) (pm := pm) (pmp := pmp)
    (s := (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb) s1).2)
    (wb := wb) (wc := wc) hcfg3 hrip3 h4'' t5 ht (by rw [Jit.jexec_emit]; exact hk1')
  iapply T $$ HR Hst H8 Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, h04, hk4⟩ Hst H8 Hb Hcc
  ihave Hs := xjo14_relay $$ [Hs0 Hs28 Ha Hb Hcc Hz]
  · iframe
  rw [show (264#64 : BitVec 64) = BitVec.ofNat 64 (8 * 33) from rfl]
  ihave H8 := xjo5_uncell $$ H8
  ihave Hfr := Kfr $$ Hp H8 Hs
  have hc : ∀ i, i ∈ calleeSaved → i ≠ 15 → (f4 .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    have : i ≠ 0 ∧ i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    rw [hk4 i this.1 this.2.1 this.2.2.1 this.2.2.2.1 this.2.2.2.2, hk3' i hi h15']
  have hos : opSize 40 = 1 := by decide
  simp only [Nat.add_zero, hos]
  iapply K $$ %f4 %⟨hcfg4, h44, (hc 14 (by simp [calleeSaved]) (by decide)).trans h14,
    (hc 13 (by simp [calleeSaved]) (by decide)).trans h13, (hc 3 (by simp [calleeSaved]) (by decide)).trans h3,
    (hc 12 (by simp [calleeSaved]) (by decide)).trans h12, .inr (.inl ⟨hrip4, h04⟩)⟩ Hpc Hfr Hos Hfb
  iexact Hst

end

end SafeJIT.X86.Sep
