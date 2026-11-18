import SafeJITX86.Jit.XJcIterOpUnGenA
import SafeJITX86.Jit.XJcIterOpUnIC

/-! # `xji_case`, unary operators without typed feedback: `storeStack(RAX, k, t)` (`0x40d6e7`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xjo5u_low (op : Nat) (hop : op < 256) : BitVec.ofNat 64 op &&& ~~~255#64 = 0 := by
  have : BitVec.ofNat 64 op = (BitVec.ofNat 8 op).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [this]; generalize BitVec.ofNat 8 op = b
  ext i hi
  simp
  intro h1
  by_cases h8 : 8 ≤ i
  · rw [BitVec.getLsbD_of_ge b i h8] at h1; cases h1
  · obtain _|_|_|_|_|_|_|_|i := i <;> first | decide | simp | omega

theorem xjo5u_t28 (op : Nat) (hop : op < 256) : (BitVec.ofNat 32 op - 28#32 == 0) = decide (op = 28) := by
  by_cases h : op = 28
  · subst h; rfl
  · simp [h]; bv_omega

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- `0x40d6e7`: `t = (op == NOT) ? AT_BOOL : AT_UNKNOWN; store_stack(j, RAX, k, t)`, back to the
loop's tail. -/
theorem xjo5u_genB {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d6e7#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 op) (h10 : (g .GPR)[10]!.setWidth 32 = BitVec.ofNat 32 op)
    (hop : op < 256) (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op (BitVec.ofNat 32 k) s
      (0, (Jit.jexec (Jit.storeStack Jit.RAX (k : Int) (if op = 28 then 3 else 0)) (xjcIn fi fb) s).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo5u_gen_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 33 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 33) = 264#64 from rfl]
  have hdisp : (((xjcIn fi fb).fc.nlocals : Int) + (k : Int)) * 8 = (((fi.fc.nlocals + k) * 8 : Nat) : Int) := by
    simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega
  rw [Jit.xjo14_ui_stEq, hdisp]
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG2 : g .GPR = G2 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4])
  all_goals try pside
  xstep Hc with H8 (v := BitVec.ofNat 32 k)
  all_goals try (rw [h4])
  all_goals try pside
  xstep Hc
  xstep Hc
  have g10 : gpr32 f 10 = BitVec.ofNat 32 op := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h10
  xstep Hc
  rw [g10, xjo5u_t28 op hop] at hzf
  have q15 : gprAt f 15 = BitVec.ofNat 64 op := by
    simp only [gprAt]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  xstep Hc
  rw [q15, xjo5u_low op hop] at hgpr
  have r0 : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g1 : gpr32 f 1 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [r0]
  all_goals try pside
  rw [g1] at hgpr
  xstep Hc
  xstep Hc
  have g1' : gpr32 f 1 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  rw [g1'] at hgpr
  xstep Hc
  xstep Hc
  have r15 : (f .GPR)[15]! = BitVec.ofNat 64 (if op = 28 then 3 else 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    by_cases h : op = 28 <;> simp [h] <;> rfl
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + k) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have ePre := hgpr
  xstep Hc
  rw [g0] at hgpr
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo14_shl3 _ (by omega)
  have r15c : (f .GPR)[15]! = BitVec.ofNat 64 (if op = 28 then 3 else 0) := by
    rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (by decide), ← ePre]; exact r15
  clear ePre
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  clear r15
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d726#64 := ⟨_, rfl⟩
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
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G2[i]! := by
    intro i hi h15'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; exact h15' rfl) | simp (disch := decide) only [vector_set!_getElem!_ne]
  have h15c : (f .GPR)[15]! = BitVec.ofNat 64 (if op = 28 then 3 else 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r15c
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + k) * 8 : Nat) : Int) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + k) * 8 : Nat) : Int))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, i ≠ 15 → (f3 .GPR)[i]! = G2[i]! := fun i hi h => (hk3 i hi).trans (hk1 i hi h)
  have t15 : (f3 .GPR)[15]! = BitVec.ofNat 64 (if op = 28 then 3 else 0) :=
    (hk3 15 (by simp [calleeSaved])).trans h15c
  have h4' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h43 M
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  have t5 : (f3 .GPR)[5]! = BitVec.ofNat 64 k := by
    rw [hk3' 5 (by simp [calleeSaved]) (by decide)]; exact h5
  have T := xjo5u_stG (E := E) (Φ := Φ) (pm := pm) (pmp := pmp)
    (s := (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k) * 8 : Nat) : Int)) (xjcIn fi fb) s).2)
    (wb := wb) (wc := wc) hcfg3 hrip3 h4' t5 t15 (by split <;> decide) (by rw [Jit.jexec_emit]; exact hk)
  iapply T $$ HR Hst Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, h04, hk4⟩ Hst Hb Hcc
  ihave Hs := xjo14_relay $$ [Hs0 Hs28 Ha Hb Hcc Hz]
  · iframe
  ihave Hfr := Kfr $$ Hp H8 Hs
  ihave Hfr := xjo14_fr8_close $$ Hfr
  have hc : ∀ i, i ∈ calleeSaved → i ≠ 15 → (f4 .GPR)[i]! = (g .GPR)[i]! := by
    intro i hi h15'
    have : i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    rw [hk4 i this.1 this.2.1 this.2.2.1 this.2.2.2, hk3' i hi h15', hG2]
  simp only [Nat.add_zero, show (xjcIn fi fb).fc = fi.fc from rfl]
  have hs2t : (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k) * 8 : Nat) : Int)) (xjcIn fi fb)
      s).2.stype = s.stype := by rw [Jit.jexec_emit]
  have hs2s : (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k) * 8 : Nat) : Int)) (xjcIn fi fb)
      s).2.ssrc = s.ssrc := by rw [Jit.jexec_emit]
  rw [← hs2t, ← hs2s]
  rw [← hG2] at h14 h13 h3 h12
  iapply K $$ %f4 %⟨hcfg4, h44, (hc 14 (by simp [calleeSaved]) (by decide)).trans h14,
    (hc 13 (by simp [calleeSaved]) (by decide)).trans h13, (hc 3 (by simp [calleeSaved]) (by decide)).trans h3,
    (hc 12 (by simp [calleeSaved]) (by decide)).trans h12, .inr (.inl ⟨hrip4, h04⟩)⟩ Hpc Hfr Hos Hfb
  iexact Hst

end

end SafeJIT.X86.Sep
