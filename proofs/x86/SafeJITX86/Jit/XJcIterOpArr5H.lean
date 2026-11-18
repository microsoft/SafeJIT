import SafeJITX86.Jit.XJcIterOpArr5G
import SafeJITX86.Jit.XhGuardArrayBase

/-! # `xji_case` for `GET_LENGTH` (41) with the array strategy (`0x40d033`):
`guardArray(RDI, k)`, `LOAD32(RAX, RDI, AR_LEN)`, `boxInt(RAX)`, `storeStack(RAX, k, AT_INT)` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

theorem xjo5a_ga_len (k : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.guardArray 7 (k : Int)) i s).2.stype.length = s.stype.length := by
  rw [show (7 : Nat) = Jit.RDI from rfl, xga_jexec]
  split
  · rfl
  · unfold xgaRf
    split <;> simp [(xga_de_ty _).1, xgaApp, xgaS1]

theorem xjo5a_bi_len : (Jit.boxIntB 0).length ≤ 64 := by decide

section
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_array_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.box_int_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xjo5a_a41 {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc k : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d033#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + 1))
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 k) (h15 : (g .GPR)[15]! = BitVec.ofNat 64 k)
    (hk : k < s.stype.length) (hkn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 41 s
      (0, Jit.xjo5aSst (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb)
          (Jit.jexec (Jit.boxInt 0) (xjcIn fi fb) (Jit.jexec (Jit.emit 0 0 0x8b 0 true 7 4) (xjcIn fi fb)
            (Jit.jexec (Jit.guardArray 7 (k : Int)) (xjcIn fi fb) s).2).2).2).2 k 1) := by
  unfold xjoGoal
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo5a_a41_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo5_fr_open 43 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 43) = 344#64 from rfl]
  ihave ⟨Hs42, Hs1⟩ := (slots_split (a := S - 344#64) (b := S - 8#64) 42 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ Hs1
  generalize hG : g .GPR = G0 at *
  -- guard_array(j, k)
  xstep Hc
  have g5 : gpr32 f 5 = BitVec.ofNat 32 k := by
    simp only [gpr32]; rw [hgpr]
    all_goals try simp (disch := decide) only [vector_set!_getElem!_ne]
    all_goals try rw [h5]
    all_goals try (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  xstep Hc
  rw [g5] at hgpr
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
    all_goals rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d03f#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
    all_goals bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 k := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5a_garr (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (ra := ra1) (s := s)
    (i := xjcIn fi fb) (k := k)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c hk (by omega)
  rw [h4c, show S - 8#64 - BitVec.ofNat 64 (8 * 42) = S - 344#64 by bv_omega,
    show (42 + 1 : Nat) = 43 from rfl] at M
  iapply M $$ HR HΦ Hs42 Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hos Hst
  subst hra1
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c hs8 e1 hcfg hrip h42 M
  have hga := (Jit.xg_guardArray 7 (k : Int)).le (xjcIn fi fb) s
  have hga' := xjo5a_ga_len k (xjcIn fi fb) s
  generalize hs1 : (Jit.jexec (Jit.guardArray 7 (k : Int)) (xjcIn fi fb) s).2 = s1 at *
  -- emit(j, 0, 0, 0x8b, RAX, 1, RDI, AR_LEN)
  have L := xjo5_lay (S := S) 43 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hcc writes (bytesOf 8 (4#64))
  all_goals try (rw [h4']; mside)
  have hsp1 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4']
    all_goals bv_omega
  have e2 := hgpr
  generalize hF1 : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  have hsp1' : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp1]
  have e3 := hgpr
  generalize hF2 : f .GPR = F2 at *
  xstep Hc with Hb writes (bytesOf 8 (7#64))
  all_goals try (rw [hsp1', show S - 8#64 - 8 = S - 16#64 by bv_omega]; mside)
  have hsp2 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp1']
    all_goals bv_omega
  have e4 := hgpr
  generalize hF3 : f .GPR = F3 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hsp3 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hsp2]
  have e5 := hgpr
  generalize hF4 : f .GPR = F4 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d05f#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp3, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp3]
    all_goals bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    simp (disch := decide) only [hgpr, e5, vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp2]
    all_goals bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    simp (disch := decide) only [hgpr, e5, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    simp (disch := decide) only [hgpr, e5, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    simp (disch := decide) only [hgpr, e5, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    simp (disch := decide) only [hgpr, e5, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    simp (disch := decide) only [hgpr, e5, e4, e3, vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G2[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e5, e4, e3, e2, vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s1)
    (ra := ra2) (va := 7#64) (vd := 4#64) (rm := 7) (disp := 4)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi =>
    (hk3 i hi).trans ((hk1 i hi).trans (hk2' i hi))
  have h4'' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c h1c h8c h9c e2 e3 e4 e5 hsp1 hsp1' hsp2 hsp3 hcfg hrip h43 M
  have hem := (Jit.xg_emit 0 0 0x8b 0 true 7 4).le (xjcIn fi fb) s1
  have hem' : (Jit.jexec (Jit.emit 0 0 0x8b 0 true 7 4) (xjcIn fi fb) s1).2.stype = s1.stype := by
    rw [Jit.jexec_emit]
  generalize hs2 : (Jit.jexec (Jit.emit 0 0 0x8b 0 true 7 4) (xjcIn fi fb) s1).2 = s2 at *
  have U := xjo5_unlay (S := S) 43 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  -- box_int(j, RAX)
  ihave ⟨Hs18, Hs25⟩ := (slots_split (a := S - 344#64) (b := S - 200#64) 18 25 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs22, Hs3⟩ := (slots_split (a := S - 200#64) (b := S - 24#64) 22 3 (by bv_omega)).1 $$ Hs25
  ihave ⟨Hs1, Hs2⟩ := (slots_split (a := S - 24#64) (b := S - 16#64) 1 2 (by bv_omega)).1 $$ Hs3
  ihave ⟨%w1, H1⟩ := xjo5_cell $$ Hs1
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  have e6 := hgpr
  have hs16 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']
  generalize hF5 : f .GPR = F5 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40d069#64 := ⟨_, rfl⟩
  xstep Hc with H1 writes (bytesOf 8 ra3)
  all_goals try (rw [hs16, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra3; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs16]
    all_goals bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    simp (disch := decide) only [hgpr, e6, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']
    all_goals bv_omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G3[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [hgpr, e6, vector_set!_getElem!_ne]
  have M := xjo5a_boxint (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (ra := ra3) (s := s2)
    (i := xjcIn fi fb)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c (by omega)
  rw [h4c, show S - 24#64 - BitVec.ofNat 64 (8 * 22) = S - 200#64 by bv_omega,
    show (22 + 1 : Nat) = 23 from rfl] at M
  iapply M $$ HR HΦ Hs22 Hos Hst H1
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Hs23 Hos Hst
  subst hra3
  have hk4' : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi =>
    (hk4 i hi).trans ((hk1 i hi).trans (hk3' i hi))
  have h4' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  clear hk4 hk1 h7c h4c hs16 e6 hcfg hrip h44 M
  have hbi : (Jit.jexec (Jit.boxInt 0) (xjcIn fi fb) s2).2.buf.length ≤ s2.buf.length + 64 ∧
      (Jit.jexec (Jit.boxInt 0) (xjcIn fi fb) s2).2.stype = s2.stype := by
    rw [Jit.jexec_boxInt]; refine ⟨?_, rfl⟩; simp only [List.length_append]; have := xjo5a_bi_len; omega
  generalize hs3 : (Jit.jexec (Jit.boxInt 0) (xjcIn fi fb) s2).2 = s3 at *
  ihave Hs := (slots_split (a := S - 200#64) (b := S - 16#64) 23 2 (by bv_omega)).2 $$ [Hs23 Hs2]
  · iframe
  ihave Hs := (slots_split (a := S - 344#64) (b := S - 200#64) 18 25 (by bv_omega)).2 $$ [Hs18 Hs]
  · iframe
  -- emit(j, 0, 1, 0x89, RAX, 1, RBX, stackOff(k))
  have L := xjo5_lay (S := S) 43 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega]
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4', show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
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
    all_goals try rw [hk4' 5 (by decide), h5]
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
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)))
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 24#64 by bv_omega]; (try rw [hrax]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 32#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40d09d#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra4)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra4; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]
    all_goals bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    all_goals bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    all_goals rfl
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 5 → (f .GPR)[i]! = G4[i]! := by
    intro i hi h5'
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (exfalso; exact h5' rfl) | simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)).setWidth 32 =
      BitVec.ofInt 32 (((fi.fc.nlocals + k : Nat) : Int) * 8) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s3)
    (ra := ra4) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + k) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + k : Nat) : Int) * 8))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega, show S - 40#64 + 8#64 = S - 32#64 by bv_omega,
    show S - 40#64 + 16#64 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Hs31 Hos Hst
  subst hra4
  have hk5' : ∀ i ∈ calleeSaved, i ≠ 5 → (f5 .GPR)[i]! = G0[i]! := fun i hi h =>
    (hk5 i hi).trans ((hk1 i hi h).trans (hk4' i hi))
  have h4'' : (f5 .GPR)[4]! = S - 32#64 := by rw [h45]; bv_omega
  clear hk5 hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h45 M
  have U := xjo5_unlay (S := S) 43 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have t15 : (f5 .GPR)[15]! = BitVec.ofNat 64 k := by
    rw [hk5' 15 (by simp [calleeSaved]) (by decide)]; exact h15
  have T := xjo5a_t41A (E := E) (Φ := Φ) (pm := pm) (pmp := pmp)
    (s := (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + k : Nat) : Int) * 8)) (xjcIn fi fb) s3).2)
    hcfg5 hrip5 h4'' t15 (by rw [Jit.jexec_emit]; simp only; rw [hbi.2, hem', hga']; exact hk)
  iapply T $$ HR Hst
  iintro %f6 %⟨hcfg6, hrip6, h46, h06, hk6⟩ Hst
  rw [show (344#64 : BitVec 64) = BitVec.ofNat 64 (8 * 43) from rfl]
  ihave Hfr := Kfr $$ Hp H8 Hs
  have hc : ∀ i, i ∈ calleeSaved → i ≠ 5 → (f6 .GPR)[i]! = G0[i]! := by
    intro i hi h5'
    have : i ≠ 0 ∧ i ≠ 4 := by
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; omega
    rw [hk6 i this.1 this.2, hk5' i hi h5']
  have hos : opSize 41 = 1 := by decide
  simp only [Nat.add_zero, hos]
  iapply K $$ %f6 %⟨hcfg6, h46, (hc 14 (by simp [calleeSaved]) (by decide)).trans h14,
    (hc 13 (by simp [calleeSaved]) (by decide)).trans h13, (hc 3 (by simp [calleeSaved]) (by decide)).trans h3,
    (hc 12 (by simp [calleeSaved]) (by decide)).trans h12, .inr (.inl ⟨hrip6, h06⟩)⟩ Hpc Hfr Hos Hfb
  iexact Hst

end

end SafeJIT.X86.Sep
