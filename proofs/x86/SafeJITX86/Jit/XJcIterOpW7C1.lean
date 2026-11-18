import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpW7C0
import SafeJITX86.Jit.XJcIterOpGlob

/-! # `xji_case` for `CALL` (`0x40c0eb`), part 1: `emit`, two `LI`s and `CALL_M`

`MOV RDI R_FRAME`, `LI RSI (nlocals + k)`, `LI RDX argc`, `CALL_M R_HELPERS H_CALL` where
`k = d - 1 - argc`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xjo7_liB_len {d : Nat} {v : Int} : (Jit.liB d v).length ≤ 14 := by
  unfold Jit.liB; split
  · split <;> simp [Jit.le32]
  · split
    · have := xp_emitB_len 0 1 0xc7 0 false d 0; simp [Jit.le32]; omega
    · simp [Jit.le32]

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [J : SafeJIT.Sep.JitModel] [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]

set_option maxHeartbeats 8000000 in
theorem xjo7_call1 {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc d : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40c0eb#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h5 : (g .GPR)[5]! = BitVec.ofNat 64 d) (h11 : (g .GPR)[11]! = fi.codeP + BitVec.ofNat 64 (pc + 1))
    (hpc : pc + 1 < fi.fc.len) (hA : fi.fc.byte (pc + 1) + 1 ≤ d) (hd2 : d ≤ 30001)
    (hnl : fi.fc.nlocals ≤ 65535) (hl : s.buf.length + 64 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ slots (S - 328#64) 41 -∗ xjOs os -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c154#64 ∧ (f' .GPR)[4]! = S - 16#64 ∧
          (f' .GPR)[5]! = BitVec.ofNat 64 (d - 1 - fi.fc.byte (pc + 1)) ∧
          ∀ i ∈ [3, 12, 13, 14], (f' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        slots (S - 328#64) 41 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp { s with buf := (s.buf ++ Jit.emitB 0 1 0x89 5 false 7 0 ++
          Jit.liB 6 ((fi.fc.nlocals : Int) + ((d - 1 - fi.fc.byte (pc + 1) : Nat) : Int)) ++
          Jit.liB 2 (fi.fc.byte (pc + 1) : Int) ++ Jit.callMB Jit.R_HELPERS 56) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hAd : fi.fc.byte (pc + 1) = A at *
  have hA8 : A < 256 := by
    rw [← hAd]; unfold FnCode.byte; exact BitVec.isLt _
  iintro #HR #HΦ #Hfn Hs Hos Hst K
  ihave #Hc := (rtCtx_text.trans xjo7_call_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave #Hcb := xjo7_code_byte (i := pc + 1) hpc $$ Hfn
  rw [hAd]
  have L := xjo5_lay (S := S) 41 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hcb (v := (BitVec.ofNat 8 A : BitVec (8 * 1)))
  all_goals try (rw [h11])
  all_goals try pside
  have q0 : (f .GPR)[0]! = BitVec.ofNat 64 A := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hk0 : ∀ i, i ≠ 0 → (f .GPR)[i]! = G0[i]! := by
    intro i hi; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [hsp, show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (7#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  have e0 := hgpr
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  xstep Hc
  have e5 := hgpr
  xstep Hc
  have e6 := hgpr
  xstep Hc
  have e7 := hgpr
  have f5 : F1[5]! = BitVec.ofNat 64 d := by rw [hk0 5 (by decide), h5]
  have f0 : F1[0]! = BitVec.ofNat 64 A := q0
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40c11a#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 5 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h15c : (f .GPR)[15]! = BitVec.ofNat 64 A := by
    simp only [gpr32, hgpr, e7, e6, e5, e4, e3, e2, e1, e0]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, f0]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have h5c : (f .GPR)[5]! = BitVec.ofNat 64 (d - 1 - A) := by
    simp only [gpr32, hgpr, e7, e6, e5, e4, e3, e2, e1, e0]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, f0, f5]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  have hk1 : ∀ i ∈ [3, 12, 13, 14], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← hk0 i (by omega)]
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e0 e1 e2 e3 e4 e5 e6 e7
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (ra := ra1) (va := 7#64) (vd := 0#64) (rm := 7) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs31 Hos Hst
  subst hra1
  rw [Jit.jexec_emit]
  have U := xjo5_unlay (S := S) 41 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have g4 : (f2 .GPR)[4]! = S - 16#64 := by rw [h42]; bv_omega
  have g5 : (f2 .GPR)[5]! = BitVec.ofNat 64 (d - 1 - A) := by rw [hk2 5 (by decide), h5c]
  have g15 : (f2 .GPR)[15]! = BitVec.ofNat 64 A := by rw [hk2 15 (by decide), h15c]
  have g14 : (f2 .GPR)[14]! = p := by rw [hk2 14 (by decide), hk1 14 (by simp), h14]
  have gk : ∀ i ∈ [3, 12, 13, 14], (f2 .GPR)[i]! = G0[i]! := by
    intro i hi
    have hi' : i ∈ calleeSaved := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    rw [hk2 i hi', hk1 i hi]
  clear M hk2 hk1 h4c h7c h6c h2c h1c h8c h9c h15c h5c h42 hcfg hrip hk0 hsp q0 f0 f5 hgpr
  -- LI(j, RSI, nlocals + k)
  have L := xjo7_layc (S := S) 41 3 38 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs38, ⟨%wa, Ha⟩, Hz⟩ := L $$ Hs
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [g14])
  all_goals try pside
  have e0 := hgpr
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  xstep Hc
  have e3 := hgpr
  xstep Hc
  have e4 := hgpr
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40c132#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [g4, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 6 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]! = BitVec.ofInt 64 ((fi.fc.nlocals : Int) + ((d - 1 - A : Nat) : Int)) := by
    simp only [gpr32, hgpr, e3, e2, e1, e0]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g5]
    rw [show ((fi.fc.nlocals : Int) + ((d - 1 - A : Nat) : Int)) = ((fi.fc.nlocals + (d - 1 - A) : Nat) : Int) by omega,
      BitVec.ofInt_natCast, ← cs_sext_ofNat (a := fi.fc.nlocals + (d - 1 - A)) (by omega)]
    congr 1; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G2[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e0 e1 e2 e3 e4
  have M := xjo7_li (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (ra := ra2)
    (s := { s with buf := s.buf ++ Jit.emitB 0 1 0x89 5 false 7 0 })
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide) (by omega) (by omega)
    (by have := xp_emitB_len 0 1 0x89 5 false 7 0; simp only [List.length_append]; omega)
  rw [h4c, show S - 24#64 - BitVec.ofNat 64 (8 * 38) = S - 328#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs38 Hos Hst Ha
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs39 Hos Hst
  subst hra2
  have U := xjo7_unlayc (S := S) 41 3 38 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs39 Hz]
  · iframe
  have g4' : (f3 .GPR)[4]! = S - 16#64 := by rw [h43]; bv_omega
  have g15' : (f3 .GPR)[15]! = BitVec.ofNat 64 A := by rw [hk3 15 (by decide), hk1 15 (by decide), g15]
  have gk' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G2[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  clear M hk3 hk1 h4c h7c h6c h2c h43 hcfg hrip hgpr
  -- LI(j, RDX, argc)
  have L := xjo7_layc (S := S) 41 3 38 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs38, ⟨%wa, Ha⟩, Hz⟩ := L $$ Hs
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  have e0 := hgpr
  xstep Hc
  have e1 := hgpr
  xstep Hc
  have e2 := hgpr
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40c145#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [g4', show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra3; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4']; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4']; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 2 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]! = BitVec.ofInt 64 (A : Int) := by
    simp only [gpr32, hgpr, e2, e1, e0]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g15']
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G3[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear e0 e1 e2
  have M := xjo7_li (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (ra := ra3)
    (s := { s with buf := (s.buf ++ Jit.emitB 0 1 0x89 5 false 7 0 ++
      Jit.liB 6 ((fi.fc.nlocals : Int) + ((d - 1 - A : Nat) : Int))) })
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide) (by omega) (by omega)
    (by have := xp_emitB_len 0 1 0x89 5 false 7 0
        have := xjo7_liB_len (d := 6) (v := (fi.fc.nlocals : Int) + ((d - 1 - A : Nat) : Int))
        simp only [List.length_append]; omega)
  rw [h4c, show S - 24#64 - BitVec.ofNat 64 (8 * 38) = S - 328#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs38 Hos Hst Ha
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Hs39 Hos Hst
  subst hra3
  have U := xjo7_unlayc (S := S) 41 3 38 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs39 Hz]
  · iframe
  have g4'' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  have gk'' : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G2[i]! := fun i hi => (hk4 i hi).trans ((hk1 i hi).trans (gk' i hi))
  clear M hk4 hk1 h4c h7c h6c h2c h44 hcfg hrip hgpr
  -- CALL_M(j, R_HELPERS, H_CALL)
  have L := xjo7_layc (S := S) 41 3 24 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs24, ⟨%wa, Ha⟩, Hz⟩ := L $$ Hs
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc
  xstep Hc
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40c154#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra4)
  all_goals try (rw [g4'', show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra4; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g4'']; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4'']; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 56 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G4[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo7_callm (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (ra := ra4)
    (s := { s with buf := (s.buf ++ Jit.emitB 0 1 0x89 5 false 7 0 ++
      Jit.liB 6 ((fi.fc.nlocals : Int) + ((d - 1 - A : Nat) : Int)) ++ Jit.liB 2 (A : Int)) })
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c (by decide) (by decide)
    (by have := xp_emitB_len 0 1 0x89 5 false 7 0
        have := xjo7_liB_len (d := 6) (v := (fi.fc.nlocals : Int) + ((d - 1 - A : Nat) : Int))
        have := xjo7_liB_len (d := 2) (v := (A : Int))
        simp only [List.length_append]; omega)
  rw [h4c, show S - 24#64 - BitVec.ofNat 64 (8 * 24) = S - 216#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs24 Hos Hst Ha
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Hs25 Hos Hst
  subst hra4
  have U := xjo7_unlayc (S := S) 41 3 24 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs25 Hz]
  · iframe
  have k5 : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G2[i]! := fun i hi => (hk5 i hi).trans ((hk1 i hi).trans (gk'' i hi))
  iapply K $$ %f5 %⟨hcfg5, hrip5, by rw [h45]; bv_omega, by rw [k5 5 (by decide), g5],
    fun i hi => by
      have hi' : i ∈ calleeSaved := by
        simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> decide
      rw [k5 i hi', gk i hi]⟩ Hs Hos Hst

end

end SafeJIT.X86.Sep
