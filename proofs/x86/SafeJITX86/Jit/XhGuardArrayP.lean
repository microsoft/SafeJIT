/-
`guard_array`: the prologue (`0x40d160`–`0x40d17a`): five pushes and the
`stype[k] == AT_ARRAY` test.
-/
import SafeJITX86.Jit.XhGuardArrayBase

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xga_pro {Gr : Vector (BitVec 64) 16} {f : Regs} {sp j pmp : Addr} {k : Nat} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d160#64) (hG : f .GPR = Gr) (h4 : Gr[4]! = sp) (h7 : Gr[7]! = j)
    (h6 : Gr[6]!.setWidth 32 = BitVec.ofNat 32 k) (hk : k < s.stype.length) :
    ⊢ codeAt 0x40d160#64 xgaCode -∗ slots (sp - 40) 5 -∗ xjSt j pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = (if s.stype.getD k 0 = 4 then 0x40d180#64 else 0x40d220#64) ∧
          (f' .GPR)[4]! = sp - 40 ∧ (f' .GPR)[3]! = j ∧ (f' .GPR)[7]! = j ∧
          (f' .GPR)[12]! = BitVec.ofNat 64 k ∧ (f' .GPR)[15]! = Gr[15]!⌝ -∗
        bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
        bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
        bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ xjSt j pmp s -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG2 : f .GPR = G1 at *
  subst hG
  iintro #Hc Hs HS K
  ihave ⟨⟨%w0, P0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, P1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, P2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, P3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, P4⟩, -⟩ := slots_succ.1 $$ Hs
  rw [show sp - 40 + 8 = sp - 32 by bv_omega, show sp - 32 + 8 = sp - 24 by bv_omega,
    show sp - 24 + 8 = sp - 16 by bv_omega, show sp - 16 + 8 = sp - 8 by bv_omega]
  rw [ptsN_eq_bytes 8 (sp - 40) w0, ptsN_eq_bytes 8 (sp - 32) w1, ptsN_eq_bytes 8 (sp - 24) w2,
    ptsN_eq_bytes 8 (sp - 16) w3, ptsN_eq_bytes 8 (sp - 8) w4]
  ihave ⟨HT, Hback⟩ := xga_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  obtain ⟨b14, hb14⟩ : ∃ v : BitVec 64, v = G1[14]! := ⟨_, rfl⟩
  xstep Hc with P4 writes (bytesOf 8 b14)
  all_goals try (rw [h4])
  all_goals try (subst hb14; mside)
  have e1 := hgpr
  generalize hG3 : f .GPR = G2 at *
  obtain ⟨b13, hb13⟩ : ∃ v : BitVec 64, v = G1[13]! := ⟨_, rfl⟩
  xstep Hc with P3 writes (bytesOf 8 b13)
  all_goals try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; rw [show sp - 8 - 8 = sp - 16 by bv_omega])
  all_goals try (subst hb13; mside)
  have e2 := hgpr
  generalize hG4 : f .GPR = G3 at *
  have t2 : G3[4]! - 8 = sp - 24 := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [e1]
    simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have v2 : G3[12]! = G1[12]! := by
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  obtain ⟨b12, hb12⟩ : ∃ v : BitVec 64, v = G1[12]! := ⟨_, rfl⟩
  xstep Hc with P2 writes (bytesOf 8 b12)
  all_goals try (rw [t2])
  all_goals try (rw [v2])
  all_goals try (subst hb12; mside)
  have e3 := hgpr
  generalize hG5 : f .GPR = G4 at *
  have hx6 : gpr32 f 6 = BitVec.ofNat 32 k := by
    unfold gpr32; rw [hG5, e3]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h6]
  xstep Hc
  rw [hx6, cs_sext_ofNat (by omega)] at hgpr
  have e4 := hgpr
  generalize hG6 : f .GPR = G5 at *
  have t4 : G5[4]! - 8 = sp - 32 := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e3]
    simp (disch := decide) only [vector_set!_getElem!_self, t2]; bv_omega
  have v4 : G5[5]! = G1[5]! := by
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  obtain ⟨b5, hb5⟩ : ∃ v : BitVec 64, v = G1[5]! := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 b5)
  all_goals try (rw [t4])
  all_goals try (rw [v4])
  all_goals try (subst hb5; mside)
  have e5 := hgpr
  generalize hG7 : f .GPR = G6 at *
  have t5 : G6[4]! - 8 = sp - 40 := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_self, t4]; bv_omega
  have v5 : G6[3]! = G1[3]! := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
  obtain ⟨b3, hb3⟩ : ∃ v : BitVec 64, v = G1[3]! := ⟨_, rfl⟩
  xstep Hc with P0 writes (bytesOf 8 b3)
  all_goals try (rw [t5])
  all_goals try (rw [v5])
  all_goals try (subst hb3; mside)
  have e6 := hgpr
  have r7 : G6[7]! = j := by
    rw [e5]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e4]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e3]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [e2]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h7]
  rw [ptsN_eq_bytes 8 (j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [r7])
  all_goals try mside
  have e7 := hgpr
  xstep Hc
  have e8 := hgpr
  subst e5 e4 e3 e2 e1
  ihave ⟨Bk, Kb⟩ := xga_byte_at _ k ps (by simp; omega) $$ Ms
  xstep Hc with Bk (v := ((s.stype.map (BitVec.ofNat 8))[k]! : BitVec (8 * 1)))
  all_goals try (simp (disch := decide) only [hgpr, e8, e7, e6, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try mside
  all_goals try pside
  have hb : (s.stype.map (BitVec.ofNat 8))[k]! = BitVec.ofNat 8 (s.stype.getD k 0) := by
    simp [List.getD_eq_getElem?_getD, hk]
  have hT : s.stype.getD k 0 < 256 := by
    apply hT1; simp [List.getD_eq_getElem?_getD, hk]
  have hq : (BitVec.ofNat 8 (s.stype.getD k 0) - 4#8 == 0) = decide (s.stype.getD k 0 = 4) := by
    by_cases h : s.stype.getD k 0 = 4
    · rw [h]; decide
    · rw [decide_eq_false h, beq_eq_false_iff_ne]; intro he
      have h2 : BitVec.ofNat 8 (s.stype.getD k 0) = 4#8 := by bv_omega
      have := congrArg BitVec.toNat h2; simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt hT] at this; exact h this
  rw [hb, hq] at hzf
  xstep Hc
  have hr : f .RIP = (if s.stype.getD k 0 = 4 then 0x40d180#64 else 0x40d220#64) := by
    rw [hrip]; by_cases h : s.stype.getD k 0 = 4 <;> simp only [h, decide_true, decide_false, ↓reduceIte] <;> decide
  have hF : Cfg f ∧ f .RIP = (if s.stype.getD k 0 = 4 then 0x40d180#64 else 0x40d220#64) ∧
      (f .GPR)[4]! = sp - 40 ∧ (f .GPR)[3]! = j ∧ (f .GPR)[7]! = j ∧
      (f .GPR)[12]! = BitVec.ofNat 64 k ∧ (f .GPR)[15]! = G1[15]! := by
    refine ⟨hcfg, hr, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch := decide) only [hgpr, e8, e7, e6, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4, h7]
    bv_omega
  ihave Ms := Kb $$ %((s.stype.map (BitVec.ofNat 8))[k]! : BitVec (8 * 1)) Bk
  ihave Pps := ptsN_of_bytes $$ Pps
  have hqs : (s.stype.map (BitVec.ofNat 8)).set k (s.stype.map (BitVec.ofNat 8))[k]! = s.stype.map (BitVec.ofNat 8) := by
    rw [getElem!_pos _ k (by simp; omega)]; exact List.set_getElem_self _
  rw [hqs]
  subst hb3 hb5 hb12 hb13 hb14
  iapply K $$ %f %hF P0 P1 P2 P3 P4
  iapply Hback
  iexists ps, pq, pl
  isplitr
  · ipureintro; exact ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩
  iframe Pps; iframe Ppq; iframe Ppl; iframe Mq; iframe Ml
  iframe
  ipureintro; exact hms

end SafeJIT.X86.Sep
