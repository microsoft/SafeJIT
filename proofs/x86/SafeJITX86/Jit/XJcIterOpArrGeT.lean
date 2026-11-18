import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpSst

/-! # `xji_case` for `GET_ELEM`: the two `store_stack(j, T0, d - 2, AT_UNKNOWN)` tails

The generic path's (`0x40c4bd`, `rsp = S - 16`, then `pop r10; pop r11`) and the array path's
(`0x40cf45`, `rsp = S - 32`, then `add $0x20, rsp`); the slot index is the spill at `S + 8`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo12GeTGCode : List Byte :=
  [0x48, 0x8b, 0x84, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x4c, 0x8b, 0x54, 0x24, 0x18, 0x42, 0xc6, 0x04,
   0x10, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x42, 0xc7, 0x04, 0x90, 0xff, 0xff,
   0xff, 0xff, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x41, 0x5a, 0x41, 0x5b, 0xe9, 0x31, 0xf2,
   0xff, 0xff]

def xjo12GeTACode : List Byte :=
  [0x48, 0x8b, 0x84, 0x24, 0xc0, 0x01, 0x00, 0x00, 0x4c, 0x8b, 0x54, 0x24, 0x28, 0x42, 0xc6, 0x04,
   0x10, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x01, 0x00, 0x00, 0x42, 0xc7, 0x04, 0x90, 0xff, 0xff,
   0xff, 0xff, 0x8b, 0x84, 0x24, 0xb8, 0x01, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x20, 0xe9, 0xa9, 0xe7,
   0xff, 0xff]

theorem xjo12_tg_code : textCode ⊢ codeAt 0x40c4bd#64 xjo12GeTGCode := textCode_code (by decide +kernel)
theorem xjo12_ta_code : textCode ⊢ codeAt 0x40cf45#64 xjo12GeTACode := textCode_code (by decide +kernel)

variable [HG : HeapGS]

section

set_option maxHeartbeats 8000000 in
theorem xjo12_tg {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp : Addr} {s : Jit.JS} {k : Nat}
    {wa wb : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c4bd#64) (h4 : (f .GPR)[4]! = S - 16#64)
    (hk : k < s.stype.length) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗ bytesAt (S + 8#64) rwPerm (bytesOf 8 (BitVec.ofNat 64 k)) -∗
      bytesAt (S - 16#64) rwPerm (bytesOf 8 wa) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wb) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 10 → i ≠ 11 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 8 (BitVec.ofNat 64 k)) -∗ bytesAt (S - 16#64) rwPerm (bytesOf 8 wa) -∗ bytesAt (S - 8#64) rwPerm (bytesOf 8 wb) -∗
        xjSt (S + 0x60#64) pmp { s with stype := s.stype.set k 0, ssrc := s.ssrc.set k (-1) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR HS Hr Ha Hb K
  ihave #Hc := (rtCtx_text.trans xjo12_tg_code) $$ HR
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4, show S - 16#64 + 432#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  xstep Hc with Hr (v := BitVec.ofNat 64 k)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 16#64 + 24#64 = S + 8#64 by bv_omega])
  all_goals try mside
  all_goals try pside
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ k ps (by simp; omega) $$ Ms
  xstep Hc with Bk writes (bytesOf 1 (0#8 : BitVec 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try mside
  all_goals try pside
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 16#64 + 440#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try mside
  have hks : k < s.ssrc.length := by omega
  ihave ⟨Wk, Kw⟩ := xgi_word_at _ k pq (by simp; omega) $$ Mq
  have hsh : BitVec.ofNat 64 k <<< 2#2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have ha : pq + BitVec.ofNat 64 (4 * k) = (f .GPR)[0]! + (f .GPR)[10]! <<< 2#2 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hsh]
  have hG1e := hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ha]
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  generalize (List.map (BitVec.ofInt 32) s.ssrc)[k]! = w0
  xstep Hc with Wk writes (bytesOf 4 w1)
  all_goals try (subst hw1; xjo5_wside)
  subst hw1
  ihave Ms := Kb $$ %(0#8) Bk
  ihave Mq := Kw $$ %(0xffffffff#32) Wk
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hst' : (s.stype.set k 0).map (BitVec.ofNat 8) = (s.stype.map (BitVec.ofNat 8)).set k 0#8 := by
    rw [List.map_set]
  have hsq' : (s.ssrc.set k (-1)).map (BitVec.ofInt 32) = (s.ssrc.map (BitVec.ofInt 32)).set k 0xffffffff#32 := by
    rw [List.map_set, show BitVec.ofInt 32 (-1) = 0xffffffff#32 by decide]
  have hI : ∀ ws : List (BitVec 32), (xjI32 ws).length = 4 * ws.length := fun ws => intsBytes_length ws
  have hT1' : ∀ t ∈ s.stype.set k 0, t < 256 := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT1 t h
    · omega
  have hT3' : ∀ x ∈ s.ssrc.set k (-1), -1 ≤ x ∧ x < s.ltype.length := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT3 t h
    · omega
  ihave HS := Hback $$ %(s.stype.set k 0) %(s.ssrc.set k (-1)) %s.ltype [Pps Ppq Ppl Ms1 Ms2 Ms Mq1 Mq2 Mq Ml]
  · iexists ps, pq, pl
    isplitr
    · ipureintro
      exact ⟨by simp [hTsl], by simp [hTst], hTl1, hTlt, hT1', hT2, hT3'⟩
    iframe Pps; iframe Ppq; iframe Ppl
    simp only [List.length_set, List.length_map]
    rw [hst', hsq']
    iframe
    isplitr; · ipureintro; exact ⟨hms.1, hms.2.1, hms.2.2.1, by simp⟩
    ipureintro; exact ⟨hmq.1, hmq.2.1, hmq.2.2.1, by rw [hI]; simp⟩
  ihave ⟨Hn, HS⟩ := xjo5_ng $$ HS
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (simp (disch := decide) only [hG1e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 16#64 + 424#64 = S + 0x60#64 + 312#64 by bv_omega])
  all_goals try mside
  all_goals try xjo5_wside
  have e1 := hgpr
  xstep Hc with Ha (v := wa)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG1e, h4])
  all_goals try mside
  all_goals try pside
  xstep Hc with Hb (v := wb)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hG1e, h4])
  all_goals try (rw [show S - 16#64 + 8 = S - 8#64 by bv_omega])
  all_goals try mside
  all_goals try pside
  xstep Hc
  ihave HS := HS $$ Hn
  have hpure : Cfg f ∧ f .RIP = 0x40b720#64 ∧ (f .GPR)[4]! = S ∧
      gpr32 f 0 = BitVec.ofNat 32 s.guards.length ∧
      ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 10 → i ≠ 11 → (f .GPR)[i]! = G0[i]! := by
    refine ⟨hcfg, hrip, ?_, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1, hG1e, h4]
      bv_omega
    · simp only [gpr32]; rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
      apply BitVec.eq_of_toNat_eq; simp
    · intro i h0' h4' h10' h11'
      rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, e1, hG1e, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h10'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h11')]
  iapply K $$ %f %hpure Hr Ha Hb HS

set_option maxHeartbeats 8000000 in
theorem xjo12_ta {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {S pmp : Addr} {s : Jit.JS} {k : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cf45#64) (h4 : (f .GPR)[4]! = S - 32#64)
    (hk : k < s.stype.length) :
    ⊢ □ rtCtx pm -∗ xjSt (S + 0x60#64) pmp s -∗ bytesAt (S + 8#64) rwPerm (bytesOf 8 (BitVec.ofNat 64 k)) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 10 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 8 (BitVec.ofNat 64 k)) -∗ 
        xjSt (S + 0x60#64) pmp { s with stype := s.stype.set k 0, ssrc := s.ssrc.set k (-1) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR HS Hr K
  ihave #Hc := (rtCtx_text.trans xjo12_ta_code) $$ HR
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4, show S - 32#64 + 448#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  xstep Hc with Hr (v := BitVec.ofNat 64 k)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 32#64 + 40#64 = S + 8#64 by bv_omega])
  all_goals try mside
  all_goals try pside
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ k ps (by simp; omega) $$ Ms
  xstep Hc with Bk writes (bytesOf 1 (0#8 : BitVec 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try mside
  all_goals try pside
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 32#64 + 456#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try mside
  have hks : k < s.ssrc.length := by omega
  ihave ⟨Wk, Kw⟩ := xgi_word_at _ k pq (by simp; omega) $$ Mq
  have hsh : BitVec.ofNat 64 k <<< 2#2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  have ha : pq + BitVec.ofNat 64 (4 * k) = (f .GPR)[0]! + (f .GPR)[10]! <<< 2#2 := by
    simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, hsh]
  have hG1e := hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ha]
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  generalize (List.map (BitVec.ofInt 32) s.ssrc)[k]! = w0
  xstep Hc with Wk writes (bytesOf 4 w1)
  all_goals try (subst hw1; xjo5_wside)
  subst hw1
  ihave Ms := Kb $$ %(0#8) Bk
  ihave Mq := Kw $$ %(0xffffffff#32) Wk
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hst' : (s.stype.set k 0).map (BitVec.ofNat 8) = (s.stype.map (BitVec.ofNat 8)).set k 0#8 := by
    rw [List.map_set]
  have hsq' : (s.ssrc.set k (-1)).map (BitVec.ofInt 32) = (s.ssrc.map (BitVec.ofInt 32)).set k 0xffffffff#32 := by
    rw [List.map_set, show BitVec.ofInt 32 (-1) = 0xffffffff#32 by decide]
  have hI : ∀ ws : List (BitVec 32), (xjI32 ws).length = 4 * ws.length := fun ws => intsBytes_length ws
  have hT1' : ∀ t ∈ s.stype.set k 0, t < 256 := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT1 t h
    · omega
  have hT3' : ∀ x ∈ s.ssrc.set k (-1), -1 ≤ x ∧ x < s.ltype.length := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT3 t h
    · omega
  ihave HS := Hback $$ %(s.stype.set k 0) %(s.ssrc.set k (-1)) %s.ltype [Pps Ppq Ppl Ms1 Ms2 Ms Mq1 Mq2 Mq Ml]
  · iexists ps, pq, pl
    isplitr
    · ipureintro
      exact ⟨by simp [hTsl], by simp [hTst], hTl1, hTlt, hT1', hT2, hT3'⟩
    iframe Pps; iframe Ppq; iframe Ppl
    simp only [List.length_set, List.length_map]
    rw [hst', hsq']
    iframe
    isplitr; · ipureintro; exact ⟨hms.1, hms.2.1, hms.2.2.1, by simp⟩
    ipureintro; exact ⟨hmq.1, hmq.2.1, hmq.2.2.1, by rw [hI]; simp⟩
  ihave ⟨Hn, HS⟩ := xjo5_ng $$ HS
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (simp (disch := decide) only [hG1e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S - 32#64 + 440#64 = S + 0x60#64 + 312#64 by bv_omega])
  all_goals try mside
  all_goals try xjo5_wside
  have e1 := hgpr
  xstep Hc
  xstep Hc
  ihave HS := HS $$ Hn
  have hpure : Cfg f ∧ f .RIP = 0x40b720#64 ∧ (f .GPR)[4]! = S ∧
      gpr32 f 0 = BitVec.ofNat 32 s.guards.length ∧
      ∀ i, i ≠ 0 → i ≠ 4 → i ≠ 10 → (f .GPR)[i]! = G0[i]! := by
    refine ⟨hcfg, hrip, ?_, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1, hG1e, h4]
      bv_omega
    · simp only [gpr32]; rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
      apply BitVec.eq_of_toNat_eq; simp
    · intro i h0' h4' h10'
      rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, e1, hG1e, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h4'),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h10')]
  iapply K $$ %f %hpure Hr HS

end

end SafeJIT.X86.Sep
