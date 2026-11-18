/-
`guard_array`: the `refine(j, k, AT_ARRAY)` tail (`0x409e6f`).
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

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 8000000 in
theorem xga_rf {f : Regs} {sp j pmp : Addr} {k : Nat} {r15 : BitVec 64} {os : OS} {s : Jit.JS}
    (hf : xgaR sp j k r15 f) (hrip : f .RIP = 0x409e6f#64) (hk : k < s.stype.length) :
    ⊢ codeAt 0x409c60#64 xgaCode -∗ slots (sp - 336) 37 -∗ xjOs os -∗ xjSt j pmp s -∗
      xgaQ E Φ sp j pmp k r15 os (fun r => r = 0x409d0e#64 ∨ r = 0x409e99#64) (xgaRf k s) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h3, h12, h15⟩ := hf
  generalize hG : f .GPR = G0 at *
  unfold xgaQ
  iintro #Hc Hs Hos HS K
  ihave ⟨HT, Hback⟩ := xga_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  icases Ml with ⟨%hml, Ml1, Ml2, Ml⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  rw [ptsN_eq_bytes 8 (j + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h3])
  all_goals try mside
  ihave ⟨Bk, Kb⟩ := xga_byte_at _ k ps (by simp; omega) $$ Ms
  xstep Hc with Bk writes (bytesOf 1 (4#8 : BitVec 8))
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12])
  all_goals try mside
  all_goals try pside
  rw [ptsN_eq_bytes 8 (j + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
  all_goals try mside
  have hks : k < s.ssrc.length := by omega
  ihave ⟨Wk, Kw⟩ := xga_word_at _ k pq (by simp; omega) $$ Mq
  have hsh : BitVec.ofNat 64 k <<< 2#2 = BitVec.ofNat 64 (4 * k) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  xstep Hc with Wk (v := (s.ssrc.map (BitVec.ofInt 32))[k]!)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h12, hsh])
  all_goals try mside
  all_goals try pside
  have hsrc : (s.ssrc.map (BitVec.ofInt 32))[k]! = BitVec.ofInt 32 (s.ssrc.getD k (-1)) := by
    simp [List.getD_eq_getElem?_getD, hks]
  rw [hsrc] at hgpr
  have hx : gpr32 f 0 = BitVec.ofInt 32 (s.ssrc.getD k (-1)) := by
    have e : ∀ x : BitVec 32, (BitVec.signExtend 64 x).setWidth 32 = x := by intro x; bv_decide
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e]
  have hsr : -1 ≤ s.ssrc.getD k (-1) ∧ s.ssrc.getD k (-1) < s.ltype.length := by
    apply hT3; simp [List.getD_eq_getElem?_getD, hks]
  xstep Hc
  xstep Hc
  rw [hx] at hrip
  have r3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h3]
  have r4 : (f .GPR)[4]! = sp - 40 := by simp (disch := decide) only [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by simp (disch := decide) only [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h12]
  have q15 : (f .GPR)[15]! = r15 := by simp (disch := decide) only [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  ihave Ms := Kb $$ %(4#8) Bk
  ihave Mq := Kw $$ %((s.ssrc.map (BitVec.ofInt 32))[k]!) Wk
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppq := ptsN_of_bytes $$ Ppq
  have hqs : (s.ssrc.map (BitVec.ofInt 32)).set k (s.ssrc.map (BitVec.ofInt 32))[k]! = s.ssrc.map (BitVec.ofInt 32) := by
    rw [getElem!_pos _ k (by simp; omega)]; exact List.set_getElem_self _
  rw [hqs]
  have hst' : (s.stype.set k 4).map (BitVec.ofNat 8) = (s.stype.map (BitVec.ofNat 8)).set k 4#8 := by
    rw [List.map_set]
  have hT1' : ∀ t ∈ s.stype.set k 4, t < 256 := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT1 t h
    · omega
  by_cases hneg : s.ssrc.getD k (-1) < 0
  · have hm1 : s.ssrc.getD k (-1) = -1 := by omega
    rw [hm1, if_pos (by decide)] at hrip
    have hR : xgaRf k s = { s with stype := s.stype.set k 4, ssrc := s.ssrc, ltype := s.ltype } := by
      unfold xgaRf; rw [if_neg (by omega)]
    rw [hR]
    iapply K $$ %f %⟨⟨hcfg, r4, r3, r12, q15⟩, Or.inl hrip⟩ Hs Hos
    iapply Hback
    iexists ps, pq, pl
    isplitr
    · ipureintro
      exact ⟨by simp [hTsl], by simp [hTst], hTl1, hTlt, hT1', hT2, hT3⟩
    iframe Pps; iframe Ppq; iframe Ppl
    simp only [List.length_set, List.length_map]
    rw [hst']
    iframe
    isplitr; · ipureintro; exact ⟨hms.1, hms.2.1, hms.2.2.1, trivial⟩
    isplitr; · ipureintro; exact hmq
    ipureintro; exact ⟨hml.1, hml.2.1, hml.2.2.1, trivial⟩
  · have hpos : 0 ≤ s.ssrc.getD k (-1) := by omega
    obtain ⟨n, hn⟩ : ∃ n : Nat, s.ssrc.getD k (-1) = n := ⟨(s.ssrc.getD k (-1)).toNat, by omega⟩
    have hnl : n < s.ltype.length := by omega
    have hmsb : (BitVec.ofInt 32 (n : Int)).msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    rw [hn, hmsb] at hrip
    simp only [BitVec.ofBool_false] at hrip
    rw [if_neg (by decide)] at hrip
    have hsx : BitVec.signExtend 64 (BitVec.ofInt 32 (n : Int)) = BitVec.ofNat 64 n := by
      rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [hn, hsx] at hgpr
    rw [ptsN_eq_bytes 8 (j + 336#64) pl]
    xstep Hc with Ppl (v := pl)
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    all_goals try mside
    ihave ⟨Bn, Kn⟩ := xga_byte_at _ n pl (by simp; omega) $$ Ml
    xstep Hc with Bn writes (bytesOf 1 (4#8 : BitVec 8))
    all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self])
    all_goals try mside
    all_goals try pside
    have t3 : (f .GPR)[3]! = j := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h3]
    have t4 : (f .GPR)[4]! = sp - 40 := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h4]
    have t12 : (f .GPR)[12]! = BitVec.ofNat 64 k := by
      simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h12]
    have t15 : (f .GPR)[15]! = r15 := by simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, h15]
    ihave Ml := Kn $$ %(4#8) Bn
    ihave Ppl := ptsN_of_bytes $$ Ppl
    have hR : xgaRf k s = { s with stype := s.stype.set k 4, ssrc := s.ssrc, ltype := s.ltype.set n 4 } := by
      unfold xgaRf; rw [if_pos hpos, hn]; rfl
    have hlt' : (s.ltype.set n 4).map (BitVec.ofNat 8) = (s.ltype.map (BitVec.ofNat 8)).set n 4#8 := by
      rw [List.map_set]
    have hT2' : ∀ t ∈ s.ltype.set n 4, t < 256 := by
      intro t ht
      rcases List.mem_or_eq_of_mem_set ht with h | h
      · exact hT2 t h
      · omega
    rw [hR]
    iapply K $$ %f %⟨⟨hcfg, t4, t3, t12, t15⟩, Or.inr hrip⟩ Hs Hos
    iapply Hback
    iexists ps, pq, pl
    isplitr
    · ipureintro
      exact ⟨by simp [hTsl], by simp [hTst], by simp [hTl1], by simp [hTlt], hT1', hT2',
        by simpa using hT3⟩
    iframe Pps; iframe Ppq; iframe Ppl
    simp only [List.length_set, List.length_map]
    rw [hst', hlt']
    iframe
    isplitr; · ipureintro; exact ⟨hms.1, hms.2.1, hms.2.2.1, trivial⟩
    isplitr; · ipureintro; exact hmq
    ipureintro; exact ⟨hml.1, hml.2.1, hml.2.2.1, trivial⟩
