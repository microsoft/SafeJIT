import SafeJITX86.Jit.XJcIterOpSlLoop

/-! # `xji_case`: the tail of `SET_LOCAL` (`0x40c68c`)

The `ssrc` loop, then `j->ltype[l] = j->stype[d - 1];` and the loop's tail with `eax = nguards`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `SET_LOCAL`'s new `ssrc` (as in `genInsn`). -/
def xjoSlSrc (ss : List Int) (d l : Nat) : List Int :=
  (List.range ss.length).map fun (k : Nat) =>
    if (k : Int) < (d : Int) - 1 ∧ ss.getD k (-1) = (l : Int) then -1 else ss.getD k (-1)

theorem xjo5_i32_eq (x : Int) (l : Nat) (h1 : -1 ≤ x) (h2 : x < 2 ^ 28) (hl : l < 2 ^ 28) :
    BitVec.ofInt 32 x = BitVec.ofNat 32 l ↔ x = (l : Int) := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofInt, BitVec.toNat_ofNat] at this
    omega
  · intro h; subst h; apply BitVec.eq_of_toNat_eq; simp

theorem xjo5_slsrc_clr (ss : List Int) (d l : Nat) (hl : l < 2 ^ 28)
    (hb : ∀ x ∈ ss, -1 ≤ x ∧ x < 2 ^ 28) :
    xjoClr (ss.map (BitVec.ofInt 32)) (BitVec.ofNat 32 l) 0 (d - 1) = (xjoSlSrc ss d l).map (BitVec.ofInt 32) := by
  apply List.ext_getElem (by simp [xjoClr, xjoSlSrc])
  intro i h1 h2
  simp only [xjoClr, xjoSlSrc, List.getElem_mapIdx, List.getElem_map, List.getElem_range]
  replace h1 : i < ss.length := by simpa [xjoSlSrc] using h2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  have hx := hb _ (List.getElem_mem h1)
  simp only [xjo5_i32_eq _ _ hx.1 hx.2 hl]
  by_cases hc : i < d - 1 ∧ ss[i] = (l : Int)
  · rw [if_pos ⟨Nat.zero_le _, hc⟩, if_pos ⟨by omega, hc.2⟩]; rfl
  · rw [if_neg (fun h => hc h.2), if_neg (fun h => hc ⟨by omega, h.2⟩)]

theorem xjo5_zx16 (l : Nat) (h : l < 2 ^ 16) :
    BitVec.setWidth 64 (BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.ofNat 32 l))) = BitVec.ofNat 64 l := by
  apply BitVec.eq_of_toNat_eq; simp; omega

variable [G : EngineGS] [HG : HeapGS]

set_option maxHeartbeats 8000000 in
/-- From `0x40c6c7`: `j->ltype[l] = j->stype[d - 1]`, `eax = nguards`, to `0x40b720`. -/
theorem xjo5_slfin {E : CoPset} {Φ : Byte → IP} {f : Regs} {S pmp : Addr} {s : Jit.JS} {d l : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c6c7#64) (h4 : (f .GPR)[4]! = S)
    (h0 : (f .GPR)[0]! = BitVec.setWidth 64 (BitVec.ofNat 32 d))
    (h11 : (f .GPR)[11]! = BitVec.setWidth 64 (BitVec.ofNat 32 l))
    (hd1 : 1 ≤ d) (hd2 : d < 2 ^ 15) (hl2 : l < 2 ^ 16)
    (hk : d - 1 < s.stype.length) (hl : l < s.ltype.length) :
    ⊢ codeAt 0x40c68c#64 xjoSlTCode -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp { s with ltype := s.ltype.set l (s.stype.getD (d - 1) 0) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HS K
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Ms⟩
  icases Ml with ⟨%hml, Ml1, Ml2, Ml⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 320#64) ps]
  xstep Hc with Pps (v := ps)
  all_goals try (rw [h4, show S + 416#64 = S + 0x60#64 + 320#64 by bv_omega])
  all_goals try mside
  xstep Hc
  rw [h0, xjo5_sx16b d hd2] at hgpr
  ihave ⟨Bk, Kb⟩ := xgi_byte_at _ (d - 1) ps (by simp; omega) $$ Ms
  generalize hbk : (List.map (BitVec.ofNat 8) s.stype)[d - 1]! = b0
  xstep Hc with Bk (v := b0)
  all_goals try (rw [xjo5_am1 _ _ hd1 hd2])
  all_goals try mside
  all_goals try xjo5_wside
  ihave Ms := Kb $$ %b0 Bk
  rw [← hbk, xjo5_set_self _ _ (by simp; omega)]
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 336#64) pl]
  xstep Hc with Ppl (v := pl)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S + 432#64 = S + 0x60#64 + 336#64 by bv_omega])
  all_goals try mside
  xstep Hc
  ihave ⟨Bl, Kl⟩ := xgi_byte_at _ l pl (by simp; omega) $$ Ml
  generalize (List.map (BitVec.ofNat 8) s.ltype)[l]! = b1
  xstep Hc with Bl writes (bytesOf 1 b0)
  all_goals try (rw [h11, xjo5_zx16 l hl2])
  all_goals try mside
  all_goals try xjo5_wside
  ihave Ml := Kl $$ %b0 Bl
  ihave Pps := ptsN_of_bytes $$ Pps
  ihave Ppl := ptsN_of_bytes $$ Ppl
  rw [xjo5_map_get _ _ _ 0 (by omega)] at hbk
  have hlt' : (s.ltype.set l (s.stype.getD (d - 1) 0)).map (BitVec.ofNat 8) = (s.ltype.map (BitVec.ofNat 8)).set l b0 := by
    rw [List.map_set, hbk]
  have hT2' : ∀ t ∈ s.ltype.set l (s.stype.getD (d - 1) 0), t < 256 := by
    intro t ht
    rcases List.mem_or_eq_of_mem_set ht with h | h
    · exact hT2 t h
    · rw [h, xjo5_getD _ _ _ (by omega)]; exact hT1 _ (List.getElem_mem _)
  ihave HS := Hback $$ %s.stype %s.ssrc %(s.ltype.set l (s.stype.getD (d - 1) 0))
    [Pps Ppq Ppl Ms1 Ms2 Ms Mq Ml1 Ml2 Ml]
  · iexists ps, pq, pl
    isplitr
    · ipureintro
      exact ⟨hTsl, hTst, by simp [hTl1], by simp [hTlt], hT1, hT2', by simpa using hT3⟩
    iframe Pps; iframe Ppq; iframe Ppl
    simp only [List.length_set]
    rw [hlt']
    iframe
    isplitr; · ipureintro; exact ⟨hms.1, hms.2.1, hms.2.2.1, by simp⟩
    ipureintro; exact ⟨hml.1, hml.2.1, hml.2.2.1, by simp⟩
  have hG1e := hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨Hn, HS⟩ := xjo5_ng $$ HS
  xstep Hc with Hn (v := BitVec.ofNat 32 s.guards.length)
  all_goals try (simp (disch := decide) only [hG1e, vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (rw [show S + 408#64 = S + 0x60#64 + 312#64 by bv_omega])
  all_goals try mside
  all_goals try xjo5_wside
  xstep Hc
  ihave HS := HS $$ Hn
  iapply K
  · ipureintro
    refine ⟨hcfg, hrip, ?_, ?_⟩
    · simp only [gpr32]; rw [hgpr]
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; simp
    · intro i h0' h1' h2'
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), hG1e]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h0'), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1'),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2')]
  · iexact HS

set_option maxHeartbeats 8000000 in
/-- From `0x40c68c` (`rsp = S`, `r10d = d - 1`, `eax = d`, `r11d = r15 = l`, `rbp = d`): the
`ssrc` loop and `xjo5_slfin`. -/
theorem xjo5_slt {E : CoPset} {Φ : Byte → IP} {f : Regs} {S pmp : Addr} {s : Jit.JS} {d l : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40c68c#64) (h4 : (f .GPR)[4]! = S)
    (h0 : (f .GPR)[0]! = BitVec.setWidth 64 (BitVec.ofNat 32 d))
    (h11 : (f .GPR)[11]! = BitVec.setWidth 64 (BitVec.ofNat 32 l))
    (h10 : gpr32 f 10 = BitVec.ofNat 32 (d - 1)) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 d)
    (h15 : gpr32 f 15 = BitVec.ofNat 32 l)
    (hd1 : 1 ≤ d) (hd2 : d < 2 ^ 15) (hl2 : l < 2 ^ 16)
    (hk : d ≤ s.stype.length) (hl : l < s.ltype.length) :
    ⊢ codeAt 0x40c68c#64 xjoSlTCode -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ gpr32 f' 0 = BitVec.ofNat 32 s.guards.length ∧
          ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 6 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        xjSt (S + 0x60#64) pmp { s with ssrc := xjoSlSrc s.ssrc d l, ltype := s.ltype.set l (s.stype.getD (d - 1) 0) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #Hc HS K
  ihave ⟨HT, Hback⟩ := xgi_xjT $$ HS
  unfold xjTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Pps, Ppq, Ppl, Ms, Mq, Ml⟩
  unfold mblock
  icases Mq with ⟨%hmq, Mq1, Mq2, Mq⟩
  obtain ⟨hTsl, hTst, hTl1, hTlt, hT1, hT2, hT3⟩ := hinv
  have hb3 : ∀ x ∈ s.ssrc, -1 ≤ x ∧ x < 2 ^ 28 := fun x hx => ⟨(hT3 x hx).1, by have := (hT3 x hx).2; omega⟩
  have hsrc := xjo5_slsrc_clr s.ssrc d l (by omega) hb3
  ihave Kp : (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40c6c7#64 ∧ ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 6 → (f' .GPR)[i]! = G0[i]!⌝ -∗
      ptsN (S + 0x60#64 + 328#64) (.own 1) rwPerm 8 pq -∗
      bytesAt pq rwPerm (xjI32 (xjoClr (s.ssrc.map (BitVec.ofInt 32)) (BitVec.ofNat 32 l) 0 (d - 1))) -∗
      WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) $$ [Hback Pps Ppl Ms Mq1 Mq2 Ml K]
  · iintro %f' %⟨hc', hr', hp'⟩ Ppq Mq
    rw [hsrc]
    ihave HS := Hback $$ %s.stype %(xjoSlSrc s.ssrc d l) %s.ltype [Pps Ppq Ppl Ms Mq1 Mq2 Mq Ml]
    · iexists ps, pq, pl
      isplitr
      · ipureintro
        refine ⟨by simp [xjoSlSrc, hTsl], hTst, hTl1, hTlt, hT1, hT2, ?_⟩
        intro x hx
        simp only [xjoSlSrc, List.mem_map, List.mem_range] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
        have := hT3 _ (List.getElem_mem hk)
        split <;> omega
      iframe Pps; iframe Ppq; iframe Ppl; iframe Ms; iframe Ml
      have hlen : (xjoSlSrc s.ssrc d l).length = s.ssrc.length := by simp [xjoSlSrc]
      rw [hlen]
      iframe
      ipureintro; exact ⟨hmq.1, hmq.2.1, hmq.2.2.1, (intsBytes_length _).trans (by simp [hlen])⟩
    iapply (xjo5_slfin (s := { s with ssrc := xjoSlSrc s.ssrc d l }) hc' hr'
      (by rw [hp' 4 (by decide) (by decide) (by decide), h4])
      (by rw [hp' 0 (by decide) (by decide) (by decide), h0])
      (by rw [hp' 11 (by decide) (by decide) (by decide), h11]) hd1 hd2 hl2 (by simp; omega) hl) $$ Hc HS
    iintro %f2 %⟨hc2, hr2, hg2, hp2⟩ HS
    iapply K $$ %f2 %⟨hc2, hr2, hg2, fun i a b c e => (hp2 i a b c).trans (hp' i b c e)⟩ HS
  xstep Hc
  xstep Hc
  rw [h10] at hrip
  have hG' := hgpr
  by_cases hd : d = 1
  · subst hd
    rw [if_pos (by left; rfl)] at hrip
    simp only [Nat.sub_self, xjo5_clr_nil]
    iapply Kp $$ %f %⟨hcfg, hrip, fun i _ _ _ => by rw [hgpr]⟩ Ppq Mq
  rw [if_neg (by
    have e1 : (BitVec.ofNat 32 (d - 1) == 0) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have e2 : (BitVec.ofNat 32 (d - 1)).msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    rw [e1, e2]; decide)] at hrip
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 328#64) pq]
  xstep Hc with Ppq (v := pq)
  all_goals try (simp (disch := decide) only [hgpr, h4])
  all_goals try (rw [show S + 424#64 = S + 0x60#64 + 328#64 by bv_omega])
  all_goals try mside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  rw [h5] at hgpr
  have hm2 : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 d + 18446744073709551614#64)) <<< 2#2 =
      BitVec.ofNat 64 (4 * (d - 2)) := by
    have e : BitVec.ofNat 64 d = BitVec.ofNat 64 (d - 2) + 2#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [e, show BitVec.ofNat 64 (d - 2) + 2#64 + 18446744073709551614#64 = BitVec.ofNat 64 (d - 2) by bv_decide]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [hm2] at hgpr
  have q1 : (f .GPR)[1]! = pq + BitVec.ofNat 64 (4 * 0) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; simp
  have q2 : (f .GPR)[2]! = pq + BitVec.ofNat 64 (4 * (0 + 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have q6 : (f .GPR)[6]! = pq + BitVec.ofNat 64 (4 * (d - 1)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have := pq.isLt
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have q15 : gpr32 f 15 = BitVec.ofNat 32 l := by
    simp only [gpr32] at h15 ⊢; rw [hG] at h15; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  have hdl : d - 1 ≤ (s.ssrc.map (BitVec.ofInt 32)).length := by simp; omega
  iapply (xjo5_slloop (pq := pq) (by omega) (d - 2) 0 f _ (by omega) hdl hcfg hrip q1 q2 q6 q15) $$ Hc Mq
  iintro %f' %⟨hc', hr', hp'⟩ Mq
  iapply Kp $$ %f' %⟨hc', hr', fun i a b c => by
    rw [hp' i a b, hgpr]
    simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm a), vector_set!_getElem!_ne _ _ _ _ (Ne.symm b),
      vector_set!_getElem!_ne _ _ _ _ (Ne.symm c)]⟩ Ppq Mq

  all_goals sorry

end SafeJIT.X86.Sep
