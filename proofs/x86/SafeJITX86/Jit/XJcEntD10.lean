import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD9

/-! # The entry of `jit_compile`, part D: `put(j, 0xc3)` (`0x40b60a`) and `pc = 0` -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

omit J HG in
theorem xjd7_slotpc (S : Addr) :
    slots S 1 ⊢ ∃ bs : List Byte, ⌜bs.length = 4⌝ ∗ bytesAt S rwPerm bs ∗ anyBytes (S + 4#64) 4 := by
  iintro H
  ihave H := slots_any 1 S $$ H
  unfold anyBytes
  icases H with ⟨%bs, %hbs, Hb⟩
  rw [← List.take_append_drop 4 bs]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ Hb
  iexists (bs.take 4)
  isplitr
  · ipureintro; simp; omega
  isplitl [H1]
  · iexact H1
  iexists (bs.drop 4)
  isplitr
  · ipureintro; simp; omega
  · simp only [List.length_take, show min 4 bs.length = 4 by omega]; iexact H2

set_option maxHeartbeats 4000000 in
/-- `0x40b618`: store the `ret` byte, `pc = 0`, `rcx = pc_map`. -/
theorem xjd7_sn2 {f : Regs} {pm : Perm} {S p b pmp : Addr} {bs : List Byte} {cap n : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b618#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (bs.length - 1))
    (hsl : 2056 ≤ S.toNat) (h1 : 1 ≤ bs.length) (hlt : bs.length < cap)
    (hcap : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) (hn0 : 0 < n) (hn1 : n < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 n) -∗ slots S 1 -∗
      ptsN (S + 16#64) (.own 1) rwPerm 8 b -∗ ptsN (S + 0x60#64 + 24#64) (.own 1) rwPerm 8 pmp -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜XJcL f' S p pmp ∧ f' .RIP = 0x40b650#64⌝ -∗ xjcPc S 0 -∗ slots (S + 16#64) 1 -∗
        ptsN (S + 0x60#64 + 24#64) (.own 1) rwPerm 8 pmp -∗ xjBuf (S + 0x60#64) (bs ++ [0xc3]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #Hl Hs H16 Hpm Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cD $$ Ht
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := b) 1 (by omega) (by omega) $$ Bc
  ihave ⟨%bq, %hbq, Hq, Ha⟩ := xjd7_slotpc S $$ Hs
  generalize hG : f .GPR = G0 at *
  xstep Hc
  rw [ptsN_eq_bytes 8 (S + 16#64) b]
  xstep Hc with H16 (v := b)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xd7m
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 24#64) pmp]
  xstep Hc with Hpm (v := pmp)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xd7m
  have m4 : (f .GPR)[4]! = S := by xd7r [h4]
  have m14 : (f .GPR)[14]! = p := by xd7r [h14]
  have m12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length := by xd7r [h12]
  have m1 : (f .GPR)[1]! = b := by xd7r []
  have m5 : (f .GPR)[5]! = pmp := by xd7r []
  have f0 : gpr32 f 0 = BitVec.ofNat 32 (bs.length + 1) := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have := congrArg BitVec.toNat h13
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢; omega
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64) (BitVec.ofNat 32 bs.length)]
  xstep Hc with Hlen writes (bytesOf 4 (BitVec.ofNat 32 (bs.length + 1)))
  all_goals try (rw [m4])
  all_goals try (rw [f0])
  all_goals try xd7m
  have g12 : gpr32 f 12 = BitVec.ofNat 32 bs.length := by
    unfold gpr32; rw [hgpr]; exact m12
  have hsx := cs_sext_ofNat (a := bs.length) (by omega)
  xstep Hc
  rw [g12, hsx] at hgpr
  rw [ptsN_eq_bytes 1 _ vc]
  xstep Hc with Hb writes (bytesOf 1 (0xc3#8))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, m1])
  all_goals try xd7m
  have n4 : (f .GPR)[4]! = S := by xd7r [hG1, m4]
  have n14 : (f .GPR)[14]! = p := by xd7r [hG1, m14]
  have n5 : (f .GPR)[5]! = pmp := by xd7r [hG1, m5]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  rw [ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 n)]
  xstep Hc with Hl (v := BitVec.ofNat 32 n)
  all_goals try (rw [n14])
  all_goals try xd7m
  rw [← ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 n)]
  have q11 : gpr32 f 11 = BitVec.ofNat 32 n := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  try rw [q11] at hzf
  try rw [q11] at hsf
  xstep Hc
  have hj : ¬ (BitVec.ofBool (BitVec.ofNat 32 n == 0) = 1#1 ∨ BitVec.ofBool (BitVec.ofNat 32 n).msb ≠ 0) := by
    have h0 : BitVec.ofNat 32 n ≠ 0 := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have hm : (BitVec.ofNat 32 n).msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    have hb : (BitVec.ofNat 32 n == 0#32) = false := by simpa using h0
    simp [hb, hm]
  rw [if_neg hj] at hrip
  have r4 : (f .GPR)[4]! = S := by xd7r [n4]
  have r5 : (f .GPR)[5]! = pmp := by xd7r [n5]
  have r14 : (f .GPR)[14]! = p := by xd7r [n14]
  clear hgpr hzf hsf hpf hcf hof
  generalize hG3 : f .GPR = G3 at *
  obtain ⟨wq, hwq⟩ := bytesOf_surj (n := 4) (bs := bq) (by omega)
  rw [← hwq]
  xstep Hc with Hq writes (bytesOf 4 (0#32))
  all_goals try (rw [r4])
  all_goals try xd7m
  xstep Hc
  xstep Hc
  ihave Hq := ptsN_of_bytes $$ Hq
  rw [← ptsN_eq_bytes 8 (S + 0x60#64 + 24#64) pmp]
  ihave H16 := ptsN_of_bytes $$ H16
  ihave H16 := slots_of_ptsN $$ H16
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ %(0xc3#8) Hb
  rw [xp_byte bs (0xc3 : Byte)]
  iapply K $$ %f %⟨⟨hcfg, by xd7r [r4], by xd7r [r14], by xd7r [r5]⟩, hrip⟩ [Hq Ha] H16 Hpm
  · unfold xjcPc; iframe Hq; iexact Ha
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp; omega
  simp only [List.length_append, bytesOf_length]
  iframe Hpb; iframe Hlen; iframe Hcap; iexact Bc

section grow
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x40cdc4`: the grow tail of `put(j, 0xc3)`. -/
theorem xjd7_sng {f : Regs} {pm : Perm} {S p b pmp : Addr} {os : OS} {bs : List Byte} {cap nc n : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cdc4#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (bs.length - 1))
    (h0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hsl : 2056 ≤ S.toNat) (h1 : 1 ≤ bs.length) (hlt : bs.length < nc) (hbc : bs.length ≤ cap) (hn1' : nc < 2 ^ 31)
    (hcap : nc ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) (hn0 : 0 < n) (hn1 : n < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 n) -∗
      slots (S - 2056#64) 257 -∗ xjOs os -∗ slots S 1 -∗
      ptsN (S + 16#64) (.own 1) rwPerm 8 b -∗ ptsN (S + 0x60#64 + 24#64) (.own 1) rwPerm 8 pmp -∗
      (∃ b0, ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b0) -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜XJcL f' S p pmp ∧ f' .RIP = 0x40b650#64⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjcPc S 0 -∗ slots (S + 16#64) 1 -∗
        ptsN (S + 0x60#64 + 24#64) (.own 1) rwPerm 8 pmp -∗ xjBuf (S + 0x60#64) (bs ++ [0xc3]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hl Hs Hos Hq H16 Hpm ⟨%b0, Hpb⟩ Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cG2 $$ Ht
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (S + 16#64) b]
  xstep Hc with H16 (v := b)
  all_goals try (rw [h4])
  all_goals try xd7m
  have f0 : gpr32 f 0 = BitVec.ofNat 32 nc := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h0
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h4])
  all_goals try (rw [f0])
  all_goals try xd7m
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40cdd2#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_xr (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (ra := ra) (b := b) (cap := cap)
    (nc := nc) (bs := bs) hcfg hrip (by xd7r [h4]) hsl (by xd7r []) (by xd7r [h6]) (by omega) (by omega) hn1'
  ihave H16 := ptsN_of_bytes $$ H16
  ihave Hcap := ptsN_of_bytes $$ Hcap
  iapply M $$ HR HΦ Hs P1 Hos Bc
  iintro %f2 %hr Hs Hos Bc
  have k12 : (f2 .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length := by rw [hr.2.2.2 12 (by decide)]; xd7r [h12]
  have k13 : (f2 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (bs.length - 1) := by
    rw [hr.2.2.2 13 (by decide)]; xd7r [h13]
  have k14 : (f2 .GPR)[14]! = p := by rw [hr.2.2.2 14 (by decide)]; xd7r [h14]
  have k4 : (f2 .GPR)[4]! = S := by rw [hr.2.2.1]; bv_omega
  have hc2 := hr.1
  have hr2 := hr.2.1
  subst hra
  clear hgpr hrip hcfg M hr
  generalize hb2 : (f2 .GPR)[0]! = b2 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (S + 16#64) b]
  xstep Hc with H16 writes (bytesOf 8 b2)
  all_goals try (rw [k4])
  all_goals try (rw [hb2])
  all_goals try xd7m
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64) b0]
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [k4])
  all_goals try (rw [hb2])
  all_goals try xd7m
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave H16 := ptsN_of_bytes $$ H16
  iapply xjd7_sn2 (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b2) (pmp := pmp) (bs := bs)
    (cap := nc) (n := n) hcfg hrip (by xd7r [k4]) (by xd7r [k14]) (by xd7r [k12]) (by xd7r [k13]) hsl h1 hlt hcap
    hl hn0 hn1 $$ HR Hl Hq H16 Hpm Hpb Hlen Hcap Bc
  iintro %f3 %hf3 Hq H16 Hpm HB
  iapply K $$ %f3 %hf3 Hs Hos Hq H16 Hpm HB

set_option maxHeartbeats 4000000 in
/-- `0x40b60a`: `put(j, 0xc3)` (the epilogue's `ret`), `pc = 0`, `rcx = pc_map`. -/
theorem xjd7_sn {f : Regs} {pm : Perm} {S p b pmp : Addr} {os : OS} {bs : List Byte} {cap n : Nat}
    (hI : xjd7It S p 0x4139b0#64 bs.length b cap f)
    (hsl : 2056 ≤ S.toNat) (h1 : 1 ≤ bs.length) (hbc : bs.length ≤ cap)
    (hcap : cap ≤ max 4096 (2 * bs.length)) (hl : bs.length + 1 < 2 ^ 29) (hn0 : 0 < n) (hn1 : n < 2 ^ 31) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN (p + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 n) -∗
      slots (S - 2056#64) 257 -∗ xjOs os -∗ slots S 1 -∗ slots (S + 16#64) 1 -∗
      ptsN (S + 0x60#64 + 24#64) (.own 1) rwPerm 8 pmp -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f', ⌜XJcL f' S p pmp ∧ f' .RIP = 0x40b650#64⌝ -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗
        xjcPc S 0 -∗ slots (S + 16#64) 1 -∗
        ptsN (S + 0x60#64 + 24#64) (.own 1) rwPerm 8 pmp -∗ xjBuf (S + 0x60#64) (bs ++ [0xc3]) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨hcfg, h4, h14, h7, h15, h12, hif⟩ := hI
  rw [if_pos rfl] at hif
  obtain ⟨hrip, h13⟩ := hif
  iintro #HR #HΦ #Hl Hs Hos Hq H16 Hpm Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cD $$ Ht
  ihave ⟨⟨%w16, H16⟩, -⟩ := slots_succ.1 $$ H16
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (S + 16#64) w16]
  xstep Hc with H16 writes (bytesOf 8 b)
  all_goals try (rw [h4])
  all_goals try (rw [h7])
  all_goals try xd7m
  ihave H16 := ptsN_of_bytes $$ H16
  have e12 : gpr32 f 12 = BitVec.ofNat 32 bs.length := by unfold gpr32; rw [hgpr]; exact h12
  have e15 : gpr32 f 15 = BitVec.ofNat 32 cap := by unfold gpr32; rw [hgpr]; exact h15
  xstep Hc
  rw [e12, e15] at hzf
  xstep Hc
  try rw [hzf] at hrip
  have m4 : (f .GPR)[4]! = S := by rw [hgpr]; exact h4
  have m12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length := by rw [hgpr]; exact h12
  have m13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (bs.length - 1) := by rw [hgpr]; exact h13
  have m14 : (f .GPR)[14]! = p := by rw [hgpr]; exact h14
  have m15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap := by rw [hgpr]; exact h15
  clear hgpr hzf hsf hpf hcf hof
  generalize hG1 : f .GPR = G1 at *
  by_cases heq : bs.length = cap
  · rw [if_pos (by rw [xjd7_eqc2 (by omega) (by omega)]; exact heq)] at hrip
    ihave #Hc2 := xje_cG2 $$ Ht
    have q15 : gpr32 f 15 = BitVec.ofNat 32 cap := by unfold gpr32; rw [hG1]; exact m15
    xstep Hc2
    rw [q15] at hzf
    xstep Hc2
    try rw [hzf] at hrip
    rw [if_pos (by rw [xjd7_nzc2 (by omega)]; omega)] at hrip
    have n4 : (f .GPR)[4]! = S := by rw [hgpr]; exact m4
    have n12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 bs.length := by rw [hgpr]; exact m12
    have n13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 (bs.length - 1) := by rw [hgpr]; exact m13
    have n14 : (f .GPR)[14]! = p := by rw [hgpr]; exact m14
    have n15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap := by rw [hgpr]; exact m15
    clear hgpr hzf hsf hpf hcf hof
    generalize hG2 : f .GPR = G2 at *
    xstep Hc2
    have p0 : gpr32 f 0 = BitVec.ofNat 32 (2 * cap) := by
      unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat n15
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢; omega
    have hsx2 := cs_sext_ofNat (a := 2 * cap) (by omega)
    xstep Hc2
    rw [p0, hsx2] at hgpr
    xstep Hc2
    iapply xjd7_sng (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b) (pmp := pmp) (os := os)
      (bs := bs) (cap := cap) (nc := 2 * cap) (n := n) hcfg hrip (by xd7r [n4]) (by xd7r [n14]) (by xd7r [n12])
      (by xd7r [n13])
      (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
          apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat n15
          simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢; omega)
      (by xd7r []) hsl h1 (by omega) hbc (by omega) (by omega) hl hn0 hn1 $$ HR HΦ Hl Hs Hos Hq H16 Hpm [Hpb] Hlen
      Hcap Bc K
    iexists b; iexact Hpb
  · rw [if_neg (by rw [xjd7_eqc2 (by omega) (by omega)]; exact heq)] at hrip
    iapply xjd7_sn2 (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b) (pmp := pmp) (bs := bs)
      (cap := cap) (n := n) hcfg hrip (by rw [hG1]; exact m4) (by rw [hG1]; exact m14) (by rw [hG1]; exact m12)
      (by rw [hG1]; exact m13) hsl h1 (by omega) (by omega) hl hn0 hn1 $$ HR Hl Hq H16 Hpm Hpb Hlen Hcap Bc
    iintro %f3 %hf3 Hq H16 Hpm HB
    iapply K $$ %f3 %hf3 Hs Hos Hq H16 Hpm HB

end grow

end SafeJIT.X86.Sep
