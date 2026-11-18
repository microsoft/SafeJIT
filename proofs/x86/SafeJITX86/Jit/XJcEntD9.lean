import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntD8

/-! # The entry of `jit_compile`, part D: the second `put(j, 8)` with its grow path (`0x40b541`) -/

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
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 2000000 in
/-- `0x40cdf4`: the grow tail of the second `put(j, 8)`. -/
theorem xjd7_smg {f : Regs} {pm : Perm} {S p b : Addr} {os : OS} {bs : List Byte} {cap nc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cdf4#64) (h4 : (f .GPR)[4]! = S) (h14 : (f .GPR)[14]! = p)
    (h3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length)
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 nc) (h6 : (f .GPR)[6]! = BitVec.ofNat 64 nc)
    (hsl : 2056 ≤ S.toNat) (hlt : bs.length < nc) (hbc : bs.length ≤ cap) (hn1 : nc < 2 ^ 31)
    (hcap : nc ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 96 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ slots (S + 16#64) 1 -∗
      ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗
      (∀ f' b' cap', ⌜xjd7It S p 0x4139b0#64 (bs ++ [8] ++ xjd7Pops).length b' cap' f' ∧
          (bs ++ [8] ++ xjd7Pops).length ≤ cap' ∧ cap' ≤ max 4096 (2 * (bs ++ [8] ++ xjd7Pops).length)⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ slots (S + 16#64) 1 -∗
        ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs ++ [8] ++ xjd7Pops).length) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap') -∗
        gbuf b' cap' (bs ++ [8] ++ xjd7Pops) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos H16 Hpb Hlen Hcap Bc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cG2 $$ Ht
  ihave ⟨⟨%w16, H16⟩, -⟩ := slots_succ.1 $$ H16
  have e15 : gpr32 f 15 = BitVec.ofNat 32 nc := h15
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64)]
  xstep Hc with Hpb (v := b)
  all_goals try (rw [h4])
  all_goals try xd7m
  have f15 : gpr32 f 15 = BitVec.ofNat 32 nc := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h15
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64)]
  xstep Hc with Hcap writes (bytesOf 4 (BitVec.ofNat 32 nc))
  all_goals try (rw [h4])
  all_goals try (rw [f15])
  all_goals try xd7m
  ihave ⟨Hs, %S1, P1⟩ := x14_top 256 (b := S - 8#64) (by bv_omega) $$ Hs
  obtain ⟨ra, hra⟩ : ∃ v : BitVec 64, v = 0x40ce03#64 := ⟨_, rfl⟩
  xstep Hc with P1 writes (bytesOf 8 ra)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (subst hra; xd7m)
  have M := xjd7_xr (E := E) (Φ := Φ) (pm := pm) (os := os) (S := S) (ra := ra) (b := b) (cap := cap)
    (nc := nc) (bs := bs) hcfg hrip (by xd7r [h4]) hsl (by xd7r []) (by xd7r [h6]) (by omega) (by omega) hn1
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave Hcap := ptsN_of_bytes $$ Hcap
  iapply M $$ HR HΦ Hs P1 Hos Bc
  iintro %f2 %hr Hs Hos Bc
  have k3 : (f2 .GPR)[3]! = BitVec.ofNat 64 bs.length := by rw [hr.2.2.2 3 (by decide)]; xd7r [h3]
  have k15 : (f2 .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 nc := by rw [hr.2.2.2 15 (by decide)]; xd7r [h15]
  have k14 : (f2 .GPR)[14]! = p := by rw [hr.2.2.2 14 (by decide)]; xd7r [h14]
  have k4 : (f2 .GPR)[4]! = S := by rw [hr.2.2.1]; bv_omega
  have hc2 := hr.1
  have hr2 := hr.2.1
  subst hra
  clear hgpr hrip hcfg M hr
  generalize hb2 : (f2 .GPR)[0]! = b2 at *
  generalize hG2 : f2 .GPR = G2 at *
  rw [ptsN_eq_bytes 8 (S + 16#64)]
  xstep Hc with H16 writes (bytesOf 8 b2)
  all_goals try (rw [k4])
  all_goals try (rw [hb2])
  all_goals try xd7m
  rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64)]
  xstep Hc with Hpb writes (bytesOf 8 b2)
  all_goals try (rw [k4])
  all_goals try (rw [hb2])
  all_goals try xd7m
  xstep Hc
  ihave Hpb := ptsN_of_bytes $$ Hpb
  ihave H16 := ptsN_of_bytes $$ H16
  iapply xjd7_sm2 (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b2) (os := os) (bs := bs)
    (cap := nc) hcfg hrip (by xd7r [k4]) (by xd7r [k14]) (by xd7r [k3]) (by xd7r [k15]) hsl hlt hcap hl
    $$ HR HΦ Hs Hos H16 Hpb Hlen Hcap Bc K

set_option maxHeartbeats 4000000 in
/-- `0x40b541`: `put(j, 8)` (the `REX.W` of the epilogue's `add rsp, 8`), then the `POP` loop. -/
theorem xjd7_sm {f : Regs} {pm : Perm} {S p : Addr} {os : OS} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b541#64) (h4 : (f .GPR)[4]! = S - 32#64) (h14 : (f .GPR)[14]! = p)
    (hsl : 2056 ≤ S.toNat) (hl : bs.length + 96 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (S - 2056#64) 257 -∗ xjOs os -∗ slots (S + 16#64) 1 -∗
      xjBuf (S + 0x60#64) bs -∗
      (∀ f' b' cap', ⌜xjd7It S p 0x4139b0#64 (bs ++ [8] ++ xjd7Pops).length b' cap' f' ∧
          (bs ++ [8] ++ xjd7Pops).length ≤ cap' ∧ cap' ≤ max 4096 (2 * (bs ++ [8] ++ xjd7Pops).length)⌝ -∗
        slots (S - 2056#64) 257 -∗ xjOs os -∗ slots (S + 16#64) 1 -∗
        ptsN (S + 0x60#64 + 8#64) (.own 1) rwPerm 8 b' -∗
        ptsN (S + 0x60#64 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (bs ++ [8] ++ xjd7Pops).length) -∗
        ptsN (S + 0x60#64 + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap') -∗
        gbuf b' cap' (bs ++ [8] ++ xjd7Pops) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ Hs Hos H16 HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hbc, Bc⟩ := xp_gbuf_len $$ Bc
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cC $$ Ht
  generalize hG : f .GPR = G0 at *
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 16#64) (BitVec.ofNat 32 bs.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h4])
  all_goals try xd7m
  have hsx := cs_sext_ofNat (a := bs.length) (by omega)
  have g3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsx]
  have g4 : (f .GPR)[4]! = S - 32#64 := by xd7r [h4]
  have g14 : (f .GPR)[14]! = p := by xd7r [h14]
  clear hgpr
  rw [ptsN_eq_bytes 4 (S + 0x60#64 + 20#64) (BitVec.ofNat 32 cap)]
  xstep Hc with Hcap (v := BitVec.ofNat 32 cap)
  all_goals try (rw [g4])
  all_goals try xd7m
  have m3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length := by xd7r [g3]
  have m15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have m4 : (f .GPR)[4]! = S - 32#64 := by xd7r [g4]
  have m14 : (f .GPR)[14]! = p := by xd7r [g14]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc
  have e3 : gpr32 f 3 = BitVec.ofNat 32 bs.length := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, m3]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e15 : gpr32 f 15 = BitVec.ofNat 32 cap := by
    unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact m15
  have n3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length := by xd7r [m3]
  have n4 : (f .GPR)[4]! = S := by xd7r [m4]
  have n14 : (f .GPR)[14]! = p := by xd7r [m14]
  have n15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 cap := by xd7r [m15]
  clear hgpr hzf hsf hpf hcf hof
  generalize hG2 : f .GPR = G2 at *
  xstep Hc
  rw [e3, e15] at hzf
  xstep Hc
  try rw [hzf] at hrip
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Hcap := ptsN_of_bytes $$ Hcap
  by_cases heq : bs.length = cap
  · rw [if_pos (by rw [xjd7_eqc2 (by omega) (by omega)]; exact heq)] at hrip
    ihave #Hc2 := xje_cG2 $$ Ht
    have q3 : gpr32 f 3 = BitVec.ofNat 32 bs.length := by
      unfold gpr32; rw [hgpr, n3]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    xstep Hc2
    rw [q3] at hzf
    xstep Hc2
    try rw [hzf] at hrip
    have o3 : (f .GPR)[3]! = BitVec.ofNat 64 bs.length := by rw [hgpr]; exact n3
    have o4 : (f .GPR)[4]! = S := by rw [hgpr]; exact n4
    have o14 : (f .GPR)[14]! = p := by rw [hgpr]; exact n14
    clear hgpr hzf hsf hpf hcf hof
    generalize hG3 : f .GPR = G3 at *
    by_cases hz : bs.length = 0
    · rw [if_neg (by rw [xjd7_nzc2 (by omega)]; exact fun h => h hz)] at hrip
      xstep Hc2
      xstep Hc2
      iapply xjd7_smg (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b) (os := os) (bs := bs)
        (cap := cap) (nc := 4096) hcfg hrip (by xd7r [o4]) (by xd7r [o14]) (by xd7r [o3]) (by xd7r []) (by xd7r [])
        hsl (by omega) hbc (by omega) (by omega) hl $$ HR HΦ Hs Hos H16 Hpb Hlen Hcap Bc K
    · rw [if_pos (by rw [xjd7_nzc2 (by omega)]; exact hz)] at hrip
      xstep Hc2
      have p15 : gpr32 f 15 = BitVec.ofNat 32 (2 * bs.length) := by
        unfold gpr32; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, o3]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega
      have hsx2 := cs_sext_ofNat (a := 2 * bs.length) (by omega)
      xstep Hc2
      rw [p15, hsx2] at hgpr
      xstep Hc2
      iapply xjd7_smg (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b) (os := os) (bs := bs)
        (cap := cap) (nc := 2 * bs.length) hcfg hrip (by xd7r [o4]) (by xd7r [o14]) (by xd7r [o3])
        (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, o3]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega)
        (by xd7r []) hsl (by omega) hbc (by omega) (by omega) hl $$ HR HΦ Hs Hos H16 Hpb Hlen Hcap Bc K
  · rw [if_neg (by rw [xjd7_eqc2 (by omega) (by omega)]; exact heq)] at hrip
    ihave ⟨⟨%w16, H16⟩, -⟩ := slots_succ.1 $$ H16
    rw [ptsN_eq_bytes 8 (S + 0x60#64 + 8#64) b]
    xstep Hc with Hpb (v := b)
    all_goals try (rw [hgpr, n4])
    all_goals try xd7m
    have r4 : (f .GPR)[4]! = S := by xd7r [n4]
    rw [ptsN_eq_bytes 8 (S + 16#64)]
    xstep Hc with H16 writes (bytesOf 8 b)
    all_goals try (rw [r4])
    all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self])
    all_goals try xd7m
    ihave Hpb := ptsN_of_bytes $$ Hpb
    ihave H16 := ptsN_of_bytes $$ H16
    iapply xjd7_sm2 (E := E) (Φ := Φ) (f := f) (pm := pm) (S := S) (p := p) (b := b) (os := os) (bs := bs)
      (cap := cap) hcfg hrip (by xd7r [r4]) (by xd7r [n14]) (by xd7r [n3]) (by xd7r [n15]) hsl (by omega)
      (by omega) hl $$ HR HΦ Hs Hos H16 Hpb Hlen Hcap Bc K

end SafeJIT.X86.Sep
