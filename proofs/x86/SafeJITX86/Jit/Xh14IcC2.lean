import SafeJITX86.Jit.Xh14IcC1

/-! `gen_ic_check.constprop.0` (`0x409950`): from `0x409a4f` to `0x409aab`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt] {os : OS}
variable {E : CoPset} {Φ : Byte → IP}

set_option maxHeartbeats 16000000 in
theorem xic_c2 {V : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409a4f#64) (h4 : (f .GPR)[4]! = s - 16) (hj : V[3]! = j)
    (hr : xpK V f) (hal : s.toNat % 16 = 0) (hsl : 296 ≤ s.toNat)
    (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x409950#64 xicCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 296) 37 -∗ xjOs os -∗
      xjBuf j bs -∗
      (∀ f', ⌜xpPost V (s - 32) (fun r => r = 0x409aab#64) f'⌝ -∗ slots (s - 296) 37 -∗ xjOs os -∗
        xjBuf j (((bs ++ [0x10]) ++ Jit.emitB 0 0 0x8b 10 true 11 0) ++ Jit.emitB 0 0 0x83 7 false 10 0) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have he1 := xp_emitB_len 0 0 0x8b 10 true 11 0
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨Hs, %q2, S2⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  ihave ⟨Hs, %q1, S1⟩ := x14_top 35 (b := s - 16) (by bv_omega) $$ Hs
  xstep Hc with S1 (v := q1)
  all_goals try (rw [h4])
  all_goals try xq
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc with S2 (v := q2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try xq
  ihave Hs := x14_untop 35 (b := s - 16) (by bv_omega) $$ Hs S1
  ihave Hs := x14_untop 36 (b := s - 8) (by bv_omega) $$ Hs S2
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave ⟨Hs1, Hs⟩ := (slots_split (b := s - 152) 18 19 (by bv_omega)).1 $$ Hs
  iapply xic_siteB (E := E) (Φ := Φ) (os := os) (Gr := V) (s := s) (j := j) (b := b) (cap := cap) (bs := bs)
    hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega) hj
    (by xrg; exact cs_sext_ofNat (by omega)) (by xkr) hc1 hle (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  unfold xicJ
  iintro %f5 %b5 %cap5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, h05, h25, hlt5, hcap5⟩ Hs HW Hpb Hlen Hcap Bc
  clear hgpr hcfg hrip
  unfold xpK at hk5
  generalize hG5 : f5 .GPR = G5 at *
  have h35 : G5[3]! = j := (hk5 3 (by decide)).trans hj
  ihave ⟨%vc, %⟨hv1, hv2⟩, Hb, Kc⟩ := gbuf_push (p := b5) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length),
    ptsN_eq_bytes 1 (b5 + BitVec.ofNat 64 bs.length) vc]
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bs.length + 1) := ⟨_, rfl⟩
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hx1 : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h25]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h35])
  all_goals try (rw [hx1])
  all_goals try pside
  xstep Hc
  xstep Hc
  obtain ⟨y, hy⟩ : ∃ v : BitVec 8, v = 0x10#8 := ⟨_, rfl⟩
  xstep Hc with Hb writes (bytesOf 1 y)
  all_goals try (rw [h05, h25])
  all_goals try (subst hy; pside)
  xstep Hc
  ihave Hs := slots_cat 18 19 (by bv_omega) $$ Hs1 Hs
  ihave ⟨Hs, %q8, S8⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  obtain ⟨z2, hz2⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with S8 writes (bytesOf 8 z2)
  all_goals try (rw [h45])
  all_goals try (subst hz2; xq)
  ihave ⟨Hs, %q9, S9⟩ := x14_top 35 (b := s - 16) (by bv_omega) $$ Hs
  obtain ⟨zb2, hzb2⟩ : ∃ v : BitVec 64, v = 0xb#64 := ⟨_, rfl⟩
  xstep Hc with S9 writes (bytesOf 8 zb2)
  all_goals try (rw [h45])
  all_goals try (subst hzb2; xq)
  ihave ⟨Hs, %q10, S10⟩ := x14_top 34 (b := s - 24) (by bv_omega) $$ Hs
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x409a8d#64 := ⟨_, rfl⟩
  xstep Hc with S10 writes (bytesOf 8 ra4)
  all_goals try (rw [h45])
  all_goals try (subst hra4; xq)
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ %y Hb
  subst hl1
  ihave HB := x14_close1 (bs := bs) (y := y) hcap5 (by omega) $$ Hpb Hlen Hcap Bc
  subst hy
  have M := x14_emit (E := E) (Φ := Φ) (V := V) (os := os) (pm := pm) (a := s - 296) (n := 34) (s := s - 16)
    (ra := ra4) (wa := zb2) (wd := z2) (j := j) (bs := bs ++ [0x10#8]) (pfx := 0) (w := 0)
    (opc := 0x8b) (reg := 10) (mem := true) (rm := 11) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h45]; bv_omega)
    (by have hr := hk5; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h35])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hzb2]; decide) (by rw [hz2]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.length_append, List.length_singleton]; omega)
  rw [show s - 16 - 8 = s - 24 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega] at M
  iapply M $$ HR HΦ Hs S10 S9 S8 HW HB
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ Hs S9 S8 HW HB
  subst hra4
  clear hgpr hcfg hrip
  unfold xpK at hk6
  generalize hG6 : f6 .GPR = G6 at *
  have h36 : G6[3]! = j := (hk6 3 (by decide)).trans hj
  -- second `emit`: `add r10d, imm8` (`0x83 /7`)
  ihave ⟨Hs, %q5, S5⟩ := x14_top 34 (b := s - 24) (by bv_omega) $$ Hs
  obtain ⟨z1, hz1⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with S5 writes (bytesOf 8 z1)
  all_goals try (rw [h46])
  all_goals try (subst hz1; xq)
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %q6, S6⟩ := x14_top 33 (b := s - 32) (by bv_omega) $$ Hs
  obtain ⟨zb1, hzb1⟩ : ∃ v : BitVec 64, v = 0xa#64 := ⟨_, rfl⟩
  xstep Hc with S6 writes (bytesOf 8 zb1)
  all_goals try (rw [h46])
  all_goals try (subst hzb1; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %q7, S7⟩ := x14_top 32 (b := s - 40) (by bv_omega) $$ Hs
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x409aab#64 := ⟨_, rfl⟩
  xstep Hc with S7 writes (bytesOf 8 ra3)
  all_goals try (rw [h46])
  all_goals try (subst hra3; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := V) (os := os) (pm := pm) (a := s - 296) (n := 32) (s := s - 32)
    (ra := ra3) (wa := zb1) (wd := z1) (j := j) (bs := (bs ++ [0x10#8]) ++ Jit.emitB 0 0 0x8b 10 true 11 0)
    (pfx := 0) (w := 0) (opc := 0x83) (reg := 7) (mem := false) (rm := 10) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h46]; bv_omega)
    (by have hr := hk6; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h36])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hzb1]; decide) (by rw [hz1]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.length_append, List.length_singleton]; omega)
  rw [show s - 32 - 8 = s - 40 by bv_omega, show s - 32 + 8 = s - 24 by bv_omega] at M
  iapply M $$ HR HΦ Hs S7 S6 S5 HW HB
  iintro %f7 %hp7 Hs S6 S5 HW HB
  subst hra3
  ihave Hs := x14_untop 33 (b := s - 32) (by bv_omega) $$ Hs S6
  ihave Hs := x14_untop 34 (b := s - 24) (by bv_omega) $$ Hs S5
  ihave Hs := x14_untop 35 (b := s - 16) (by bv_omega) $$ Hs S9
  ihave Hs := x14_untop 36 (b := s - 8) (by bv_omega) $$ Hs S8
  iapply K $$ %f7 %hp7 Hs HW HB

end SafeJIT.X86.Sep
