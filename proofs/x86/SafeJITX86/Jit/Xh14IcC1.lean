import SafeJITX86.Jit.Xh14IcLoop
import SafeJITX86.Jit.Xh14Tac

/-! `gen_ic_check.constprop.0` (`0x409950`): from the end of the `put32` loop to `0x409a4f`. -/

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

/-- Close the code buffer after an inline `put8` of `y`. -/
theorem x14_close1 {j b : Addr} {cap : Nat} {bs : List Byte} {y : Byte}
    (hc : cap ≤ max 4096 (2 * (bs.length + 1))) (hl : bs.length + 1 < 2 ^ 29) :
    ⊢ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗
      bytesAt (j + 16#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 (bs.length + 1))) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap (bs ++ bytesOf 1 y) -∗
      xjBuf j (bs ++ [y]) := by
  iintro Hpb Hlen Hcap Bc
  ihave Hlen := ptsN_of_bytes $$ Hlen
  rw [xp_byte bs]
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp only [List.length_append, bytesOf_length]; omega
  rw [show (bs ++ bytesOf 1 y).length = bs.length + 1 by simp]
  iframe Hpb Hlen Hcap Bc

set_option maxHeartbeats 16000000 in
theorem xic_c1 {V : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j m : Addr} {bs : List Byte}
    {w0 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x4099bc#64) (h4 : (f .GPR)[4]! = s) (hj : V[3]! = j)
    (hm : V[12]! = m) (hr : xpK V f) (hal : s.toNat % 16 = 0) (hsl : 296 ≤ s.toNat)
    (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x409950#64 xicCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 296) 37 -∗ xjOs os -∗
      xjBuf j bs -∗ ptsN m (.own 1) rwPerm 4 w0 -∗
      (∀ f', ⌜xpPost V (s - 16) (fun r => r = 0x409a4f#64) f'⌝ -∗ slots (s - 296) 37 -∗ xjOs os -∗
        xjBuf j (((((bs ++ Jit.branchFwdB (some 5)) ++ Jit.emitB 0 1 0x89 7 false 11 0) ++
          Jit.emitB 0 1 0xc1 4 false 11 0) ++ [0x10]) ++ Jit.emitB 0 1 0xc1 5 false 11 0) -∗
        ptsN m (.own 1) rwPerm 4 (BitVec.ofNat 32 ((bs ++ Jit.branchFwdB (some 5)).length - 4)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have hbf : (Jit.branchFwdB (some 5)).length = 6 := by simp [Jit.branchFwdB, Jit.le32]
  have he1 := xp_emitB_len 0 1 0x89 7 false 11 0
  have he2 := xp_emitB_len 0 1 0xc1 4 false 11 0
  have he3 := xp_emitB_len 0 1 0xc1 5 false 11 0
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB Pm K
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %q1, S1⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  have hs8 : (f .GPR)[4]! - 8 = s - 8 := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4099c9#64 := ⟨_, rfl⟩
  xstep Hc with S1 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (rw [h4])
  all_goals try (subst hra1; xa)
  iapply x14_bf (V := V) (a := s - 296) (n := 36) (s := s) (os := os) (pm := pm) (bs := bs) (cc := some 5) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8, h4])
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne] <;> exact hr _ (by decide))
    (by bv_omega) (by omega) (by omega) hal (by omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide)
    (by intro c hc; cases hc; decide) (by omega) $$ HR HΦ Hs S1 HW HB
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, h02⟩ Hs HW HB
  subst hra1
  clear hgpr hcfg hrip hs8
  unfold xpK at hk2
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := (hk2 3 (by decide)).trans hj
  have h122 : G2[12]! = m := (hk2 12 (by decide)).trans hm
  obtain ⟨w1, hw1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 ((bs ++ Jit.branchFwdB (some 5)).length - 4) :=
    ⟨_, rfl⟩
  rw [← hw1] at h02
  rw [ptsN_eq_bytes 4 m w0]
  xstep Hc
  xstep Hc
  xstep Hc
  have hx0 : gpr32 f 0 = w1 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h02]
  xstep Hc with Pm writes (bytesOf 4 w1)
  all_goals try (rw [h122])
  all_goals try (rw [hx0])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %q2, S2⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  obtain ⟨z0, hz0⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with S2 writes (bytesOf 8 z0)
  all_goals try (rw [h42])
  all_goals try (subst hz0; xq)
  ihave ⟨Hs, %q3, S3⟩ := x14_top 35 (b := s - 16) (by bv_omega) $$ Hs
  obtain ⟨zb, hzb⟩ : ∃ v : BitVec 64, v = 0xb#64 := ⟨_, rfl⟩
  xstep Hc with S3 writes (bytesOf 8 zb)
  all_goals try (rw [h42])
  all_goals try (subst hzb; xq)
  ihave ⟨Hs, %q4, S4⟩ := x14_top 34 (b := s - 24) (by bv_omega) $$ Hs
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4099ee#64 := ⟨_, rfl⟩
  xstep Hc with S4 writes (bytesOf 8 ra2)
  all_goals try (rw [h42])
  all_goals try (subst hra2; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := V) (os := os) (pm := pm) (a := s - 296) (n := 34) (s := s - 16)
    (ra := ra2) (wa := zb) (wd := z0) (j := j) (bs := bs ++ Jit.branchFwdB (some 5)) (pfx := 0) (w := 1)
    (opc := 0x89) (reg := 7) (mem := false) (rm := 11) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h42]; bv_omega)
    (by clear hr; have hr := hk2; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h32])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hzb]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.length_append, hbf]; omega)
  rw [show s - 16 - 8 = s - 24 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega] at M
  iapply M $$ HR HΦ Hs S4 S3 S2 HW HB
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs S3 S2 HW HB
  subst hra2
  clear hgpr hcfg hrip hzf hsf hpf hcf hof hzmm
  unfold xpK at hk3
  generalize hG3 : f3 .GPR = G3 at *
  have h33 : G3[3]! = j := (hk3 3 (by decide)).trans hj
  -- second `emit`: `shl r11d, 16` (`0xc1 /4`)
  ihave ⟨Hs, %q5, S5⟩ := x14_top 34 (b := s - 24) (by bv_omega) $$ Hs
  obtain ⟨z1, hz1⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with S5 writes (bytesOf 8 z1)
  all_goals try (rw [h43])
  all_goals try (subst hz1; xq)
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %q6, S6⟩ := x14_top 33 (b := s - 32) (by bv_omega) $$ Hs
  obtain ⟨zb1, hzb1⟩ : ∃ v : BitVec 64, v = 0xb#64 := ⟨_, rfl⟩
  xstep Hc with S6 writes (bytesOf 8 zb1)
  all_goals try (rw [h43])
  all_goals try (subst hzb1; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %q7, S7⟩ := x14_top 32 (b := s - 40) (by bv_omega) $$ Hs
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x409a0f#64 := ⟨_, rfl⟩
  xstep Hc with S7 writes (bytesOf 8 ra3)
  all_goals try (rw [h43])
  all_goals try (subst hra3; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := V) (os := os) (pm := pm) (a := s - 296) (n := 32) (s := s - 32)
    (ra := ra3) (wa := zb1) (wd := z1) (j := j)
    (bs := (bs ++ Jit.branchFwdB (some 5)) ++ Jit.emitB 0 1 0x89 7 false 11 0) (pfx := 0) (w := 1)
    (opc := 0xc1) (reg := 4) (mem := false) (rm := 11) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h43]; bv_omega)
    (by have hr := hk3; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h33])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hzb1]; decide) (by rw [hz1]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.length_append, hbf]; omega)
  rw [show s - 32 - 8 = s - 40 by bv_omega, show s - 32 + 8 = s - 24 by bv_omega] at M
  iapply M $$ HR HΦ Hs S7 S6 S5 HW HB
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Hs S6 S5 HW HB
  subst hra3
  clear hgpr hcfg hrip hzf hsf hpf hcf hof hzmm
  unfold xpK at hk4
  generalize hG4 : f4 .GPR = G4 at *
  have h34 : G4[3]! = j := (hk4 3 (by decide)).trans hj
  ihave Hs := x14_untop 33 (b := s - 32) (by bv_omega) $$ Hs S6
  ihave Hs := x14_untop 34 (b := s - 24) (by bv_omega) $$ Hs S5
  ihave Hs := x14_untop 35 (b := s - 16) (by bv_omega) $$ Hs S3
  ihave Hs := x14_untop 36 (b := s - 8) (by bv_omega) $$ Hs S2
  -- `put8(j, 0x10)`, inline
  generalize hbA : ((bs ++ Jit.branchFwdB (some 5)) ++ Jit.emitB 0 1 0x89 7 false 11 0) ++
    Jit.emitB 0 1 0xc1 4 false 11 0 = bsA at *
  have hlA : bsA.length + 32 < 2 ^ 29 := by
    rw [← hbA]; simp only [List.length_append, hbf]; omega
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bsA.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bsA.length)
  all_goals try (rw [h34])
  all_goals try pside
  xstep Hc
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave ⟨Hs1, Hs⟩ := (slots_split (b := s - 152) 18 19 (by bv_omega)).1 $$ Hs
  iapply xic_siteA (E := E) (Φ := Φ) (os := os) (Gr := V) (s := s) (j := j) (b := b) (cap := cap) (bs := bsA)
    hcfg hrip (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h44]; bv_omega) hj
    (by xrg; exact cs_sext_ofNat (by omega)) (by have hr := hk4; xkr) hc1 hle (by omega) $$ Hc HR HΦ Hs HW Hpb Hlen Hcap Bc
  unfold xicJ
  iintro %f5 %b5 %cap5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, h05, h25, hlt5, hcap5⟩ Hs HW Hpb Hlen Hcap Bc
  clear hgpr hcfg hrip hzf hsf hpf hcf hof hzmm
  unfold xpK at hk5
  generalize hG5 : f5 .GPR = G5 at *
  have h35 : G5[3]! = j := (hk5 3 (by decide)).trans hj
  ihave ⟨%vc, %⟨hv1, hv2⟩, Hb, Kc⟩ := gbuf_push (p := b5) 1 (by omega) (by omega) $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bsA.length),
    ptsN_eq_bytes 1 (b5 + BitVec.ofNat 64 bsA.length) vc]
  obtain ⟨l1, hl1⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 (bsA.length + 1) := ⟨_, rfl⟩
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
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x409a4f#64 := ⟨_, rfl⟩
  xstep Hc with S10 writes (bytesOf 8 ra4)
  all_goals try (rw [h45])
  all_goals try (subst hra4; xq)
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ %y Hb
  subst hl1
  ihave HB := x14_close1 (bs := bsA) (y := y) hcap5 (by omega) $$ Hpb Hlen Hcap Bc
  subst hy
  have M := x14_emit (E := E) (Φ := Φ) (V := V) (os := os) (pm := pm) (a := s - 296) (n := 34) (s := s - 16)
    (ra := ra4) (wa := zb2) (wd := z2) (j := j) (bs := bsA ++ [0x10#8]) (pfx := 0) (w := 1)
    (opc := 0xc1) (reg := 5) (mem := false) (rm := 11) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h45]; bv_omega)
    (by have hr := hk5; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h35])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hzb2]; decide) (by rw [hz2]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [List.length_append, List.length_singleton]; omega)
  rw [show s - 16 - 8 = s - 24 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega] at M
  iapply M $$ HR HΦ Hs S10 S9 S8 HW HB
  iintro %f6 %hp6 Hs S9 S8 HW HB
  subst hra4
  ihave Hs := x14_untop 35 (b := s - 16) (by bv_omega) $$ Hs S9
  ihave Hs := x14_untop 36 (b := s - 8) (by bv_omega) $$ Hs S8
  ihave Pm := ptsN_of_bytes $$ Pm
  subst hw1
  iapply K $$ %f6 %hp6 Hs HW HB Pm
