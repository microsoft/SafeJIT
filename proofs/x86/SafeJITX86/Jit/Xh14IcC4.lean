import SafeJITX86.Jit.Xh14IcC3

/-! `gen_ic_check.constprop.0` (`0x40ce50`): from `0x40cfd7` to `0x40d05b`. -/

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
theorem xic_c4 {V : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j m : Addr} {bs : List Byte}
    {w4 v4 v8 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40cfd7#64) (h4 : (f .GPR)[4]! = s) (hj : V[3]! = j)
    (hm : V[12]! = m) (hr : xpK V f) (h0 : (f .GPR)[0]!.setWidth 32 = w4)
    (hal : s.toNat % 16 = 0) (hsl : 296 ≤ s.toNat) (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x40ce50#64 xicCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 296) 37 -∗ xjOs os -∗
      xjBuf j bs -∗ ptsN (m + 4#64) (.own 1) rwPerm 4 v4 -∗ ptsN (m + 8#64) (.own 1) rwPerm 4 v8 -∗
      (∀ f', ⌜xpPost V (s - 16) (fun r => r = 0x40d05b#64) f'⌝ -∗ slots (s - 296) 37 -∗ xjOs os -∗
        xjBuf j ((((bs ++ Jit.emitB 0 1 0x8b 10 true 11 8) ++ Jit.emitB 0 1 0x8b 1 true 6 0) ++
          Jit.emitB 0 1 0x39 1 false 10 0) ++ Jit.branchFwdB (some 5)) -∗
        ptsN (m + 4#64) (.own 1) rwPerm 4 w4 -∗
        ptsN (m + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (((((bs ++ Jit.emitB 0 1 0x8b 10 true 11 8) ++
          Jit.emitB 0 1 0x8b 1 true 6 0) ++ Jit.emitB 0 1 0x39 1 false 10 0) ++
          Jit.branchFwdB (some 5)).length - 4)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  have h12 : (f .GPR)[12]! = m := (hr 12 (by decide)).trans hm
  have he1 := xp_emitB_len 0 1 0x8b 10 true 11 8
  have he2 := xp_emitB_len 0 1 0x8b 1 true 6 0
  have he3 := xp_emitB_len 0 1 0x39 1 false 10 0
  have hbf : (Jit.branchFwdB (some 5)).length = 6 := by simp [Jit.branchFwdB, Jit.le32]
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB P4 P8 K
  rw [ptsN_eq_bytes 4 (m + 4#64) v4]
  xstep Hc
  xstep Hc
  xstep Hc
  have hx0 : gpr32 f 0 = w4 := by
    simp only [gpr32, hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0]
  xstep Hc with P4 writes (bytesOf 4 w4)
  all_goals try (rw [h12])
  all_goals try (rw [hx0])
  all_goals try pside
  ihave P4 := ptsN_of_bytes $$ P4
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qz1, Sz1⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  obtain ⟨z1, hz1⟩ : ∃ v : BitVec 64, v = 8#64 := ⟨_, rfl⟩
  xstep Hc with Sz1 writes (bytesOf 8 z1)
  all_goals try (rw [h4])
  all_goals try (subst hz1; xq)
  ihave ⟨Hs, %qz2, Sz2⟩ := x14_top 35 (b := s - 16) (by bv_omega) $$ Hs
  obtain ⟨z2, hz2⟩ : ∃ v : BitVec 64, v = 0xb#64 := ⟨_, rfl⟩
  xstep Hc with Sz2 writes (bytesOf 8 z2)
  all_goals try (rw [h4])
  all_goals try (subst hz2; xq)
  ihave ⟨Hs, %qra1, Sra1⟩ := x14_top 34 (b := s - 24) (by bv_omega) $$ Hs
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d000#64 := ⟨_, rfl⟩
  xstep Hc with Sra1 writes (bytesOf 8 ra1)
  all_goals try (rw [h4])
  all_goals try (subst hra1; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := V) (os := os) (pm := pm) (a := s - 296) (n := 34) (s := s - 16)
    (ra := ra1) (wa := z2) (wd := z1) (j := j) (bs := bs) (pfx := 0) (w := 1)
    (opc := 0x8b) (reg := 10) (mem := true) (rm := 11) (disp := 8) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega)
    (by have hr := hr; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hz2]; decide) (by rw [hz1]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by (try simp only [List.length_append]); omega)
  rw [show s - 16 - 8 = s - 24 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega] at M
  iapply M $$ HR HΦ Hs Sra1 Sz2 Sz1 HW HB
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Sz2 Sz1 HW HB
  subst hra1
  clear hgpr hcfg hrip
  unfold xpK at hk2
  generalize hG2 : f2 .GPR = G2 at *
  have h32 : G2[3]! = j := (hk2 3 (by decide)).trans hj
  have h122 : G2[12]! = m := (hk2 12 (by decide)).trans hm
  ihave ⟨Hs, %qz3, Sz3⟩ := x14_top 34 (b := s - 24) (by bv_omega) $$ Hs
  obtain ⟨z3, hz3⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with Sz3 writes (bytesOf 8 z3)
  all_goals try (rw [h42])
  all_goals try (subst hz3; xq)
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qz4, Sz4⟩ := x14_top 33 (b := s - 32) (by bv_omega) $$ Hs
  obtain ⟨z4, hz4⟩ : ∃ v : BitVec 64, v = 6#64 := ⟨_, rfl⟩
  xstep Hc with Sz4 writes (bytesOf 8 z4)
  all_goals try (rw [h42])
  all_goals try (subst hz4; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qra2, Sra2⟩ := x14_top 32 (b := s - 40) (by bv_omega) $$ Hs
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d024#64 := ⟨_, rfl⟩
  xstep Hc with Sra2 writes (bytesOf 8 ra2)
  all_goals try (rw [h42])
  all_goals try (subst hra2; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := V) (os := os) (pm := pm) (a := s - 296) (n := 32) (s := s - 32)
    (ra := ra2) (wa := z4) (wd := z3) (j := j) (bs := bs ++ Jit.emitB 0 1 0x8b 10 true 11 8) (pfx := 0) (w := 1)
    (opc := 0x8b) (reg := 1) (mem := true) (rm := 6) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega)
    (by have hr := hk2; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h32])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hz4]; decide) (by rw [hz3]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by (try simp only [List.length_append]); omega)
  rw [show s - 32 - 8 = s - 40 by bv_omega, show s - 32 + 8 = s - 24 by bv_omega] at M
  iapply M $$ HR HΦ Hs Sra2 Sz4 Sz3 HW HB
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs Sz4 Sz3 HW HB
  subst hra2
  clear hgpr hcfg hrip
  unfold xpK at hk3
  generalize hG3 : f3 .GPR = G3 at *
  have h33 : G3[3]! = j := (hk3 3 (by decide)).trans hj
  have h123 : G3[12]! = m := (hk3 12 (by decide)).trans hm
  ihave Hs := x14_untop 33 (b := s - 32) (by bv_omega) $$ Hs Sz4
  ihave Hs := x14_untop 34 (b := s - 24) (by bv_omega) $$ Hs Sz3
  ihave Hs := x14_untop 35 (b := s - 16) (by bv_omega) $$ Hs Sz2
  ihave Hs := x14_untop 36 (b := s - 8) (by bv_omega) $$ Hs Sz1
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qz5, Sz5⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  obtain ⟨z5, hz5⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with Sz5 writes (bytesOf 8 z5)
  all_goals try (rw [h43])
  all_goals try (subst hz5; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qz6, Sz6⟩ := x14_top 35 (b := s - 16) (by bv_omega) $$ Hs
  obtain ⟨z6, hz6⟩ : ∃ v : BitVec 64, v = 0xa#64 := ⟨_, rfl⟩
  xstep Hc with Sz6 writes (bytesOf 8 z6)
  all_goals try (rw [h43])
  all_goals try (subst hz6; xq)
  xstep Hc
  ihave ⟨Hs, %qra3, Sra3⟩ := x14_top 34 (b := s - 24) (by bv_omega) $$ Hs
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40d049#64 := ⟨_, rfl⟩
  xstep Hc with Sra3 writes (bytesOf 8 ra3)
  all_goals try (rw [h43])
  all_goals try (subst hra3; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := V) (os := os) (pm := pm) (a := s - 296) (n := 34) (s := s - 16)
    (ra := ra3) (wa := z6) (wd := z5) (j := j) (bs := (bs ++ Jit.emitB 0 1 0x8b 10 true 11 8) ++ Jit.emitB 0 1 0x8b 1 true 6 0) (pfx := 0) (w := 1)
    (opc := 0x39) (reg := 1) (mem := false) (rm := 10) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43]; bv_omega)
    (by have hr := hk3; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h33])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hz6]; decide) (by rw [hz5]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by (try simp only [List.length_append]); omega)
  rw [show s - 16 - 8 = s - 24 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega] at M
  iapply M $$ HR HΦ Hs Sra3 Sz6 Sz5 HW HB
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ Hs Sz6 Sz5 HW HB
  subst hra3
  clear hgpr hcfg hrip
  unfold xpK at hk4
  generalize hG4 : f4 .GPR = G4 at *
  have h34 : G4[3]! = j := (hk4 3 (by decide)).trans hj
  have h124 : G4[12]! = m := (hk4 12 (by decide)).trans hm
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qra4, Sra4⟩ := x14_top 34 (b := s - 16 - 8) (by bv_omega) $$ Hs
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40d056#64 := ⟨_, rfl⟩
  xstep Hc with Sra4 writes (bytesOf 8 ra4)
  all_goals try (rw [h44])
  all_goals try (subst hra4; xq)
  iapply x14_bf (V := V) (a := s - 296) (n := 34) (s := s - 16) (os := os) (pm := pm) (bs := ((bs ++ Jit.emitB 0 1 0x8b 10 true 11 8) ++ Jit.emitB 0 1 0x8b 1 true 6 0) ++ Jit.emitB 0 1 0x39 1 false 10 0)
    (cc := some 5) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h44])
    (by have hr := hk4; xkr) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h34])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide)
    (by intro c hc; cases hc; decide) (by (try simp only [List.length_append]); omega)
    $$ HR HΦ Hs Sra4 HW HB
  iintro %f5 %⟨⟨hcfg5, hrip5, h45, hk5⟩, h05⟩ Hs HW HB
  subst hra4
  clear hgpr hcfg hrip
  unfold xpK at hk5
  generalize hG5 : f5 .GPR = G5 at *
  have h35 : G5[3]! = j := (hk5 3 (by decide)).trans hj
  have h125 : G5[12]! = m := (hk5 12 (by decide)).trans hm
  obtain ⟨w8, hw8⟩ : ∃ v : BitVec 32, v = BitVec.ofNat 32 ((((bs ++ Jit.emitB 0 1 0x8b 10 true 11 8) ++ Jit.emitB 0 1 0x8b 1 true 6 0) ++ Jit.emitB 0 1 0x39 1 false 10 0 ++ Jit.branchFwdB (some 5)).length - 4) :=
    ⟨_, rfl⟩
  rw [← hw8] at h05
  rw [ptsN_eq_bytes 4 (m + 8#64) v8]
  have hx8 : gpr32 f5 0 = w8 := by
    simp only [gpr32, hG5, h05]
  xstep Hc with P8 writes (bytesOf 4 w8)
  all_goals try (rw [h125])
  all_goals try (rw [hx8])
  all_goals try pside
  ihave P8 := ptsN_of_bytes $$ P8
  ihave Hs := x14_untop 35 (b := s - 16) (by bv_omega) $$ Hs Sz6
  ihave Hs := x14_untop 36 (b := s - 8) (by bv_omega) $$ Hs Sz5
  subst hw8
  have hp : xpPost V (s - 16) (fun r => r = 0x40d05b#64) f :=
    ⟨hcfg, hrip, by rw [hgpr]; exact h45, by have hr := hk5; xkr⟩
  iapply K $$ %f %hp Hs HW HB P4 P8

end SafeJIT.X86.Sep
