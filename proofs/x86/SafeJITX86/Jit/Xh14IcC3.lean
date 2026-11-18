import SafeJITX86.Jit.Xh14IcC2

/-! `gen_ic_check.constprop.0` (`0x409950`): from `0x409aab` to the return from `branch_fwd` at `0x409ad7`. -/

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
theorem xic_c3 {V : Vector (BitVec 64) 16} {f : Regs} {pm : Perm} {s j : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409aab#64) (h4 : (f .GPR)[4]! = s - 32) (hj : V[3]! = j)
    (hr : xpK V f) (hal : s.toNat % 16 = 0) (hsl : 296 ≤ s.toNat)
    (hl : bs.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x409950#64 xicCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 296) 37 -∗ xjOs os -∗
      xjBuf j bs -∗
      (∀ f', ⌜xpPost V s (fun r => r = 0x409ad7#64) f' ∧
          (f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (((bs ++ [4]) ++ Jit.branchFwdB (some 5)).length - 4)⌝ -∗
        slots (s - 296) 37 -∗ xjOs os -∗ xjBuf j ((bs ++ [4]) ++ Jit.branchFwdB (some 5)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have h3 : (f .GPR)[3]! = j := (hr 3 (by decide)).trans hj
  unfold xpK at hr
  generalize hG : f .GPR = G0 at *
  iintro #Hc #HR #HΦ Hs HW HB K
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  ihave ⟨%hle, Bc⟩ := xp_gbuf_len $$ Bc
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 bs.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 bs.length)
  all_goals try (rw [h3])
  all_goals try pside
  xstep Hc
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave ⟨Hs1, Hs⟩ := (slots_split (b := s - 152) 18 19 (by bv_omega)).1 $$ Hs
  iapply xic_siteC (E := E) (Φ := Φ) (os := os) (Gr := V) (s := s) (j := j) (b := b) (cap := cap) (bs := bs)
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
  have hx1 : gpr32 f 1 = l1 := by
    rw [hl1]; simp only [gpr32, hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h25]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hlen writes (bytesOf 4 l1)
  all_goals try (rw [h35])
  all_goals try (rw [hx1])
  all_goals try pside
  obtain ⟨y, hy⟩ : ∃ v : BitVec 8, v = 4#8 := ⟨_, rfl⟩
  xstep Hc with Hb writes (bytesOf 1 y)
  all_goals try (rw [h05, h25])
  all_goals try (subst hy; pside)
  ihave Hs := slots_cat 18 19 (by bv_omega) $$ Hs1 Hs
  ihave ⟨Hs, %q8, S8⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x409ad7#64 := ⟨_, rfl⟩
  xstep Hc with S8 writes (bytesOf 8 ra4)
  all_goals try (rw [h45])
  all_goals try (subst hra4; xq)
  ihave Hb := ptsN_of_bytes $$ Hb
  ihave Bc := Kc $$ %y Hb
  subst hl1
  ihave HB := x14_close1 (bs := bs) (y := y) hcap5 (by omega) $$ Hpb Hlen Hcap Bc
  subst hy
  iapply x14_bf (V := V) (a := s - 296) (n := 36) (s := s) (os := os) (pm := pm) (bs := bs ++ [4#8])
    (cc := some 5) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h45])
    (by have hr := hk5; xkr) (by bv_omega) (by omega) (by omega) hal (by omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h35])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; decide)
    (by intro c hc; cases hc; decide) (by simp only [List.length_append, List.length_singleton]; omega)
    $$ HR HΦ Hs S8 HW HB
  iintro %f2 %hp2 Hs HW HB
  subst hra4
  iapply K $$ %f2 %hp2 Hs HW HB

end SafeJIT.X86.Sep
