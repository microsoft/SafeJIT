import SafeJITX86.Jit.Xh14LdPatch

/-! `load_double` (`0x409f90`): from `0x40a057` (after the `put32` loop) to `0x40a0bf`:
`branchFwd (some CC_NE); CVTSI2SD32 x T1; jumpFwd; patchHere notInt`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
variable {os : OS} {pm : Perm} {E : CoPset} {Φ : Byte → IP}

theorem xld_rel (a L : Nat) (h : a + 4 ≤ L) :
    BitVec.ofNat 32 L - BitVec.ofNat 32 (a + 4) = Jit.relTo a L := by
  unfold Jit.relTo
  have : ((L : Int) - ((a : Int) + 4)) = ((L - (a + 4) : Nat) : Int) := by omega
  rw [this, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]
  omega

set_option maxHeartbeats 16000000 in
theorem xld_g2 {f : Regs} {s j : Addr} {x : Nat} {r15 : BitVec 64} {B : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40a057#64) (h4 : (f .GPR)[4]! = s) (h3 : (f .GPR)[3]! = j)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x) (h15 : (f .GPR)[15]! = r15) (hx : x < 16)
    (hal : s.toNat % 16 = 0) (hsl : 304 ≤ s.toNat) (hl : B.length + 64 < 2 ^ 29) :
    ⊢ codeAt 0x409f90#64 xldCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (s - 296) 37 -∗ xjOs os -∗ xjBuf j B -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40a0bf#64 ∧ (f' .GPR)[4]! = s ∧ (f' .GPR)[3]! = j ∧
          (f' .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x ∧ (f' .GPR)[15]! = r15 ∧
          (f' .GPR)[13]!.setWidth 32 = BitVec.ofNat 32
            ((B ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0xf2 0 0xf2a x false 10 0 ++ Jit.branchFwdB none).length - 4)⌝ -∗
        slots (s - 296) 37 -∗ xjOs os -∗
        xjBuf j (xldPatch (B ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0xf2 0 0xf2a x false 10 0 ++
          Jit.branchFwdB none) (B.length + 2)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs HW HB K
  generalize hG0 : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qa, Sa⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40a064#64 := ⟨_, rfl⟩
  xstep Hc with Sa writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (subst hra1; xq)
  have M := x14_bf (E := E) (Φ := Φ) (V := f .GPR) (os := os) (pm := pm) (a := s - 296) (n := 36)
    (s := s) (ra := ra1) (j := j) (bs := B) (cc := some 5) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
    (fun _ _ => rfl) (by bv_omega) (by omega) (by omega) hal (by omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by xrg) (by intro c hc; cases hc; decide) (by omega)
  iapply M $$ HR HΦ Hs Sa HW HB
  iintro %f2 %⟨⟨hcfg2, hrip2, h42, hk2⟩, h02⟩ Hs HW HB
  subst hra1
  have h32 : (f2 .GPR)[3]! = j := by
    rw [hk2 3 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3]
  have h52 : (f2 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x := by
    rw [hk2 5 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h5]
  have h152 : (f2 .GPR)[15]! = r15 := by
    rw [hk2 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h15]
  clear hgpr hcfg hrip M hk2
  generalize hG2 : f2 .GPR = G2 at *
  have hbf5 : (Jit.branchFwdB (some 5)).length = 6 := by simp [Jit.branchFwdB, Jit.le32]
  have hbfn : (Jit.branchFwdB none).length = 5 := by simp [Jit.branchFwdB, Jit.le32]
  have hE := xp_emitB_len 0xf2 0 0xf2a x false 10 0
  ihave ⟨Hs, %qb, Sb⟩ := x14_top 36 (b := s - 8) (by bv_omega) $$ Hs
  obtain ⟨z0, hz0⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with Sb writes (bytesOf 8 z0)
  all_goals try (rw [h42])
  all_goals try (subst hz0; xq)
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 x := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h52
  xstep Hc
  rw [hx5] at hgpr
  xstep Hc
  ihave ⟨Hs, %qc, Sc⟩ := x14_top 35 (b := s - 16) (by bv_omega) $$ Hs
  obtain ⟨za, hza⟩ : ∃ v : BitVec 64, v = 0xa#64 := ⟨_, rfl⟩
  xstep Hc with Sc writes (bytesOf 8 za)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42])
  all_goals try (subst hza; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hx0 : gpr32 f 0 = BitVec.ofNat 32 (B.length + 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h02]
    simp only [List.length_append, hbf5]; congr 1
  xstep Hc
  rw [hx0] at hgpr
  ihave ⟨Hs, %qd, Sd⟩ := x14_top 34 (b := s - 24) (by bv_omega) $$ Hs
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40a085#64 := ⟨_, rfl⟩
  xstep Hc with Sd writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42])
  all_goals try (subst hra2; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := f .GPR) (os := os) (pm := pm) (a := s - 296) (n := 34)
    (s := s - 16) (ra := ra2) (wa := za) (wd := z0) (j := j) (bs := B ++ Jit.branchFwdB (some 5)) (pfx := 0xf2)
    (w := 0) (opc := 0xf2a) (reg := x) (mem := false) (rm := 10) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h42]; bv_omega)
    (fun _ _ => rfl) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h32])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hza]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide)
    (by simp only [List.length_append, hbf5]; omega)
  rw [show s - 16 - 8 = s - 24 by bv_omega, show s - 16 + 8 = s - 8 by bv_omega] at M
  iapply M $$ HR HΦ Hs Sd Sc Sb HW HB
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs Sc Sb HW HB
  subst hra2
  have h33 : (f3 .GPR)[3]! = j := by
    rw [hk3 3 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h32]
  have h53 : (f3 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x := by
    rw [hk3 5 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h52]
  have h153 : (f3 .GPR)[15]! = r15 := by
    rw [hk3 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h152]
  have h123 : (f3 .GPR)[12]! = BitVec.ofNat 64 (B.length + 2) := by
    rw [hk3 12 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp; omega
  clear hgpr hcfg hrip M hk3
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qe, Se⟩ := x14_top 34 (b := s - 24) (by bv_omega) $$ Hs
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40a092#64 := ⟨_, rfl⟩
  xstep Hc with Se writes (bytesOf 8 ra3)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43])
  all_goals try (subst hra3; xq)
  have M := x14_bf (E := E) (Φ := Φ) (V := f .GPR) (os := os) (pm := pm) (a := s - 296) (n := 34)
    (s := s - 16) (ra := ra3) (j := j) (bs := B ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0xf2 0 0xf2a x false 10 0)
    (cc := none) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43]; try bv_omega)
    (fun _ _ => rfl) (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h33])
    (by xrg) (by intro c hc; cases hc) (by simp only [List.length_append, hbf5]; omega)
  rw [show s - 16 - 8 = s - 24 by bv_omega] at M
  iapply M $$ HR HΦ Hs Se HW HB
  iintro %f4 %⟨⟨hcfg4, hrip4, h44, hk4⟩, h04⟩ Hs HW HB
  subst hra3
  have h34 : (f4 .GPR)[3]! = j := by
    rw [hk4 3 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h33]
  have h54 : (f4 .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x := by
    rw [hk4 5 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h53]
  have h154 : (f4 .GPR)[15]! = r15 := by
    rw [hk4 15 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h153]
  have h124 : (f4 .GPR)[12]! = BitVec.ofNat 64 (B.length + 2) := by
    rw [hk4 12 (by decide), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h123]
  clear hgpr hcfg hrip M hk4
  generalize hG4 : f4 .GPR = G4 at *
  generalize hBB : B ++ Jit.branchFwdB (some 5) ++ Jit.emitB 0xf2 0 0xf2a x false 10 0 ++
    Jit.branchFwdB none = BB at *
  have hBBl : B.length + 2 + 4 ≤ BB.length := by
    rw [← hBB]; simp only [List.length_append, hbf5, hbfn]; omega
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 BB.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 BB.length)
  all_goals try (rw [h34])
  all_goals try pside
  xstep Hc with Sc (v := za)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h44])
  all_goals try xq
  xstep Hc
  have hy0 : gpr32 f 0 = BitVec.ofNat 32 (BB.length - 4) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h04
  xstep Hc
  rw [hy0] at hgpr
  have hy12 : (G4[12]! + 4#64).setWidth 32 = BitVec.ofNat 32 (B.length + 2 + 4) := by
    rw [h124]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hy12] at hgpr
  xstep Hc with Sb (v := z0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h44])
  all_goals try xq
  have hy7 : gpr32 f 7 - gpr32 f 0 = Jit.relTo (B.length + 2) BB.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    exact xld_rel _ _ hBBl
  xstep Hc
  rw [hy7] at hgpr
  have hy12' : gpr32 f 12 = BitVec.ofNat 32 (B.length + 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [h124]; apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  rw [hy12', cs_sext_ofNat (by omega)] at hgpr
  ihave Hs := x14_untop 35 (b := s - 16) (by bv_omega) $$ Hs Sc
  ihave Hs := x14_untop 36 (b := s - 8) (by bv_omega) $$ Hs Sb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply (xld_patch1 (E := E) (Φ := Φ) (j := j) (b := b) (cap := cap) (bs := BB) (a := B.length + 2) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h34])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact BitVec.setWidth_setWidth_of_le _ (by decide))
    hBBl) $$ Hc Hpb Bc
  iintro %f5 %⟨hcfg5, hrip5, hk5⟩ Hpb Bc
  iapply K $$ %f5 %⟨hcfg5, hrip5, ?_, ?_, ?_, ?_, ?_⟩ Hs HW [Hpb Hlen Hcap Bc]
  · rw [hk5 4 (by simp), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h44]
    bv_omega
  · rw [hk5 3 (by simp), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h34]
  · rw [hk5 5 (by simp), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h54]
  · rw [hk5 15 (by simp), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h154]
  · rw [hk5 13 (by simp), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  · unfold xjBuf
    iexists b, cap
    isplitr
    · ipureintro; simp only [xldPatch, List.length_set]; omega
    simp only [xldPatch, List.length_set]
    iframe Hpb Hlen Hcap Bc

end SafeJIT.X86.Sep
