import SafeJITX86.Jit.Xh14LdG2
import SafeJITX86.Jit.Xh14LdEpi

/-! `load_double` (`0x409f90`): from `0x40a0f4` (after the deopt) to the return:
`MOVQ_X_R x T1; patchHere done`, then the epilogue. -/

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

set_option maxHeartbeats 16000000 in
theorem xld_g4 {Gr : Vector (BitVec 64) 16} {f : Regs} {pm' : Perm} {dq' : DFrac} {sp ra j : Addr} {x a : Nat}
    {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40a0f4#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h3 : (f .GPR)[3]! = j) (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 x)
    (h13 : (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 a)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) (hx : x < 16) (ha : a + 4 ≤ bs.length)
    (hal : sp.toNat % 16 = 8) (hsl : 344 ≤ sp.toNat) (hl : bs.length + 16 < 2 ^ 29) :
    ⊢ codeAt 0x409f90#64 xldCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 336) 37 -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesQ sp dq' pm' (qword ra) -∗ xjOs os -∗ xjBuf j bs -∗
      (∀ f', ⌜XRet Gr sp ra f'⌝ -∗ slots (sp - 336) 42 -∗ bytesQ sp dq' pm' (qword ra) -∗ xjOs os -∗
        xjBuf j (xldPatch (bs ++ Jit.emitB 0x66 1 0xf6e x false 10 0) a) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs S3 S5 S12 S13 S14 Hra HW HB K
  generalize hG0 : f .GPR = G0 at *
  ihave ⟨Hs, %qb, Sb⟩ := x14_top 36 (b := sp - 48) (by bv_omega) $$ Hs
  obtain ⟨z0, hz0⟩ : ∃ v : BitVec 64, v = 0#64 := ⟨_, rfl⟩
  xstep Hc with Sb writes (bytesOf 8 z0)
  all_goals try (rw [h4])
  all_goals try (subst hz0; xq)
  xstep Hc
  xstep Hc
  xstep Hc
  ihave ⟨Hs, %qc, Sc⟩ := x14_top 35 (b := sp - 56) (by bv_omega) $$ Hs
  obtain ⟨za, hza⟩ : ∃ v : BitVec 64, v = 0xa#64 := ⟨_, rfl⟩
  xstep Hc with Sc writes (bytesOf 8 za)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (subst hza; xq)
  xstep Hc
  have hx5 : gpr32 f 5 = BitVec.ofNat 32 x := by simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h5
  xstep Hc
  rw [hx5] at hgpr
  xstep Hc
  ihave ⟨Hs, %qd, Sd⟩ := x14_top 34 (b := sp - 64) (by bv_omega) $$ Hs
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40a115#64 := ⟨_, rfl⟩
  xstep Hc with Sd writes (bytesOf 8 ra2)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4])
  all_goals try (subst hra2; xq)
  have M := x14_emit (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := sp - 336) (n := 34) (s := sp - 56)
    (ra := ra2) (wa := za) (wd := z0) (j := j) (bs := bs) (pfx := 0x66) (w := 1)
    (opc := 0xf6e) (reg := x) (mem := false) (rm := 10) (disp := 0) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega)
    (fun i hi => by
      rw [hgpr]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne])
    (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h3])
    (by xrg) (by xrg) (by xrg) (by xrg) (by xrg) (by rw [hza]; decide) (by rw [hz0]; decide)
    (by decide) (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) hl
  rw [show sp - 56 - 8 = sp - 64 by bv_omega, show sp - 56 + 8 = sp - 48 by bv_omega] at M
  iapply M $$ HR HΦ Hs Sd Sc Sb HW HB
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs Sc Sb HW HB
  subst hra2
  clear hgpr hcfg hrip M
  unfold xpK at hk3
  have h33 : (f3 .GPR)[3]! = j := by rw [hk3 3 (by decide), hG0.symm.trans rfl] at *; rw [← hG0]; exact h3
  have h133 : (f3 .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 a := by rw [hk3 13 (by decide)]; first | exact h13 | (rw [← hG0]; exact h13)
  have h153 : (f3 .GPR)[15]! = Gr[15]! := by rw [hk3 15 (by decide)]; first | exact h15 | (rw [← hG0]; exact h15)
  generalize hG3 : f3 .GPR = G3 at *
  have hE := xp_emitB_len 0x66 1 0xf6e x false 10 0
  generalize hBB : bs ++ Jit.emitB 0x66 1 0xf6e x false 10 0 = BB at *
  have hBBl : a + 4 ≤ BB.length := by rw [← hBB]; simp only [List.length_append]; omega
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xp_open $$ HB
  rw [ptsN_eq_bytes 4 (j + 16#64) (BitVec.ofNat 32 BB.length)]
  xstep Hc with Hlen (v := BitVec.ofNat 32 BB.length)
  all_goals try (rw [h33])
  all_goals try pside
  have hy13 : (G3[13]! + 4#64).setWidth 32 = BitVec.ofNat 32 (a + 4) := by
    have e : (G3[13]! + 4#64).setWidth 32 = G3[13]!.setWidth 32 + 4#32 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [e, h133]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega
  xstep Hc
  rw [hy13] at hgpr
  xstep Hc with Sc (v := za)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43])
  all_goals try xq
  xstep Hc with Sb (v := z0)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43])
  all_goals try xq
  xstep Hc
  have hy7 : gpr32 f 7 - gpr32 f 0 = Jit.relTo a BB.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    exact xld_rel _ _ hBBl
  xstep Hc
  rw [hy7] at hgpr
  have hy13' : gpr32 f 13 = BitVec.ofNat 32 a := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h133
  xstep Hc
  rw [hy13', cs_sext_ofNat (by omega)] at hgpr
  ihave Hs := x14_untop 35 (b := sp - 56) (by bv_omega) $$ Hs Sc
  ihave Hs := x14_untop 36 (b := sp - 48) (by bv_omega) $$ Hs Sb
  ihave Hlen := ptsN_of_bytes $$ Hlen
  iapply (xld_patch2 (E := E) (Φ := Φ) (j := j) (b := b) (cap := cap) (bs := BB) (a := a) hcfg hrip
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h33])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        exact BitVec.setWidth_setWidth_of_le _ (by decide))
    hBBl) $$ Hc Hpb Bc
  iintro %f5 %⟨hcfg5, hrip5, hk5⟩ Hpb Bc
  iapply xld_epiA (E := E) (Φ := Φ) (Gr := Gr) hcfg5 hrip5
    (by rw [hk5 4 (by simp), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h43]
        bv_omega)
    (by rw [hk5 15 (by simp), hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h153])
    hpr' $$ Hc Hs S3 S5 S12 S13 S14 Hra
  iintro %f' %hret Hs Hra
  iapply K $$ %f' %hret Hs Hra HW
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; simp only [xldPatch, List.length_set]; omega
  simp only [xldPatch, List.length_set]
  iframe Hpb Hlen Hcap Bc

end SafeJIT.X86.Sep
