import SafeJITX86.Jit.XJcIterDn
import SafeJITX86.Jit.XJcIterStub2

/-! # One iteration of `jit_compile`'s main loop: the head

`0x40b650` → the sign test of `depth[pc]`: read the instruction, `pc_map[pc] = -1`, its size
and its depth. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The `pc_map` of a compiler state, to be overwritten in place. -/
theorem xji_st_pm {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ bytesAt pmp rwPerm (xjI32 (s.pcMap.map (BitVec.ofInt 32))) ∗
      (∀ P : List Int, ⌜P.length = s.pcMap.length⌝ -∗ bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
        xjSt j pmp { s with pcMap := P }) := by
  have e : xjSt j pmp s = iprop(⌜∀ x ∈ s.fix, x.2 < s.pcMap.length⌝ ∗ xjBuf j s.buf ∗
      (ptsN (j + 24#64) (.own 1) rwPerm 8 pmp ∗
        mblock pmp (4 * s.pcMap.length) (xjI32 (s.pcMap.map (BitVec.ofInt 32)))) ∗
      xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
      xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed) := rfl
  rw [e]
  iintro ⟨%hfx, Hb, ⟨Hp8, Hm⟩, Hfx, Hde, Hg, Ht, Hf⟩
  unfold mblock
  icases Hm with ⟨%hm, Hh16, Hpad, Hby⟩
  iframe Hby
  iintro %P %hP Hby
  have e' : xjSt j pmp { s with pcMap := P } = iprop(⌜∀ x ∈ s.fix, x.2 < P.length⌝ ∗ xjBuf j s.buf ∗
      (ptsN (j + 24#64) (.own 1) rwPerm 8 pmp ∗
        mblock pmp (4 * P.length) (xjI32 (P.map (BitVec.ofInt 32)))) ∗
      xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
      xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed) := rfl
  rw [e']
  isplitr
  · ipureintro; rw [hP]; exact hfx
  isplitl [Hb]
  · iexact Hb
  isplitl [Hp8 Hh16 Hpad Hby]
  · isplitl [Hp8]
    · iexact Hp8
    unfold mblock
    rw [hP]
    isplitr
    · ipureintro
      obtain ⟨a1, a2, a3, a4⟩ := hm
      refine ⟨a1, a2, a3, by simp [xjf_I32_length, hP]⟩
    iframe
  iframe

omit G in
theorem xji_hd_sh2 (a : Addr) (pc : Nat) (h : pc < 2 ^ 31) :
    a + BitVec.signExtend 64 (BitVec.ofNat 32 pc) <<< 2#2 = a + BitVec.ofNat 64 (4 * pc) := by
  rw [cs_sext_ofNat h, BitVec.shiftLeft_eq']; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G in
theorem xji_hd_sh1 (a : Addr) (pc : Nat) (h : pc < 2 ^ 31) :
    a + BitVec.signExtend 64 (BitVec.ofNat 32 pc) <<< 1#2 = a + BitVec.ofNat 64 (2 * pc) := by
  rw [cs_sext_ofNat h, BitVec.shiftLeft_eq']; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G in
theorem xji_hd_ab (b : BitVec 8) :
    BitVec.setWidth 64 b <<< 2#2 + 4272544#64 = BitVec.ofNat 64 (0x4131a0 + 4 * b.toNat) := by
  have key : ∀ x : BitVec 64, x <<< 2#2 + 4272544#64 = 4272544#64 + x * 4#64 := by
    intro x; bv_decide
  rw [key, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have := b.isLt
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64)]; omega

omit G in
theorem xji_ab_lt (op : Nat) : opArgBytes op < 3 := by
  unfold opArgBytes; repeat' split
  all_goals omega

omit G in
theorem xji_hd_ww (x : BitVec 32) : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x)) = BitVec.setWidth 64 x := by
  apply BitVec.eq_of_toNat_eq; simp

omit G in
theorem xji_hd_b0 (b : BitVec 8) : BitVec.setWidth 64 b = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

omit G in
theorem xji_hd_msb (w : BitVec 16) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.signExtend 32 w))).msb = decide (w.toInt < 0) := by
  have : ∀ w : BitVec 16, (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.signExtend 32 w))).msb = w.msb := by
    intro w; bv_decide
  rw [this, BitVec.msb_eq_toInt]

omit G in
theorem xji_hd_d (w : BitVec 16) (h : 0 ≤ w.toInt) :
    BitVec.setWidth 64 (BitVec.signExtend 32 w) = BitVec.ofNat 64 w.toInt.toNat := by
  have hm : w.msb = false := by
    rw [BitVec.msb_eq_toInt]; simp; omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hm, BitVec.toInt_eq_toNat_of_msb hm]
  apply BitVec.eq_of_toNat_eq; simp

omit G in
theorem xji_hd_b (b : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 b)) = BitVec.ofNat 64 b.toNat := by
  apply BitVec.eq_of_toNat_eq; simp

omit G in
theorem xji_hd_12 (a : Nat) (h : a < 3) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.ofNat 32 a) + 1#64)) =
      BitVec.ofNat 64 (1 + a) := by
  rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 8000000 in
/-- `0x40b650` → the sign test of `depth[pc]` (`0x40b890` if negative, else `0x40b68d`). -/
theorem xji_hda {E : CoPset} {Φ : Byte → IP} {pm : Perm} {S p pmp : Addr} {fi : FnInfo} {P : List Int}
    {pc : Nat} (g : Regs) (hcfg : Cfg g) (hrip : g .RIP = 0x40b650#64) (h4 : (g .GPR)[4]! = S)
    (h14 : (g .GPR)[14]! = p) (h1 : (g .GPR)[1]! = pmp)
    (hpc : pc < fi.fc.len) (hop : fi.fc.byte pc < 45) (hP : pc < P.length) :
    ⊢ □ rtCtx pm -∗ □ fnRo p fi -∗ xjcPc S pc -∗ bytesAt pmp rwPerm (xjI32 (P.map (BitVec.ofInt 32))) -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = (if fi.fc.depthAt pc < 0 then 0x40b890#64 else 0x40b68d#64) ∧
          (g' .GPR)[4]! = S ∧ (g' .GPR)[14]! = p ∧ (g' .GPR)[1]! = pmp ∧
          (g' .GPR)[13]! = BitVec.ofNat 64 pc ∧ (g' .GPR)[3]! = pmp + BitVec.ofNat 64 (4 * pc) ∧
          (g' .GPR)[6]! = fi.codeP ∧ (g' .GPR)[10]! = BitVec.ofNat 64 (fi.fc.byte pc) ∧
          (g' .GPR)[15]! = BitVec.ofNat 64 (fi.fc.byte pc) ∧
          (g' .GPR)[2]! = BitVec.ofNat 64 (opSize (fi.fc.byte pc) - 1) ∧
          (g' .GPR)[12]! = BitVec.ofNat 64 (opSize (fi.fc.byte pc)) ∧
          (0 ≤ fi.fc.depthAt pc → (g' .GPR)[5]! = BitVec.ofNat 64 (fi.fc.depthAt pc).toNat ∧
            (g' .GPR)[0]! = BitVec.ofNat 64 (fi.fc.depthAt pc).toNat)⌝ -∗
        xjcPc S pc -∗ bytesAt pmp rwPerm (xjI32 ((P.set pc (-1)).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #Hfn Hpc Hp K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := (xji_hd_code (G := G)) $$ Ht
  ihave #Hab := (vb_ab (pm := pm) hop) $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, #Hcp, -, -, -, #Hdp, -, -, #Hcode, -, #Hdep, -⟩
  have hdl : fi.fc.depth.length = fi.fc.len := hwf.1.2.2.2.2.1
  have hlen : fi.fc.len ≤ 65535 := hwf.1.2.1
  ihave #Hd := xji_halfs_get (a := fi.depthP) (pm := rwPerm) fi.fc.depth pc (by omega) $$ Hdep
  ihave ⟨#Hb, -⟩ := bytesQ_read _ pc _ hpc $$ Hcode
  ihave #Hb := cell_ptsN1 $$ Hb
  rw [ptsN_eq_bytes 1]
  unfold xjcPc
  icases Hpc with ⟨Hpc, Hpc4⟩
  rw [ptsN_eq_bytes 4 S]
  rw [ptsN_eq_bytes 8 (p + 32#64) fi.codeP, ptsN_eq_bytes 8 (p + 64#64) fi.depthP]
  have ea : pmp + BitVec.signExtend 64 (BitVec.ofNat 32 pc) <<< 2#2 = pmp + BitVec.ofNat 64 (4 * pc) :=
    xji_hd_sh2 _ _ (by omega)
  have ha : fi.depthP + BitVec.signExtend 64 (BitVec.ofNat 32 pc) <<< 1#2 = fi.depthP + BitVec.ofNat 64 (2 * pc) :=
    xji_hd_sh1 _ _ (by omega)
  have eb : BitVec.setWidth 64 (fi.fc.code.getD pc 0) <<< 2#2 + 4272544#64 =
      BitVec.ofNat 64 (0x4131a0 + 4 * fi.fc.byte pc) := xji_hd_ab _
  have sx : BitVec.signExtend 64 (BitVec.ofNat 32 pc) = BitVec.ofNat 64 pc := cs_sext_ofNat (by omega)
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
  all_goals try rw [h4]
  all_goals try pside
  have r13 : (f .GPR)[13]! = BitVec.ofNat 64 pc := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact sx
  have q14 : (f .GPR)[14]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  xstep Hc with Hcp (v := fi.codeP)
  all_goals try rw [h14]
  all_goals try pside
  xstep Hc with Hb (v := fi.fc.code.getD pc 0)
  all_goals try rw [sx]
  all_goals try pside
  xstep Hc
  ihave ⟨Hx, Kx⟩ := xji_ints_set (p := pmp) (ws := P.map (BitVec.ofInt 32)) pc (by simp; omega) $$ Hp
  obtain ⟨w1, hw1⟩ : ∃ v : BitVec 32, v = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with Hx writes (bytesOf 4 w1)
  all_goals try rw [h1, ea]
  all_goals try (subst hw1; xji_side)
  xstep Hc
  have g10 : BitVec.setWidth 64 (gpr32 f 10) = BitVec.ofNat 64 (fi.fc.byte pc) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xji_hd_b _
  xstep Hc
  xstep Hc with Hab (v := BitVec.ofNat 32 (opArgBytes (fi.fc.byte pc)))
  all_goals try rw [eb]
  all_goals try (simpa using hdat.readable hfit hpm (n := 4) (off := 0) (by simp [bytesOf]))
  all_goals try pside
  xstep Hc with Hdp (v := fi.depthP)
  all_goals try rw [h14]
  all_goals try pside
  xstep Hc with Hd (v := fi.fc.depth[pc])
  all_goals try rw [ha]
  all_goals try pside
  xstep Hc
  have g5 : BitVec.setWidth 64 (gpr32 f 5) = BitVec.setWidth 64 (BitVec.signExtend 32 fi.fc.depth[pc]) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xji_hd_ww _
  xstep Hc
  have hpc2 : pc < fi.fc.depth.length := by omega
  have hd : fi.fc.depthAt pc = fi.fc.depth[pc].toInt := by
    unfold FnCode.depthAt; rw [if_pos hpc]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc2]
  have m5 : (gpr32 f 5).msb = decide (fi.fc.depthAt pc < 0) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hd]; exact xji_hd_msb _
  xstep Hc
  xstep Hc
  have hr : f .RIP = if fi.fc.depthAt pc < 0 then 0x40b890#64 else 0x40b68d#64 := by
    rw [hrip, m5]; by_cases h : fi.fc.depthAt pc < 0 <;> simp [h]
  have hab : opArgBytes (fi.fc.byte pc) < 3 := xji_ab_lt _
  iapply K $$ %f %⟨hcfg, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ [Hpc Hpc4] [Kx Hx]
  rotate_right 2
  · iframe
  · ihave Hp := Kx $$ [Hx]
    · subst hw1; iexact Hx
    rw [List.map_set, ← xji_m1]
    subst hw1; iexact Hp
  all_goals rw [hgpr]
  all_goals simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4, h14, h1, sx, g10, g5]
  · rw [← sx]; exact xji_hd_sh2 pmp pc (by omega)
  · exact xji_hd_b0 _
  · rw [cs_sext_ofNat (by omega)]; simp only [opSize]; congr 1; omega
  · simp only [opSize]; exact xji_hd_12 _ hab
  · intro h0; rw [hd] at h0 ⊢; exact ⟨xji_hd_d _ h0, xji_hd_d _ h0⟩

end SafeJIT.X86.Sep
