import SafeJITX86.Jit.XJcIterHd2
import SafeJITX86.Jit.XJcIterCase

/-! # One iteration of `jit_compile`'s main loop: the head, part 3

`0x40eb9c` → the `switch`: `pc_map[pc] = j.len`, `j.nguards = 0`, and the dispatch on the
opcode (the jump tables, the object operations, or the inline guard of an instruction without
type feedback at `0x40ebef`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- `0x40ee10`: the object operations' range test. -/
def xjiGtCode : List Byte := [0x41, 0x8d, 0x57, 0xd6, 0x80, 0xfa, 0x02, 0x0f, 0x87, 0xad, 0x17, 0x00, 0x00]

theorem xji_gt_code : textCode ⊢ codeAt 0x40ee10#64 xjiGtCode := textCode_code (by decide +kernel)

omit G HG in
theorem xji_ww2 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp

omit G HG in
theorem xji_add32 (a b : Nat) (h : b + a < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 a + BitVec.ofNat 32 b) = BitVec.ofNat 64 (b + a) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega

omit G HG in
theorem xji_inc (a : Nat) (h : a + 1 < 2 ^ 64) : BitVec.ofNat 64 a + 1#64 = BitVec.ofNat 64 (a + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega

omit G HG in
theorem xji_sw8 (a : Nat) (h : a < 256) : BitVec.setWidth 8 (BitVec.ofNat 64 a) = BitVec.ofNat 8 a := by
  apply BitVec.eq_of_toNat_eq; simp; try omega

omit G HG in
theorem xji_gt41b (x : BitVec 8) :
    (BitVec.ofBool (x.usubOverflow 41#8) = 0#1 ∧ BitVec.ofBool (x - 41#8 == 0) = 0#1) ↔ 41#8 < x := by
  bv_decide

omit G HG in
theorem xji_gt41 (a : Nat) (h : a < 256) :
    (BitVec.ofBool ((BitVec.ofNat 8 a).usubOverflow 41#8) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 8 a - 41#8 == 0) = 0#1) ↔ 41 < a := by
  rw [xji_gt41b, BitVec.lt_def]; simp; omega

theorem xji_fn_len {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.len ≤ 65535⌝ := by
  unfold fnRo
  iintro ⟨%hwf, -⟩
  ipureintro; exact hwf.1.2.1

omit G HG in
theorem xji_ja2 (a : Nat) (h1 : 41 < a) (h2 : a < 45) :
    ¬(BitVec.ofBool ((BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.ofNat 64 a + 18446744073709551574#64)))).usubOverflow 2#8) = 0#1 ∧
      BitVec.ofBool (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32
        (BitVec.ofNat 64 a + 18446744073709551574#64))) - 2#8 == 0) = 0#1) := by
  obtain rfl | rfl | rfl : a = 42 ∨ a = 43 ∨ a = 44 := by omega
  all_goals decide

omit G HG in
theorem xji_jt_addr (a : Nat) (h : a < 256) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 a)) <<< 3#2 + 4274184#64 =
      BitVec.ofNat 64 (4274184 + 8 * a) := by
  have key : ∀ b : BitVec 8, BitVec.setWidth 64 b <<< 3#2 + 4274184#64 =
      4274184#64 + BitVec.setWidth 64 b * 8#64 := by intro b; bv_decide
  rw [key, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

omit G HG in
theorem xji_jt_addr1 (a : Nat) (h : a < 256) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 a)) <<< 3#2 + 4273848#64 =
      BitVec.ofNat 64 (0x4198c0 + 8 * a) := by
  have key : ∀ b : BitVec 8, BitVec.setWidth 64 b <<< 3#2 + 4273848#64 =
      4273848#64 + BitVec.setWidth 64 b * 8#64 := by intro b; bv_decide
  rw [key, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

omit G HG in
theorem xji_zx8 (a : Nat) (h : a < 256) :
    BitVec.setWidth 64 (BitVec.setWidth 8 (BitVec.ofNat 64 a)) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp; omega

theorem xji_rd1 {a : Addr} {dq : DFrac} {p : Perm} (bs : List Byte) (i : Nat) (h : i < bs.length) :
    bytesQ a dq p bs ⊢ bytesQ (a + BitVec.ofNat 64 i) dq p (bytesOf 1 (bs.getD i 0)) ∗
      (bytesQ (a + BitVec.ofNat 64 i) dq p (bytesOf 1 (bs.getD i 0)) -∗ bytesQ a dq p bs) := by
  iintro H
  ihave ⟨Hb, K⟩ := bytesQ_read bs i a h $$ H
  ihave Hb := cell_ptsN1 $$ Hb
  rw [← ptsN_eq_bytes]
  isplitl [Hb]
  · iexact Hb
  iintro Hb
  iapply K
  iapply ptsN1_cell
  iexact Hb

omit G HG in
theorem xji_ob (x : BitVec 8) : BitVec.ofBool (x == 0) = 1#1 ↔ x = 0 := by
  by_cases h : x = 0
  · simp [h]
  · have : (x == 0) = false := by simpa using h
    rw [this]; simp; exact h

omit G HG in
theorem xji_bt : ∀ op, op < 42 →
    (BitVec.setWidth 1 (3908420239104#64 >>> (BitVec.ofNat 64 op &&& 63#64)) = 0#1 ↔
      Jit.collectsFeedback op = false) := by
  decide +kernel

theorem xji_fn_fb {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ bytesQ (p + 80#64) .discard rwPerm (bytesOf 8 fi.fbP) := by
  rw [← ptsN_eq_bytes]
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, Hf, -, -, -, -, -⟩
  iexact Hf

omit G HG in
theorem xji_cf_gt (a : Nat) (h1 : 41 < a) (h2 : a < 45) : Jit.collectsFeedback a = false := by
  obtain rfl | rfl | rfl : a = 42 ∨ a = 43 ∨ a = 44 := by omega
  all_goals decide

/-- `j.len` and `j.nguards` of a compiler state, the latter to be cleared. -/
theorem xji_st_lg {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ ⌜s.buf.length < 2 ^ 29⌝ ∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.guards.length) ∗
      (ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 0) -∗ xjSt j pmp { s with guards := [] }) := by
  have e : xjSt j pmp s = iprop(⌜∀ x ∈ s.fix, x.2 < s.pcMap.length⌝ ∗ xjBuf j s.buf ∗
      xjPcMap j pmp s.pcMap ∗ xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
      xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed) := rfl
  have e' : xjSt j pmp { s with guards := [] } = iprop(⌜∀ x ∈ s.fix, x.2 < s.pcMap.length⌝ ∗
      xjBuf j s.buf ∗ xjPcMap j pmp s.pcMap ∗ xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
      xjGuards j [] s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed) := rfl
  rw [e, e']
  iintro ⟨%hfx, Hb, Hpm, Hfx, Hde, Hg, Ht, Hf⟩
  unfold xjBuf xjGuards
  icases Hb with ⟨%b, %cap, %⟨hcap, hbl⟩, Hb8, Hl, Hcp, Hgb⟩
  icases Hg with ⟨%vs, %⟨hgl, hvl, hvs⟩, Hv, Hn, Htot⟩
  iframe Hl Hn
  isplitr
  · ipureintro; exact hbl
  iintro Hl Hn
  isplitr
  · ipureintro; exact hfx
  isplitl [Hb8 Hl Hcp Hgb]
  · iexists b, cap
    iframe
    ipureintro; exact ⟨hcap, hbl⟩
  iframe
  ipureintro; simp [hvl]

set_option maxHeartbeats 8000000 in
/-- `0x40eb9c` → the `switch`. -/
theorem xji_hdc {E : CoPset} {Φ : Byte → IP} {pm : Perm} {S p pmp : Addr} {fi : FnInfo} {fb : List Byte}
    {s : Jit.JS} {pc d : Nat} (g : Regs) (hcfg : Cfg g) (hrip : g .RIP = 0x40eb9c#64)
    (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p) (h1 : (g .GPR)[1]! = pmp)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = pmp + BitVec.ofNat 64 (4 * pc))
    (h6 : (g .GPR)[6]! = fi.codeP) (h10 : (g .GPR)[10]! = BitVec.ofNat 64 (fi.fc.byte pc))
    (h15 : (g .GPR)[15]! = BitVec.ofNat 64 (fi.fc.byte pc))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (opSize (fi.fc.byte pc)))
    (h0 : (g .GPR)[0]! = BitVec.ofNat 64 d) (h5 : (g .GPR)[5]! = BitVec.ofNat 64 d)
    (hpc : pc < fi.fc.len) (hop : fi.fc.byte pc < 45) (hfb : fb.length = fi.fc.len)
    (hP : pc < s.pcMap.length) :
    ⊢ □ rtCtx pm -∗ □ fnRo p fi -∗ xjcPc S pc -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ g', ⌜(¬(Jit.collectsFeedback (fi.fc.byte pc) = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0) ∧
            XJiC g' S p pmp fi.codeP pc (fi.fc.byte pc) d) ∨
          (Jit.collectsFeedback (fi.fc.byte pc) = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0 ∧
            Cfg g' ∧ g' .RIP = 0x40ebef#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[14]! = p ∧
            (g' .GPR)[13]! = BitVec.ofNat 64 pc ∧ (g' .GPR)[3]! = BitVec.ofNat 64 (pc + 1) ∧
            (g' .GPR)[12]! = BitVec.ofNat 64 (pc + opSize (fi.fc.byte pc)))⌝ -∗
        xjcPc S pc -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
        xjSt (S + 0x60#64) pmp { s with pcMap := s.pcMap.set pc s.buf.length, guards := [] } -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #Hfn Hpc Hfb Hst K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := (xji_hd_code (G := G)) $$ Ht
  ihave ⟨%hbl, Hl, Hn, Kst⟩ := xji_st_lg $$ Hst
  ihave %hlen := xji_fn_len $$ Hfn
  unfold xjcPc
  icases Hpc with ⟨Hpc, Hpc4⟩
  rw [ptsN_eq_bytes 4 S, show S + 96#64 + 16#64 = S + 112#64 by bv_omega,
    show S + 96#64 + 312#64 = S + 408#64 by bv_omega, ptsN_eq_bytes 4 (S + 112#64),
    ptsN_eq_bytes 4 (S + 408#64)]
  generalize hG : g .GPR = G0 at *
  xstep Hc with Hl (v := BitVec.ofNat 32 s.buf.length)
  all_goals try rw [h4]
  all_goals try pside
  xstep Hc with Hpc (v := BitVec.ofNat 32 pc)
  all_goals try rw [h4]
  all_goals try pside
  xstep Hc with Hn writes (bytesOf 4 (BitVec.ofNat 32 0))
  all_goals try rw [h4]
  all_goals try pside
  have g2 : gpr32 f 2 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xji_ww2 _
  ihave Hn := ptsN_of_bytes $$ Hn
  ihave Hst := Kst $$ Hl Hn
  ihave ⟨Hx0, Kpm⟩ := xji_st_pm $$ Hst
  ihave ⟨Hx, Kx⟩ := xji_ints_set (p := pmp) (ws := s.pcMap.map (BitVec.ofInt 32)) pc (by simp; omega) $$ Hx0
  xstep Hc with Hx writes (bytesOf 4 (BitVec.ofNat 32 s.buf.length))
  all_goals try rw [h3]
  all_goals try rw [g2]
  all_goals try pside
  ihave Hx := Kx $$ Hx
  ihave Hst := Kpm $$ %(s.pcMap.set pc s.buf.length) %(by simp) [Hx]
  · rw [List.map_set, BitVec.ofInt_natCast]; iexact Hx
  have hsz : opSize (fi.fc.byte pc) < 4 := by have := xji_ab_lt (fi.fc.byte pc); simp only [opSize]; omega
  have a12 : gpr32 f 12 = BitVec.ofNat 32 (opSize (fi.fc.byte pc)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h12]
    exact xji_sw32 _ (by omega)
  have a7 : gpr32 f 7 = BitVec.ofNat 32 pc := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact xji_ww2 _
  have hbpc : pc + opSize (fi.fc.byte pc) < 2 ^ 32 := by
    omega
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have r12 : (f .GPR)[12]! = BitVec.ofNat 64 (pc + opSize (fi.fc.byte pc)) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, a12, a7]
    exact xji_add32 _ _ hbpc
  have r3 : (f .GPR)[3]! = BitVec.ofNat 64 (pc + 1) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13]
    exact xji_inc _ (by omega)
  have e15 : BitVec.setWidth 8 G0[15]! = BitVec.ofNat 8 (fi.fc.byte pc) := by
    rw [h15]; exact xji_sw8 _ (by omega)
  rw [e15] at hrip
  have hgb := xji_gt41 (fi.fc.byte pc) (by omega)
  by_cases hgt : 41 < fi.fc.byte pc
  · rw [if_pos (hgb.2 hgt)] at hrip
    ihave #Hg := (xji_gt_code (G := G)) $$ Ht
    have e0 := hgpr
    generalize hG1 : f .GPR = G1 at *
    have g15 : G1[15]! = BitVec.ofNat 64 (fi.fc.byte pc) := by
      rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
    xstep Hg
    xstep Hg
    xstep Hg
    rw [g15, if_neg (xji_ja2 _ hgt hop)] at hrip
    have hk : ∀ k, k ≠ 2 → k ≠ 3 → k ≠ 7 → k ≠ 12 → (f .GPR)[k]! = G0[k]! := by
      intro k k2 k3 k7 k12
      rw [hgpr, vector_set!_getElem!_ne _ _ _ _ (Ne.symm k2), e0, vector_set!_getElem!_ne _ _ _ _ (Ne.symm k3),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm k12), vector_set!_getElem!_ne _ _ _ _ (Ne.symm k7),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm k2)]
    have hcf := xji_cf_gt _ hgt hop
    iapply K $$ %f %(Or.inl ⟨by simp [hcf], hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩) [Hpc Hpc4] Hfb Hst
    rotate_right 1
    · iframe
    · rw [hrip]; unfold xjiTgt; rw [if_neg (by omega)]
    · rw [hk 4 (by decide) (by decide) (by decide) (by decide), h4]
    · rw [hk 14 (by decide) (by decide) (by decide) (by decide), h14]
    · rw [hk 13 (by decide) (by decide) (by decide) (by decide), h13]
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r3
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [r12, Nat.add_comm]
    · rw [hk 5 (by decide) (by decide) (by decide) (by decide), h5]
    · rw [hk 0 (by decide) (by decide) (by decide) (by decide), h0]
    · rw [hk 1 (by decide) (by decide) (by decide) (by decide), h1]
    · rw [hk 6 (by decide) (by decide) (by decide) (by decide), h6]
    · rw [hk 10 (by decide) (by decide) (by decide) (by decide), h10]
    · rw [hk 15 (by decide) (by decide) (by decide) (by decide), h15]
    · intro h; omega
  · rw [if_neg (fun h => hgt (hgb.1 h))] at hrip
    have e0 := hgpr
    generalize hG1 : f .GPR = G1 at *
    have g15 : G1[15]! = BitVec.ofNat 64 (fi.fc.byte pc) := by
      rw [e0]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have hlt : fi.fc.byte pc < 42 := by omega
    have hbt := xji_bt _ hlt
    rw [g15] at hrip
    have e1 := hgpr
    generalize hG2 : f .GPR = G2 at *
    have hk : ∀ k, k ≠ 2 → k ≠ 3 → k ≠ 7 → k ≠ 11 → k ≠ 12 → G2[k]! = G0[k]! := by
      intro k k2 k3 k7 k11 k12
      rw [e1, vector_set!_getElem!_ne _ _ _ _ (Ne.symm k11), vector_set!_getElem!_ne _ _ _ _ (Ne.symm k7),
        e0, vector_set!_getElem!_ne _ _ _ _ (Ne.symm k3),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm k12), vector_set!_getElem!_ne _ _ _ _ (Ne.symm k7),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm k2)]
    have g3 : G2[3]! = BitVec.ofNat 64 (pc + 1) := by
      rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r3
    have g12 : G2[12]! = BitVec.ofNat 64 (pc + opSize (fi.fc.byte pc)) := by
      rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact r12
    have g7 : G2[7]! = 0x38dffffff00#64 := by
      rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    have g11 : G2[11]! = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
      rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      rw [r3, e0]; simp (disch := decide) only [vector_set!_getElem!_ne]; rw [h6]
    have g14 : G2[14]! = p := by rw [hk 14 (by decide) (by decide) (by decide) (by decide) (by decide), h14]
    have g13 : G2[13]! = BitVec.ofNat 64 pc := by
      rw [hk 13 (by decide) (by decide) (by decide) (by decide) (by decide), h13]
    have g15' : G2[15]! = BitVec.ofNat 64 (fi.fc.byte pc) := by
      rw [hk 15 (by decide) (by decide) (by decide) (by decide) (by decide), h15]
    by_cases hcol : Jit.collectsFeedback (fi.fc.byte pc) = true
    · rw [if_neg (fun h => by simp [hbt.1 h] at hcol)] at hrip
      ihave #Hfp := xji_fn_fb $$ Hfn
      xstep Hc with Hfp (v := fi.fbP)
      all_goals try rw [g14]
      all_goals try pside
      ihave ⟨Hb, Kb⟩ := xji_rd1 fb pc (by omega) $$ Hfb
      have a2 : (f .GPR)[2]! + (f .GPR)[13]! = fi.fbP + BitVec.ofNat 64 pc := by
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g13]
      xstep Hc with Hb (v := fb.getD pc 0)
      all_goals try rw [g13]
      all_goals try pside
      ihave Hfb := Kb $$ Hb
      xstep Hc
      have hfa : Jit.fbAt (xjcIn fi fb) pc = (fb.getD pc 0).toNat := rfl
      by_cases hz : fb.getD pc 0 = 0
      · rw [if_pos ((xji_ob _).2 hz)] at hrip
        have hk3 : ∀ k, k ≠ 2 → (f .GPR)[k]! = G2[k]! := fun k k2 => by
          rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm k2)]
        have hk0 : ∀ k, k ≠ 2 → k ≠ 3 → k ≠ 7 → k ≠ 11 → k ≠ 12 → (f .GPR)[k]! = G0[k]! :=
          fun k a b c d e => by rw [hk3 k a, hk k a b c d e]
        iapply K $$ %f %(Or.inr ⟨hcol, by rw [hfa, hz]; rfl, hcfg, hrip, ?_, ?_, ?_, ?_, ?_⟩)
          [Hpc Hpc4] Hfb Hst
        rotate_right 1
        · iframe
        · rw [hk0 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4]
        · rw [hk0 14 (by decide) (by decide) (by decide) (by decide) (by decide), h14]
        · rw [hk0 13 (by decide) (by decide) (by decide) (by decide) (by decide), h13]
        · rw [hk3 3 (by decide), g3]
        · rw [hk3 12 (by decide), g12, Nat.add_comm]
      · rw [if_neg (fun h => hz ((xji_ob _).1 h))] at hrip
        have hne1 : fi.fc.byte pc ≠ 1 := fun h => by rw [h] at hcol; exact absurd hcol (by decide)
        ihave %hpr := rtCtx_pm $$ HR
        ihave #Hj := xji_jt1 (pm := pm) hlt hne1 $$ HR
        xstep Hc
        xstep Hc with Hj (v := BitVec.ofNat 64 (xjiJt.getD (fi.fc.byte pc) 0))
        all_goals try rw [g15', xji_jt_addr1 _ (by omega)]
        all_goals try (simpa using (huser 0 (by simp [qword])).canonical)
        all_goals try (exact hdat.load8 hfit)
        all_goals try (simpa using hdat.readable hfit hpr (n := 8) (off := 0) (by simp [qword]))
        have hk3 : ∀ k, k ≠ 2 → (f .GPR)[k]! = G2[k]! := fun k k2 => by
          rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm k2)]
        have hk0 : ∀ k, k ≠ 2 → k ≠ 3 → k ≠ 7 → k ≠ 11 → k ≠ 12 → (f .GPR)[k]! = G0[k]! :=
          fun k a b c d e => by rw [hk3 k a, hk k a b c d e]
        have hnz : ¬(Jit.collectsFeedback (fi.fc.byte pc) = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0) :=
          fun h => hz (BitVec.eq_of_toNat_eq (by rw [← hfa, h.2]; rfl))
        iapply K $$ %f %(Or.inl ⟨hnz, hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
          [Hpc Hpc4] Hfb Hst
        rotate_right 1
        · iframe
        · rw [hrip]; unfold xjiTgt; rw [if_pos hlt]
        · rw [hk0 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4]
        · rw [hk0 14 (by decide) (by decide) (by decide) (by decide) (by decide), h14]
        · rw [hk0 13 (by decide) (by decide) (by decide) (by decide) (by decide), h13]
        · rw [hk3 3 (by decide), g3]
        · rw [hk3 12 (by decide), g12, Nat.add_comm]
        · rw [hk0 5 (by decide) (by decide) (by decide) (by decide) (by decide), h5]
        · rw [hk0 0 (by decide) (by decide) (by decide) (by decide) (by decide), h0]
        · rw [hk0 1 (by decide) (by decide) (by decide) (by decide) (by decide), h1]
        · rw [hk0 6 (by decide) (by decide) (by decide) (by decide) (by decide), h6]
        · rw [hk0 10 (by decide) (by decide) (by decide) (by decide) (by decide), h10]
        · rw [hk0 15 (by decide) (by decide) (by decide) (by decide) (by decide), h15]
        · intro _
          refine ⟨by rw [hk3 11 (by decide), g11], ?_, by rw [hk3 7 (by decide), g7]⟩
          rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
          rw [g15']; exact xji_zx8 _ (by omega)
    · rw [if_pos (hbt.2 (Bool.eq_false_iff.2 hcol))] at hrip
      ihave #Hs := (xji_st_code (G := G)) $$ Ht
      ihave %hpr := rtCtx_pm $$ HR
      ihave #Hj := xji_jt2 (pm := pm) hlt $$ HR
      xstep Hs
      xstep Hs with Hj (v := BitVec.ofNat 64 (xjiJt.getD (fi.fc.byte pc) 0))
      all_goals try rw [g15', xji_jt_addr _ (by omega)]
      all_goals try (simpa using (huser 0 (by simp [qword])).canonical)
      all_goals try (exact hdat.load8 hfit)
      all_goals try (simpa using hdat.readable hfit hpr (n := 8) (off := 0) (by simp [qword]))
      have hk3 : ∀ k, k ≠ 2 → (f .GPR)[k]! = G2[k]! := fun k k2 => by
        rw [hgpr]; simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm k2)]
      have hk0 : ∀ k, k ≠ 2 → k ≠ 3 → k ≠ 7 → k ≠ 11 → k ≠ 12 → (f .GPR)[k]! = G0[k]! :=
        fun k a b c d e => by rw [hk3 k a, hk k a b c d e]
      iapply K $$ %f %(Or.inl ⟨fun h => hcol h.1, hcfg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
        [Hpc Hpc4] Hfb Hst
      rotate_right 1
      · iframe
      · rw [hrip]; unfold xjiTgt; rw [if_pos hlt]
      · rw [hk0 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4]
      · rw [hk0 14 (by decide) (by decide) (by decide) (by decide) (by decide), h14]
      · rw [hk0 13 (by decide) (by decide) (by decide) (by decide) (by decide), h13]
      · rw [hk3 3 (by decide), g3]
      · rw [hk3 12 (by decide), g12, Nat.add_comm]
      · rw [hk0 5 (by decide) (by decide) (by decide) (by decide) (by decide), h5]
      · rw [hk0 0 (by decide) (by decide) (by decide) (by decide) (by decide), h0]
      · rw [hk0 1 (by decide) (by decide) (by decide) (by decide) (by decide), h1]
      · rw [hk0 6 (by decide) (by decide) (by decide) (by decide) (by decide), h6]
      · rw [hk0 10 (by decide) (by decide) (by decide) (by decide) (by decide), h10]
      · rw [hk0 15 (by decide) (by decide) (by decide) (by decide) (by decide), h15]
      · intro _
        refine ⟨by rw [hk3 11 (by decide), g11], ?_, by rw [hk3 7 (by decide), g7]⟩
        rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        rw [g15']; exact xji_zx8 _ (by omega)

end SafeJIT.X86.Sep
