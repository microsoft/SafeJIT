import JuicySteak.Jit.BinopTl

/-! `gen_binop`: the integer comparison blocks. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

omit G in
theorem exec_jtpU (f3 a b t : Nat) (i : JIn) (s : JS) :
    (exec (jumpToPcUnless f3 a b t) i s).2 = (exec (jumpToPc t) i (exec (put (encB 8 b a f3)) i s).2).2 := by
  simp only [jumpToPcUnless, exec_bind]

theorem fz_word {f3 : Nat} {sw : Bool} {P : Prop} [Decidable P] (hf : f3 = 0 ∨ f3 = 1 ∨ f3 = 4 ∨ f3 = 5) :
    BitVec.setWidth 32 (if sw = true then 10846208#64 else 11862016#64) |||
        BitVec.setWidth 32
          (BitVec.signExtend 64
            (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 f3 ^^^ if P then 1#64 else 0#64) <<< 12)) |||
      1123#32 =
    encB 8 (if sw = true then 10 else 11) (if sw = true then 11 else 10) (if P then f3 ^^^ 1 else f3) := by
  by_cases hP : P <;> simp only [hP, if_true, if_false] <;>
rcases hf with rfl | rfl | rfl | rfl <;> cases sw <;> decide

set_option maxHeartbeats 8000000 in
/-- `4000637c`: the fused compare-and-branch: `a1 |= (s1 ^ s9) << 12 | 0x463`, then put and jump. -/
theorem gb_fz {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt f3 a b : Nat} (h : GbR x y k bop tgt)
    (hf : f3 = 0 ∨ f3 = 1 ∨ f3 = 4 ∨ f3 = 5) (h9 : y 9 = BitVec.ofNat 64 f3)
    (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hab : (a = 10 ∧ b = 11 ∧ y 11 = 0xb50000#64) ∨ (a = 11 ∧ b = 10 ∧ y 11 = 0xa58000#64))
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (ht : tgt < 2 ^ 31)
    (hl : s.buf.length + 2 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (jumpToPcUnless (if bop = 35 then f3 ^^^ 1 else f3) a b tgt) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x4f4#64, y, f⟩) {{ Φ }} := by
  rw [exec_jtpU]
  iintro #Hc #HR #HΦ HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  rcases hab with ⟨rfl, rfl, h11⟩ | ⟨rfl, rfl, h11⟩
  · iapply gb_br (f := f) (w := encB 8 11 10 (if bop = 35 then f3 ^^^ 1 else f3))
      g1 (by subst hy1; simp only [updX]; simp; rw [h9, h25, h11]; exact fz_word (sw := false) hf) hsp hpm hj ht hl hF
      $$ Hc HR HΦ HW Fr K
  · iapply gb_br (f := f) (w := encB 8 10 11 (if bop = 35 then f3 ^^^ 1 else f3))
      g1 (by subst hy1; simp only [updX]; simp; rw [h9, h25, h11]; exact fz_word (sw := true) hf) hsp hpm hj ht hl hF
      $$ Hc HR HΦ HW Fr K

theorem bop_bv {bop : Int} (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) :
    BitVec.ofInt 64 bop = 18446744073709551615#64 ↔ bop = -1 := by
  constructor
  · intro e; rcases hb with hb | ⟨h1, h2⟩
    · exact hb
    · exfalso; have := congrArg BitVec.toInt e; rw [BitVec.toInt_ofInt] at this
      simp [Int.bmod] at this; omega
  · rintro rfl; decide

/-- The non-fused result of a comparison: `SLT a3, x, y` (then `XORI a3, a3, 1` if `neg`) and box. -/
def sltS (w : W) (neg : Bool) (k : Nat) (i : JIn) (s : JS) : JS :=
  let s1 := (exec (put w) i s).2
  let s2 := if neg then (exec (put 0x16c693#32) i s1).2 else s1
  (exec (storeStack 13 (k : Int) 3) i (exec (put 0x136e6b3#32) i s2).2).2

omit G in
theorem sltS_false (w : W) (k : Nat) (i : JIn) (s : JS) :
    sltS w false k i s = (exec (storeStack 13 (k : Int) 3) i (exec (put 0x136e6b3#32) i (exec (put w) i s).2).2).2 :=
  rfl

set_option maxHeartbeats 8000000 in
/-- `40006334`: put the `SLT` word in `a1`, then `XORI a3, a3, 1` and box. -/
theorem gb_sltn {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {w : W} (h : GbR x y k bop tgt)
    (h11 : (y 11).setWidth 32 = w)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 10 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗ gbK x f os fp dq (sltS w true k i s) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x4ac#64, y, f⟩) {{ Φ }} := by
  rw [show sltS w true k i s = (exec (storeStack 13 (k : Int) 3) i (exec (put 0x136e6b3#32) i
    (exec (put 0x16c693#32) i (exec (put w) i s).2).2).2).2 from rfl]
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := w) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simpa [updX] using h11) (by subst hy1; simp [updX]; rfl) rfl
      (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
  iapply g_lift g3 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0x16c693#32) g3.r0 g3.r3 (by rw [g3.r2]; bv_omega) hpm hj
      (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX]; try rfl) (by subst hy3; simp [updX]; rfl)
      rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y4 %g4 %e4 HW
  sl_step Hc
  iapply gb_boxBool (f := f) g4 hsp hpm hj hfp (by simp [exec_put]; exact hk) hn (by simp [exec_put]; omega)
    $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `40006324` (`GE`). -/
theorem gb_cGE {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0xb526b3#32 true k i s else
        (exec (jumpToPcUnless (if bop = 35 then 5 ^^^ 1 else 5) 10 11 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x49c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_cases hc
  · have hb' : ¬ bop = -1 := fun e => hc (by rw [h.r20, h.r0, e]; decide)
    rw [if_neg hb']
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_fz (f := f) (i := i) (f3 := 5) (a := 10) (b := 11) g1 (by omega) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simpa [updX] using h25)
      (Or.inl ⟨rfl, rfl, by subst hy1; simp [updX]⟩) hsp hpm hj ht (by omega) hF $$ Hc HR HΦ HW Fr K
  · have hb' : bop = -1 := (bop_bv hb).1 (by rw [← h.r20]; simpa [h.r0] using hc)
    rw [if_pos hb']
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_sltn (f := f) g1 (by subst hy1; simp [updX]; try rfl) hsp hpm hj hfp hk hn (by omega)
      $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `40006390` (`LE`). -/
theorem gb_cLE {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0xa5a6b3#32 true k i s else
        (exec (jumpToPcUnless (if bop = 35 then 5 ^^^ 1 else 5) 11 10 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x508#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_cases hc
  · have hb' : ¬ bop = -1 := fun e => hc (by rw [h.r20, h.r0, e]; decide)
    rw [if_neg hb']
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_fz (f := f) (i := i) (f3 := 5) (a := 11) (b := 10) g1 (by omega) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simpa [updX] using h25)
      (Or.inr ⟨rfl, rfl, by subst hy1; simp [updX]⟩) hsp hpm hj ht (by omega) hF $$ Hc HR HΦ HW Fr K
  · have hb' : bop = -1 := (bop_bv hb).1 (by rw [← h.r20]; simpa [h.r0] using hc)
    rw [if_pos hb']
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_sltn (f := f) g1 (by subst hy1; simp [updX]; try rfl) hsp hpm hj hfp hk hn (by omega)
      $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `40006350` (`GT`). -/
theorem gb_cGT {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0xa5a6b3#32 false k i s else
        (exec (jumpToPcUnless (if bop = 35 then 4 ^^^ 1 else 4) 11 10 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x4c8#64, y, f⟩) {{ Φ }} := by
  rw [sltS_false]
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_cases hc
  · have hb' : ¬ bop = -1 := fun e => hc (by rw [h.r20, h.r0, e]; decide)
    rw [if_neg hb']
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_fz (f := f) (i := i) (f3 := 4) (a := 11) (b := 10) g1 (by omega) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simpa [updX] using h25)
      (Or.inr ⟨rfl, rfl, by subst hy1; simp [updX]⟩) hsp hpm hj ht (by omega) hF $$ Hc HR HΦ HW Fr K
  · have hb' : bop = -1 := (bop_bv hb).1 (by rw [← h.r20]; simpa [h.r0] using hc)
    rw [if_pos hb']
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_putBool (f := f) g1 (by subst hy1; simp [updX]; try rfl) hsp hpm hj hfp hk hn (by omega)
      $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `40006364` (`LT`). -/
theorem gb_cLT {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0xb526b3#32 false k i s else
        (exec (jumpToPcUnless (if bop = 35 then 4 ^^^ 1 else 4) 10 11 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x4dc#64, y, f⟩) {{ Φ }} := by
  rw [sltS_false]
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hc
  · have hb' : bop = -1 := (bop_bv hb).1 (by rw [← h.r20]; simpa [h.r0] using hc)
    rw [if_pos hb']
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_putBool (f := f) g1 (by subst hy1; simp [updX]; try rfl) hsp hpm hj hfp hk hn (by omega)
      $$ Hc HR HΦ Hnl HW Fr K
  · have hb' : ¬ bop = -1 := fun e => hc (by rw [h.r20, h.r0, e]; decide)
    rw [if_neg hb']
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_fz (f := f) (i := i) (f3 := 4) (a := 10) (b := 11) g1 (by omega) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simpa [updX] using h25)
      (Or.inl ⟨rfl, rfl, by subst hy1; simp [updX]⟩) hsp hpm hj ht (by omega) hF $$ Hc HR HΦ HW Fr K

set_option maxHeartbeats 8000000 in
/-- `400062b8` (`EQ`). -/
theorem gb_cEQ {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0x16b693#32 false k i (exec (put 0xb546b3#32) i s).2 else
        (exec (jumpToPcUnless (if bop = 35 then 0 ^^^ 1 else 0) 10 11 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x430#64, y, f⟩) {{ Φ }} := by
  rw [sltS_false]
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_cases hc
  · have hb' : ¬ bop = -1 := fun e => hc (by rw [h.r20, h.r0, e]; decide)
    rw [if_neg hb']
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_fz (f := f) (i := i) (f3 := 0) (a := 10) (b := 11) g1 (by omega) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simpa [updX] using h25)
      (Or.inl ⟨rfl, rfl, by subst hy1; simp [updX]⟩) hsp hpm hj ht (by omega) hF $$ Hc HR HΦ HW Fr K
  · have hb' : bop = -1 := (bop_bv hb).1 (by rw [← h.r20]; simpa [h.r0] using hc)
    rw [if_pos hb']
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply g_lift g1 $$ [] HW
    · iintro HW K
      iapply w_put (i := i) (s := s) (j := x 10) (w := 0xb546b3#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
        (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; rfl) rfl
        (by omega) $$ Hc HR HΦ HW K
    iintro %y2 %g2 %e2 HW
    sl_step Hc
    sl_step Hc
    sl_regs y3 hy3
    have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
    iapply gb_putBool (f := f) g3 (by subst hy3; simp [updX]; try rfl) hsp hpm hj hfp
      (by simp [exec_put]; exact hk) hn (by simp [exec_put]; omega) $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `40006594` (`NE`). -/
theorem gb_cNE {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt) (h9 : y 9 = 1#64)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then sltS 0xd036b3#32 false k i (exec (put 0xb546b3#32) i s).2 else
        (exec (jumpToPcUnless (if bop = 35 then 1 ^^^ 1 else 1) 10 11 tgt) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x70c#64, y, f⟩) {{ Φ }} := by
  rw [sltS_false]
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_cases hc
  · have hb' : ¬ bop = -1 := fun e => hc (by rw [h.r20, h.r0, e]; decide)
    rw [if_neg hb']
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_fz (f := f) (i := i) (f3 := 1) (a := 10) (b := 11) g1 (by omega) (by subst hy1; simpa [updX] using h9)
      (by subst hy1; simpa [updX] using h25)
      (Or.inl ⟨rfl, rfl, by subst hy1; simp [updX]⟩) hsp hpm hj ht (by omega) hF $$ Hc HR HΦ HW Fr K
  · have hb' : bop = -1 := (bop_bv hb).1 (by rw [← h.r20]; simpa [h.r0] using hc)
    rw [if_pos hb']
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply g_lift g1 $$ [] HW
    · iintro HW K
      iapply w_put (i := i) (s := s) (j := x 10) (w := 0xb546b3#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
        (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; rfl) rfl
        (by omega) $$ Hc HR HΦ HW K
    iintro %y2 %g2 %e2 HW
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y3 hy3
    have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
    iapply g_lift g3 $$ [] HW
    · iintro HW K
      iapply w_put (i := i) (j := x 10) (w := 0xd036b3#32) g3.r0 g3.r3 (by rw [g3.r2]; bv_omega) hpm hj
        (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX]; try rfl) (by subst hy3; simp [updX]; rfl)
        rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
    iintro %y4 %g4 %e4 HW
    sl_step Hc
    iapply gb_boxBool (f := f) g4 hsp hpm hj hfp (by simp [exec_put]; exact hk) hn (by simp [exec_put]; omega)
      $$ Hc HR HΦ Hnl HW Fr K

end JuicySteak.Jit
