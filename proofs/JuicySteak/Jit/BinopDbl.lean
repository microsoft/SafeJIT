import JuicySteak.Jit.BinopInt

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option maxRecDepth 100000

/-- The double path of `genBinop` after the operand loads. -/
def dblTail (op : Nat) (branch : Option (Nat × Nat)) (ka : Int) : JM Unit := do
  let jumpWhen := branch.map (·.1) = some Sep.Op.JMP_IF_TRUE
  if op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV then
    if op = Sep.Op.ADD then FADD_D FT0 FT0 FT1
    else if op = Op.SUB then FSUB_D FT0 FT0 FT1
    else if op = Op.MUL then FMUL_D FT0 FT0 FT1
    else FDIV_D FT0 FT0 FT1
    FMV_X_D A3 FT0
    canonNan A3
    storeStack A3 ka AT_DOUBLE
  else
    let negate := op = Op.NE ∨ op = Sep.Op.SNE
    if op = Op.LT then FLT_D A3 FT0 FT1
    else if op = Op.GT then FLT_D A3 FT1 FT0
    else if op = Op.LE then FLE_D A3 FT0 FT1
    else if op = Op.GE then FLE_D A3 FT1 FT0
    else FEQ_D A3 FT0 FT1
    match branch with
    | some (_, target) =>
      jumpToPcUnless (if jumpWhen ≠ negate then BEQ else BNE) A3 ZERO target
    | none =>
      if negate then XORI A3 A3 1
      boxBool A3
      storeStack A3 ka AT_BOOL

/-- `40006030`: `FMV.X.D`, the NaN canonicalisation, and the store. -/
def cn2 (i : JIn) (s : JS) : JS := (exec (put 0x126e063#32) i (exec (put 0xe20006d3#32) i s).2).2
def cn4 (i : JIn) (s : JS) : JS := (exec (put 0x2469693#32) i (exec (put 0x7ff86b7#32) i (cn2 i s)).2).2
def cnS (k : Nat) (i : JIn) (s : JS) : JS :=
  (exec (storeStack 13 (k : Int) 2) i (exec (patchTo ((cn2 i s).buf.length - 1) (cn4 i s).buf.length) i
    (cn4 i s)).2).2

theorem da_add (br : Option (Nat × Nat)) (k : Nat) (i : JIn) (s : JS) :
    (exec (dblTail 8 br k) i s).2 = cnS k i (exec (put 0x2107053#32) i s).2 := by rfl
theorem da_sub (br : Option (Nat × Nat)) (k : Nat) (i : JIn) (s : JS) :
    (exec (dblTail 9 br k) i s).2 = cnS k i (exec (put 0xa107053#32) i s).2 := by rfl
theorem da_mul (br : Option (Nat × Nat)) (k : Nat) (i : JIn) (s : JS) :
    (exec (dblTail 10 br k) i s).2 = cnS k i (exec (put 0x12107053#32) i s).2 := by rfl
theorem da_div (br : Option (Nat × Nat)) (k : Nat) (i : JIn) (s : JS) :
    (exec (dblTail 11 br k) i s).2 = cnS k i (exec (put 0x1a107053#32) i s).2 := by rfl

/-- The comparison word for a non-arithmetic, non-negated op. -/
def fcw (op : Nat) : W :=
  if op = 19 then 0xa21016d3#32 else if op = 21 then 0xa20096d3#32 else if op = 20 then 0xa21006d3#32
  else if op = 22 then 0xa20086d3#32 else 0xa21026d3#32

set_option linter.unusedSimpArgs false

theorem dbl_cmp (op : Nat) (br : Option (Nat × Nat)) (bop : Int) (tgt k : Nat) (i : JIn) (s : JS)
    (hb : BrRel br bop tgt) (h : op = 19 ∨ op = 20 ∨ op = 21 ∨ op = 22 ∨ op = 23 ∨ op = 25) :
    (exec (dblTail op br k) i s).2 = if bop = -1 then
        (exec (storeStack 13 (k : Int) 3) i (exec (put 0x136e6b3#32) i (exec (put (fcw op)) i s).2).2).2 else
        (exec (jumpToPcUnless (if bop = 35 then 0 else 1) 13 0 tgt) i (exec (put (fcw op)) i s).2).2 := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, hb⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dblTail, Op.NE, Sep.Op.SNE, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.GT, Op.LE, Op.GE, fcw] <;>
    simp [exec_bind, boxBool, OR, FLT_D, FLE_D, FEQ_D, XORI, A3, exec_put] <;> try rfl
  · have : ¬ (b : Int) = -1 := by omega
    simp only [this, if_false]
    by_cases h35 : b = 35
    · subst h35
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [dblTail, Op.NE, Sep.Op.SNE, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.GT, Op.LE, Op.GE, fcw,
        Sep.Op.JMP_IF_TRUE, BEQ, BNE] <;>
      simp [exec_bind, FLT_D, FLE_D, FEQ_D, A3, ZERO, exec_put, jumpToPcUnless] <;> try rfl
    · rw [if_neg (by omega)]
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [dblTail, Op.NE, Sep.Op.SNE, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.GT, Op.LE, Op.GE, fcw,
        Sep.Op.JMP_IF_TRUE, BEQ, BNE, h35] <;>
      simp [exec_bind, FLT_D, FLE_D, FEQ_D, A3, ZERO, exec_put, jumpToPcUnless] <;> try rfl

theorem dbl_ne (op : Nat) (br : Option (Nat × Nat)) (bop : Int) (tgt k : Nat) (i : JIn) (s : JS)
    (hb : BrRel br bop tgt) (h : op = 24 ∨ op = 26) :
    (exec (dblTail op br k) i s).2 = if bop = -1 then
        (exec (storeStack 13 (k : Int) 3) i (exec (put 0x136e6b3#32) i (exec (put 0x16c693#32) i
          (exec (put 0xa21026d3#32) i s).2).2).2).2 else
        (exec (jumpToPcUnless (if bop = 35 then 1 else 0) 13 0 tgt) i (exec (put 0xa21026d3#32) i s).2).2 := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, hb⟩
  · rcases h with rfl | rfl <;>
    simp [dblTail, Op.NE, Sep.Op.SNE, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.GT, Op.LE, Op.GE] <;>
    simp [exec_bind, boxBool, OR, FLT_D, FLE_D, FEQ_D, XORI, A3, exec_put] <;> try rfl
  · have : ¬ (b : Int) = -1 := by omega
    simp only [this, if_false]
    by_cases h35 : b = 35
    · subst h35
      rcases h with rfl | rfl <;>
      simp [dblTail, Op.NE, Sep.Op.SNE, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.GT, Op.LE, Op.GE,
        Sep.Op.JMP_IF_TRUE, BEQ, BNE] <;>
      simp [exec_bind, FLT_D, FLE_D, FEQ_D, A3, ZERO, exec_put, jumpToPcUnless] <;> try rfl
    · rw [if_neg (by omega)]
      rcases h with rfl | rfl <;>
      simp [dblTail, Op.NE, Sep.Op.SNE, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.GT, Op.LE, Op.GE,
        Sep.Op.JMP_IF_TRUE, BEQ, BNE, h35] <;>
      simp [exec_bind, FLT_D, FLE_D, FEQ_D, A3, ZERO, exec_put, jumpToPcUnless] <;> try rfl

variable [G : JuicyGS]

set_option maxHeartbeats 8000000 in
/-- `40006030`: `FMV.X.D a3, ft0`, the NaN canonicalisation (`BLTU a3, s2` patched over `LUI`/`SLLI`), store. -/
theorem gb_cnan {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 12 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗ gbK x f os fp dq (cnS k i s) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x1a8#64, y, f⟩) {{ Φ }} := by
  have c2 : (cn2 i s).buf.length = s.buf.length + 2 ∧ (cn2 i s).stype = s.stype := by
    simp [cn2, exec_put]
  have c4 : (cn4 i s).buf.length = s.buf.length + 4 ∧ (cn4 i s).stype = s.stype := by
    simp [cn4, exec_put, c2.1, c2.2]
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := 0xe20006d3#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; try rfl) rfl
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
    iapply w_put (i := i) (j := x 10) (w := 0x126e063#32) g3.r0 g3.r3 (by rw [g3.r2]; bv_omega) hpm hj
      (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX]; try rfl) (by subst hy3; simp [updX]; rfl)
      rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y4 %g4 %e4 HW
  rw [show (exec (put 0x126e063#32) i (exec (put 0xe20006d3#32) i s).2).2 = cn2 i s from rfl]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try (rw [g4.r8]; done)
  all_goals try (rw [g4.r8]; bv_omega)
  sl_step Hc
  sl_regs y5 hy5
  have g5 : GbR x y5 k bop tgt := by subst hy5; gbr; exact g4
  ispecialize HW $$ HL
  iapply g_lift g5 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0x7ff86b7#32) g5.r0 g5.r3 (by rw [g5.r2]; bv_omega) hpm hj
      (by subst hy5; simp [updX, g4.r8]) (by subst hy5; simp [updX]; try rfl) (by subst hy5; simp [updX]; rfl)
      rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y6 %g6 %e6 HW
  have y69 : y6 9 = BitVec.signExtend 64 (BitVec.ofNat 32 (cn2 i s).buf.length) := by
    rw [e6 9 (by decide)]; subst hy5; simp [updX]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : GbR x y7 k bop tgt := by subst hy7; gbr; exact g6
  iapply g_lift g7 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0x2469693#32) g7.r0 g7.r3 (by rw [g7.r2]; bv_omega) hpm hj
      (by subst hy7; simp [updX, g6.r8]) (by subst hy7; simp [updX]; try rfl) (by subst hy7; simp [updX]; rfl)
      rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y8 %g8 %e8 HW
  have y89 : y8 9 = BitVec.signExtend 64 (BitVec.ofNat 32 (cn2 i s).buf.length) := by
    rw [e8 9 (by decide)]; subst hy7; simp [updX, y69]
  rw [show (exec (put 0x2469693#32) i (exec (put 0x7ff86b7#32) i (cn2 i s)).2).2 = cn4 i s from rfl]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try (rw [g8.r8]; done)
  all_goals try (rw [g8.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y9 hy9
  have g9 : GbR x y9 k bop tgt := by subst hy9; gbr; exact g8
  ispecialize HW $$ HL
  obtain ⟨n1, hn1⟩ : ∃ n, (cn2 i s).buf.length = n + 1 := ⟨s.buf.length + 1, by omega⟩
  iapply g_lift g9 $$ [] HW
  · iintro HW K
    iapply w_patch (i := i) (j := x 10) (at_ := (cn2 i s).buf.length - 1) (t := (cn4 i s).buf.length) g9.r0 hj
      (by subst hy9; simp [updX, g8.r8])
      (by subst hy9; simp [updX, y89]; rw [hn1, sext_ofNat (by omega), addiw_m1 (by omega)]; simp)
      (by subst hy9; simp [updX]; rw [sext_ofNat (by omega)])
      (by omega) (by omega) (by subst hy9; simp [updX]; rfl) rfl $$ Hc HW K
  iintro %y10 %g10 %e10 HW
  rw [← g10.r2]
  unfold cnS
  iapply gb_st (f := f) g10 (Or.inl ⟨rfl, rfl⟩) hsp hpm hj hfp (by rw [patchTo_stype, c4.2]; exact hk) hn
    (by rw [patchTo_len]; omega) $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `400062a4`: `FADD.D ft0, ft0, ft1`. -/
theorem gb_fadd {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 13 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗ gbK x f os fp dq (cnS k i (exec (put 0x2107053#32) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x41c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift (Q := (exec (put 0x2107053#32) i s).2) (P := &gen_binop+0x42c#64) g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := 0x2107053#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; try rfl) rfl
      (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  sl_step Hc
  iapply gb_cnan (f := f) g2 hsp hpm hj hfp (by simp [exec_put]; exact hk) hn (by simp [exec_put]; omega)
    $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `40006020`: `FSUB.D ft0, ft0, ft1`. -/
theorem gb_fsub {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 13 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗ gbK x f os fp dq (cnS k i (exec (put 0xa107053#32) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x198#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift (Q := (exec (put 0xa107053#32) i s).2) (P := &gen_binop+0x1a8#64) g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := 0xa107053#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; try rfl) rfl
      (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  iapply gb_cnan (f := f) g2 hsp hpm hj hfp (by simp [exec_put]; exact hk) hn (by simp [exec_put]; omega)
    $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `40006290`: `FMUL.D ft0, ft0, ft1`. -/
theorem gb_fmul {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 13 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗ gbK x f os fp dq (cnS k i (exec (put 0x12107053#32) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x408#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift (Q := (exec (put 0x12107053#32) i s).2) (P := &gen_binop+0x418#64) g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := 0x12107053#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; try rfl) rfl
      (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  sl_step Hc
  iapply gb_cnan (f := f) g2 hsp hpm hj hfp (by simp [exec_put]; exact hk) hn (by simp [exec_put]; omega)
    $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `400061dc`: `FDIV.D ft0, ft0, ft1`. -/
theorem gb_fdiv {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 13 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗ gbK x f os fp dq (cnS k i (exec (put 0x1a107053#32) i s).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x354#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift (Q := (exec (put 0x1a107053#32) i s).2) (P := &gen_binop+0x364#64) g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := 0x1a107053#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; try rfl) rfl
      (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  sl_step Hc
  iapply gb_cnan (f := f) g2 hsp hpm hj hfp (by simp [exec_put]; exact hk) hn (by simp [exec_put]; omega)
    $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `400065f0`: the fused branch on the comparison result: `a1 = 0x68463 | s9 << 12` (`BEQ`/`BNE a3, zero`). -/
theorem gb_fbr {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt f3 : Nat} (h : GbR x y k bop tgt)
    (hf : f3 = 0 ∨ f3 = 1) (h25 : y 25 = BitVec.ofNat 64 f3)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (ht : tgt < 2 ^ 31)
    (hl : s.buf.length + 2 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (jumpToPcUnless f3 13 0 tgt) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x768#64, y, f⟩) {{ Φ }} := by
  rw [exec_jtpU]
  iintro #Hc #HR #HΦ HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := encB 8 0 13 f3) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8])
      (by subst hy1; simp only [updX]; simp; rw [h25]; rcases hf with rfl | rfl <;> decide)
      (by subst hy1; simp [updX]; rfl) rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  rw [← g2.r2]
  iapply gb_jtp (f := f) g2 hsp hpm hj ht (by simp [exec_put]; omega) (by simp [exec_put]; omega)
    $$ Hc HR HΦ HW Fr K

theorem ofInt_bop35 {bop : Int} (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) :
    BitVec.ofInt 64 (bop - 35) = 0#64 ↔ bop = 35 := by
  constructor
  · intro e; have := congrArg BitVec.toInt e; rw [BitVec.toInt_ofInt] at this
    simp [Int.bmod] at this; omega
  · rintro rfl; decide

set_option maxHeartbeats 8000000 in
/-- `40006630`: put the comparison word `a1 + 0x6d3`, then box or branch on `s4`. -/
theorem gb_fcmp {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {w : W} (h : GbR x y k bop tgt)
    (h11 : (y 11 + 1747#64).setWidth 32 = w) (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31))
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then
        (exec (storeStack 13 (k : Int) 3) i (exec (put 0x136e6b3#32) i (exec (put w) i s).2).2).2 else
        (exec (jumpToPcUnless (if bop = 35 then 0 else 1) 13 0 tgt) i (exec (put w) i s).2).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x7a8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift (Q := (exec (put w) i s).2) (P := &gen_binop+0x7b4#64) g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := w) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simpa [updX] using h11) (by subst hy1; simp [updX]; try rfl)
      rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hc
  · have hb' : bop = -1 := (bop_bv hb).1 (by rw [← g2.r20]; simpa [g2.r0] using hc)
    rw [if_pos hb']
    sl_regs y3 hy3
    have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
    iapply gb_boxBool (f := f) g3 hsp hpm hj hfp (by simp [exec_put]; exact hk) hn (by simp [exec_put]; omega)
      $$ Hc HR HΦ Hnl HW Fr K
  · have hb' : ¬ bop = -1 := fun e => hc (by rw [g2.r20, g2.r0, e]; decide)
    rw [if_neg hb']
    sl_step Hc
    sl_regs y3 hy3
    have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
    iapply gb_fbr (f := f) (i := i) (f3 := if bop = 35 then 0 else 1) g3 (by split <;> simp)
      (by subst hy3; simp [updX, g2.r24, g2.r0]; by_cases h35 : bop = 35
          · rw [if_pos h35, (ofInt_bop35 hb).2 h35]; rfl
          · have hne := fun e => h35 ((ofInt_bop35 hb).1 e)
            rw [if_neg h35, if_pos (by bv_omega)])
      hsp hpm hj ht (by simp [exec_put]; omega) (by simp [exec_put]; omega) $$ Hc HR HΦ HW Fr K

set_option maxHeartbeats 8000000 in
/-- `400065d0` (`NE`/`SNE`): `FEQ.D`, then `XORI a3, a3, 1` and box, or the negated fused branch. -/
theorem gb_fne {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 10 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (if bop = -1 then
        (exec (storeStack 13 (k : Int) 3) i (exec (put 0x136e6b3#32) i (exec (put 0x16c693#32) i
          (exec (put 0xa21026d3#32) i s).2).2).2).2 else
        (exec (jumpToPcUnless (if bop = 35 then 1 else 0) 13 0 tgt) i (exec (put 0xa21026d3#32) i s).2).2) Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x748#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift (Q := (exec (put 0xa21026d3#32) i s).2) (P := &gen_binop+0x758#64) g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := 0xa21026d3#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; try rfl)
      rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  have y225 : y2 25 = if bop = 35 then 1#64 else 0#64 := by
    rw [e2 25 (by decide)]; subst hy1; simpa [updX] using h25
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hc
  · have hb' : bop = -1 := (bop_bv hb).1 (by rw [← g2.r20]; simpa [g2.r0] using hc)
    rw [if_pos hb']
    sl_regs y3 hy3
    have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
    iapply gb_putBool (f := f) (w := 0x16c693#32) g3 (by subst hy3; simp [updX]; try rfl) hsp hpm hj hfp
      (by simp [exec_put]; exact hk) hn (by simp [exec_put]; omega) $$ Hc HR HΦ Hnl HW Fr K
  · have hb' : ¬ bop = -1 := fun e => hc (by rw [g2.r20, g2.r0, e]; decide)
    rw [if_neg hb']
    sl_regs y3 hy3
    have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
    iapply gb_fbr (f := f) (i := i) (f3 := if bop = 35 then 1 else 0) g3 (by split <;> simp)
      (by subst hy3; simp [updX, y225]; split <;> rfl)
      hsp hpm hj ht (by simp [exec_put]; omega) (by simp [exec_put]; omega) $$ Hc HR HΦ HW Fr K

theorem slt_small : ∀ m o : BitVec 64, m < 256#64 → o < 256#64 → (((0 : BitVec 64) + m).slt o = true ↔ m < o) := by
  intro m o; bv_decide

theorem slt_op (op n : Nat) (hop : op < 256) (hn : n < 256) :
    ((0 : BitVec 64) + BitVec.ofNat 64 n).slt (BitVec.ofNat 64 op) = true ↔ n < op := by
  rw [slt_small _ _ (by bv_omega) (by bv_omega), BitVec.lt_def]; simp; omega

set_option maxHeartbeats 16000000 in
/-- `40006004`: the double path's opcode dispatch. -/
theorem gb_fdisp {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt op : Nat} {br : Option (Nat × Nat)}
    (h : GbR x y k bop tgt) (h19 : y 19 = BitVec.ofNat 64 op)
    (hop : (8 ≤ op ∧ op ≤ 11) ∨ (19 ≤ op ∧ op ≤ 26))
    (hb : BrRel br bop tgt) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 14 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (dblTail op br k) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x17c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  have hop' : op < 256 := by omega
  sl_step Hc
  sl_step Hc
  sl_cases c1
  · have : op = 10 := by simp only [h19, h.r0] at c1; bv_omega
    subst this
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply gb_fmul (f := f) g1 hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
    rw [← da_mul br k i s]; iexact K
  sl_step Hc
  sl_cases c2
  · have : 10 < op := by simp only [h19, h.r0] at c2; exact (slt_op op 10 hop' (by omega)).1 c2
    sl_step Hc
    sl_step Hc
    sl_cases c3
    · have : op ≠ 11 := by simp only [h19, h.r0] at c3; bv_omega
      sl_step Hc
      sl_step Hc
      sl_cases c4
      · have : op = 24 := by simp only [h19, h.r0] at c4; bv_omega
        subst this
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
        iapply gb_fne (f := f) g1 hb.hb (by subst hy1; simpa [updX] using h25) hsp hpm hj hfp ht hk hn
          (by omega) hF $$ Hc HR HΦ Hnl HW Fr
        rw [← dbl_ne 24 br bop tgt k i s hb (by omega)]; iexact K
      sl_step Hc
      sl_step Hc
      sl_cases c5
      · have : op ≠ 26 := by simp only [h19, h.r0] at c5; bv_omega
        sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_cases c6
        · have : op = 21 := by simp only [h19, h.r0] at c6; bv_omega
          have : op = 21 := by omega
          subst this
          sl_regs y1 hy1
          have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
          iapply gb_fcmp (f := f) (w := fcw 21) g1 (by subst hy1; simp [updX, fcw]; try rfl) hb.hb hsp hpm hj hfp ht hk hn
            (by omega) hF $$ Hc HR HΦ Hnl HW Fr
          rw [← dbl_cmp 21 br bop tgt k i s hb (by omega)]; iexact K
        have : op ≠ 21 := by simp only [h19, h.r0] at c6; bv_omega
        sl_step Hc
        sl_step Hc
        sl_cases c7
        · have : 21 < op := by simp only [h19, h.r0] at c7; exact (slt_op op 21 hop' (by omega)).1 c7
          sl_step Hc
          sl_step Hc
          sl_step Hc
          sl_cases c8
          · have : op = 22 := by simp only [h19, h.r0] at c8; bv_omega
            have : op = 22 := by omega
            subst this
            sl_regs y1 hy1
            have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
            iapply gb_fcmp (f := f) (w := fcw 22) g1 (by subst hy1; simp [updX, fcw]; try rfl) hb.hb hsp hpm hj hfp ht hk hn
              (by omega) hF $$ Hc HR HΦ Hnl HW Fr
            rw [← dbl_cmp 22 br bop tgt k i s hb (by omega)]; iexact K
          have : op ≠ 22 := by simp only [h19, h.r0] at c8; bv_omega
          sl_step Hc
          sl_step Hc
          have : op ≠ 24 := by simp only [h19, h.r0] at c4; bv_omega
          have : op = 23 ∨ op = 25 := by omega
          rcases this with rfl | rfl
          · sl_regs y1 hy1
            have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
            iapply gb_fcmp (f := f) (w := fcw 23) g1 (by subst hy1; simp [updX, fcw]; try rfl) hb.hb hsp hpm hj hfp ht hk hn
              (by omega) hF $$ Hc HR HΦ Hnl HW Fr
            rw [← dbl_cmp 23 br bop tgt k i s hb (by omega)]; iexact K
          · sl_regs y1 hy1
            have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
            iapply gb_fcmp (f := f) (w := fcw 25) g1 (by subst hy1; simp [updX, fcw]; try rfl) hb.hb hsp hpm hj hfp ht hk hn
              (by omega) hF $$ Hc HR HΦ Hnl HW Fr
            rw [← dbl_cmp 25 br bop tgt k i s hb (by omega)]; iexact K
        · have : ¬ 21 < op := by
            simp only [h19, h.r0] at c7; exact fun e => c7 ((slt_op op 21 hop' (by omega)).2 e)
          sl_step Hc
          sl_step Hc
          sl_step Hc
          sl_cases c8
          · have : op = 19 := by simp only [h19, h.r0] at c8; bv_omega
            have : op = 19 := by omega
            subst this
            sl_regs y1 hy1
            have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
            iapply gb_fcmp (f := f) (w := fcw 19) g1 (by subst hy1; simp [updX, fcw]; try rfl) hb.hb hsp hpm hj hfp ht hk hn
              (by omega) hF $$ Hc HR HΦ Hnl HW Fr
            rw [← dbl_cmp 19 br bop tgt k i s hb (by omega)]; iexact K
          have : op ≠ 19 := by simp only [h19, h.r0] at c8; bv_omega
          sl_step Hc
          sl_step Hc
          sl_step Hc
          sl_cases c9
          · exfalso; simp only [h19, h.r0] at c9; bv_omega
          · have : op = 20 := by simp only [h19, h.r0] at c9; bv_omega
            have : op = 20 := by omega
            subst this
            sl_regs y1 hy1
            have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
            iapply gb_fcmp (f := f) (w := fcw 20) g1 (by subst hy1; simp [updX, fcw]; try rfl) hb.hb hsp hpm hj hfp ht hk hn
              (by omega) hF $$ Hc HR HΦ Hnl HW Fr
            rw [← dbl_cmp 20 br bop tgt k i s hb (by omega)]; iexact K
      · have : op = 26 := by simp only [h19, h.r0] at c5; bv_omega
        subst this
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
        iapply gb_fne (f := f) g1 hb.hb (by subst hy1; simpa [updX] using h25) hsp hpm hj hfp ht hk hn
          (by omega) hF $$ Hc HR HΦ Hnl HW Fr
        rw [← dbl_ne 26 br bop tgt k i s hb (by omega)]; iexact K
    · have : op = 11 := by simp only [h19, h.r0] at c3; bv_omega
      subst this
      sl_regs y1 hy1
      have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
      iapply gb_fdiv (f := f) g1 hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
      rw [← da_div br k i s]; iexact K
  · have : op < 10 := by
      simp only [h19, h.r0] at c2
      have a1 : ¬ 10 < op := fun e => c2 ((slt_op op 10 hop' (by omega)).2 e)
      have a2 : op ≠ 10 := by simp only [h19, h.r0] at c1; bv_omega
      omega
    sl_step Hc
    sl_step Hc
    sl_cases c3
    · have : op = 8 := by simp only [h19, h.r0] at c3; bv_omega
      subst this
      sl_regs y1 hy1
      have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
      iapply gb_fadd (f := f) g1 hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
      rw [← da_add br k i s]; iexact K
    sl_step Hc
    sl_step Hc
    sl_cases c4
    · exfalso; simp only [h19, h.r0] at c3 c4; bv_omega
    · have : op = 9 := by simp only [h19, h.r0] at c4; bv_omega
      subst this
      sl_regs y1 hy1
      have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
      iapply gb_fsub (f := f) g1 hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
      rw [← da_sub br k i s]; iexact K


omit G in
theorem ld_facts (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hnl : i.fc.nlocals ≤ 65535) :
    (exec (loadDouble fr (k : Int)) i s).2.stype = s.stype ∧ (exec (loadDouble fr (k : Int)) i s).2.fix = s.fix ∧
    (exec (loadDouble fr (k : Int)) i s).2.buf.length ≤ s.buf.length + 22 :=
  ⟨(tyK_loadDouble fr k i s (by omega)).1, loadDouble_fix fr k i s (by omega),
    (loadDouble_grows fr k (by simp [SmallK]; omega)).le i s hnl⟩

/-- The state after the double path's operand loads. -/
def dblS (k : Nat) (i : JIn) (s : JS) : JS :=
  (exec (loadDouble 1 ((k + 1 : Nat) : Int)) i (exec (loadDouble 0 (k : Int)) i s).2).2

set_option maxHeartbeats 8000000 in
theorem gb_dbl {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt op : Nat} {br : Option (Nat × Nat)}
    (h : GbR x y k bop tgt) (h19 : y 19 = BitVec.ofNat 64 op)
    (hop : (8 ≤ op ∧ op ≤ 11) ∨ (19 ≤ op ∧ op ≤ 26))
    (hb : BrRel br bop tgt) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k + 1 < s.stype.length) (hn : i.fc.nlocals + k + 1 < 2 ^ 20)
    (hnl : i.fc.nlocals ≤ 65535) (hl : s.buf.length + 58 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (dblTail op br k) i (dblS k i s)).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x15c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  obtain ⟨a1, a2, a3⟩ := ld_facts 0 k i s (by omega) hnl
  generalize hS1 : (exec (loadDouble 0 (k : Int)) i s).2 = S1 at a1 a2 a3
  obtain ⟨b1, b2, b3⟩ := ld_facts 1 (k + 1) i S1 (by omega) hnl
  have eS : dblS k i s = (exec (loadDouble 1 ((k + 1 : Nat) : Int)) i S1).2 := by
    rw [← hS1]; rfl
  rw [eS]
  iterate 4 sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift (Q := S1) (P := &gen_binop+0x16c#64) g1 $$ [] HW
  · iintro HW K
    rw [← hS1]
    iapply w_ldbl (i := i) (s := s) (j := x 10) (fr := 0) (k := k) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm
      hj hfp (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX, h.r0]; try rfl)
      (by subst hy1; simp [updX, h.r21]) (by decide) (by omega) (by omega) (by subst hy1; simp [updX]; try rfl) rfl
      (by omega) $$ Hc HR HΦ Hnl HW K
  iintro %y2 %g2 %e2 HW
  iterate 4 sl_step Hc
  sl_regs y3 hy3
  have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
  iapply g_lift (Q := (exec (loadDouble 1 ((k + 1 : Nat) : Int)) i S1).2) (P := &gen_binop+0x17c#64) g3 $$ [] HW
  · iintro HW K
    iapply w_ldbl (i := i) (s := S1) (j := x 10) (fr := 1) (k := k + 1) g3.r0 g3.r3 (by rw [g3.r2]; bv_omega)
      hpm hj hfp (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX, g2.r0]; try rfl)
      (by subst hy3; simp [updX, g2.r18]) (by decide) (by rw [a1]; omega) (by omega)
      (by subst hy3; simp [updX]; try rfl) rfl (by omega) $$ Hc HR HΦ Hnl HW K
  iintro %y4 %g4 %e4 HW
  have keep : ∀ r, r ∉ callerSaved → r ∈ [19, 25] → y4 r = y r := by
    intro r hr hm
    have q : ∀ r ∈ [19, 25], r ∉ [1, 10, 11, 12] := by decide
    have q' := q r hm
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at q'
    obtain ⟨n1, n10, n11, n12⟩ := q'
    rw [e4 r hr, ← hy3]; simp [updX, n1, n10, n11, n12]
    rw [e2 r hr, ← hy1]; simp [updX, n1, n10, n11, n12]
  iapply gb_fdisp (f := f) g4 (by rw [keep 19 (by decide) (by decide)]; exact h19) hop
    hb (by rw [keep 25 (by decide) (by decide)]; exact h25)
    hsp hpm hj hfp ht (by rw [b1, a1]; omega) (by omega) (by omega) (by rw [b2, a2]; exact hF)
    $$ Hc HR HΦ Hnl HW Fr K

end JuicySteak.Jit
