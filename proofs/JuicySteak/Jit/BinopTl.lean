import JuicySteak.Jit.BinopFr

/-! `gen_binop`: the tails shared by its paths. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

theorem fr12_close {a : Addr} {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64} : slots (a - 192) 12 ∗
    ptsN (a - 96) (.own 1) rwPerm 8 w0 ∗ ptsN (a - 88) (.own 1) rwPerm 8 w1 ∗ ptsN (a - 80) (.own 1) rwPerm 8 w2 ∗
    ptsN (a - 72) (.own 1) rwPerm 8 w3 ∗ ptsN (a - 64) (.own 1) rwPerm 8 w4 ∗ ptsN (a - 56) (.own 1) rwPerm 8 w5 ∗
    ptsN (a - 48) (.own 1) rwPerm 8 w6 ∗ ptsN (a - 40) (.own 1) rwPerm 8 w7 ∗ ptsN (a - 32) (.own 1) rwPerm 8 w8 ∗
    ptsN (a - 24) (.own 1) rwPerm 8 w9 ∗ ptsN (a - 16) (.own 1) rwPerm 8 w10 ∗ ptsN (a - 8) (.own 1) rwPerm 8 w11 ⊢
    slots (a - 192) 24 := by
  iintro ⟨H12, F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11⟩
  iapply (slots_split (a := a - 192) (b := a - 96) 12 12 (by bv_omega)).2
  iframe H12
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F5
  iapply slots_succ.2; isplitl [F6]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F6
  iapply slots_succ.2; isplitl [F7]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F7
  iapply slots_succ.2; isplitl [F8]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F8
  iapply slots_succ.2; isplitl [F9]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F9
  iapply slots_succ.2; isplitl [F10]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F10
  iapply slots_succ.2; isplitl [F11]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F11
  simp only [slots]; iempintro

set_option maxHeartbeats 8000000 in
/-- `40006174`: restore the frame and tail-call `jump_to_pc(j, target)`. -/
theorem gb_jtp {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS} {fp : Addr}
    {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt) (hsp : (x 2).toNat % 16 = 0)
    (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (ht : tgt < 2 ^ 31) (hl : s.buf.length + 1 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (x 10) fp dq (y 2) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (jumpToPc tgt) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x2ec#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW Fr K
  unfold gbW gbFr jCore
  icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  icases Fr with ⟨F1, F8, F9, F18, F19, F20, F21, F22, F23, F24, F25, ⟨%w, F0⟩⟩
  have y2 := h.r2
  ihave ⟨Hs34, Hs12⟩ := (slots_split (a := y 2 - 368) (b := x 2 - 192) 34 12 (by rw [y2]; bv_omega)).1 $$ Hs
  sl_step Hc
  sl_step Hc with F8
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F1
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F9
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F18
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F19
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F20
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F21
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F22
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F24
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc with F25
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  sl_step Hc with F23
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have ey : Clobbers x z callerSaved := by
    intro j hj; subst hz
    by_cases a2 : j = 2; · subst a2; sl_simp; rw [y2]; bv_omega
    by_cases a1 : j = 1; · subst a1; simp [updX]
    by_cases a8 : j = 8; · subst a8; simp [updX]
    by_cases a9 : j = 9; · subst a9; simp [updX]
    by_cases a18 : j = 18; · subst a18; simp [updX]
    by_cases a19 : j = 19; · subst a19; simp [updX]
    by_cases a20 : j = 20; · subst a20; simp [updX]
    by_cases a21 : j = 21; · subst a21; simp [updX]
    by_cases a22 : j = 22; · subst a22; simp [updX]
    by_cases a23 : j = 23; · subst a23; simp [updX]
    by_cases a24 : j = 24; · subst a24; simp [updX]
    by_cases a25 : j = 25; · subst a25; simp [updX]
    simp [updX, a1, a2, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25,
      show j ≠ 10 from fun e => hj (by subst e; decide), show j ≠ 11 from fun e => hj (by subst e; decide)]
    exact h.ro j hj (by simp [gbSaved]; omega)
  have z2 : z 2 = x 2 := ey 2 (by decide)
  have z10 : z 10 = x 10 := by subst hz; simp [updX, h.r8]
  have z11 : z 11 = BitVec.ofNat 64 tgt := by subst hz; simp [updX, h.r23]
  iapply jtp_bin (x := z) (ws := s.buf) (F := s.fix) (t := tgt) (by rw [ey 0 (by decide), ← h.ro 0 (by decide) (by decide)]; exact h.r0)
    (by rw [ey 3 (by decide), ← h.ro 3 (by decide) (by decide)]; exact h.r3) (by rw [z2]; exact hsp) hpm (by rw [z10]; exact hj) z11 ht hl hF
    $$ Hc HR HΦ [Hs12 F0 F25 F24 F23 F22 F21 F20 F19 F18 F9 F8 F1] Hos HS He HA [HJ] [HX]
  · rw [z2]; iapply fr12_close; iframe Hs12 F0 F25 F24 F23 F22 F21 F20 F19 F18 F9 F8 F1
  · rw [z10]; iexact HJ
  · rw [z10]; iexact HX
  iintro %x' %hc Hs Hos HS He HA HJ HX
  have z1 : z 1 = x 1 := ey 1 (by decide)
  rw [z1]
  unfold gbK
  iapply K $$ Hfn %x' %(fun j hj => (hc j hj).trans (ey j hj)) [Hs34 Hs] Hos HS He HA [HJ HF HG HT] [HX]
  · rw [z2]
    iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 58)) (b := x 2 - 192) 34 24 (by bv_omega)).2
    iframe Hs
    rw [y2]; iapply slots_mv (by bv_omega) $$ Hs34
  · rw [exec_jumpToPc]; unfold jCore; rw [z10]; iframe HJ HF HG HT
  · rw [exec_jumpToPc, z10]; iexact HX

/-- Run a wrapped callee from the body, keeping the register facts. -/
theorem g_lift {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {s Q : JS} {fp : Addr} {dq : DFrac}
    {k : Nat} {bop : Int} {tgt : Nat} {pc P : Addr} (g : GbR x y k bop tgt) :
    ⊢ (gbW os (x 10) fp dq (y 2) s -∗ (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os (x 10) fp dq (y 2) Q -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗ WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }}) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗
      (∀ y', ⌜GbR x y' k bop tgt⌝ -∗ ⌜∀ j, j ∉ callerSaved → y' j = y j⌝ -∗
        gbW os (x 10) fp dq (x 2 - 96) Q -∗ WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro W HW K
  rw [← g.r2]
  iapply W $$ HW
  iintro %y' %hc HW
  iapply K $$ %y' %(g.clob hc) %hc
  iexact HW

omit G in
theorem exec_boxInt_st (k t : Nat) (i : JIn) (s : JS) :
    (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) t) i s).2 =
      (exec (storeStack A3 (k : Int) t) i (exec (put 0x126e6b3#32) i (exec (put 0x206d693#32) i
        (exec (put 0x2069693#32) i s).2).2).2).2 := by
  simp only [boxInt, SLLI, SRLI, OR, exec_bind, exec_put]
  rfl

set_option maxHeartbeats 8000000 in
/-- `4000622c`: box the integer result in `a3` and store it. -/
theorem gb_boxInt {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 10 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x3a4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  rw [exec_boxInt_st]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := 0x2069693#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]) (by subst hy1; simp [updX]; rfl) rfl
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
    iapply w_put (i := i) (s := (exec (put 0x2069693#32) i s).2) (j := x 10) (w := 0x206d693#32) g3.r0 g3.r3
      (by rw [g3.r2]; bv_omega) hpm hj
      (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX]) (by subst hy3; simp [updX]; rfl) rfl
      (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y4 %g4 %e4 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : GbR x y5 k bop tgt := by subst hy5; gbr; exact g4
  iapply g_lift g5 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := (exec (put 0x206d693#32) i (exec (put 0x2069693#32) i s).2).2) (j := x 10)
      (w := 0x126e6b3#32) g5.r0 g5.r3
      (by rw [g5.r2]; bv_omega) hpm hj
      (by subst hy5; simp [updX, g4.r8]) (by subst hy5; simp [updX]) (by subst hy5; simp [updX]; rfl) rfl
      (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y6 %g6 %e6 HW
  rw [← g6.r2, show A3 = 13 from rfl, show AT_INT = 1 from rfl]
  iapply gb_st (f := f) g6 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hsp hpm hj hfp (by simp [exec_put]; omega) hn
    (by simp [exec_put]; omega) $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `400062e0`: box the boolean result in `a3` and store it. -/
theorem gb_boxBool {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 8 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (storeStack 13 (k : Int) 3) i (exec (put 0x136e6b3#32) i s).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x458#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := 0x136e6b3#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]) (by subst hy1; simp [updX]; rfl) rfl
      (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  rw [← g2.r2]
  iapply gb_st (f := f) g2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) hsp hpm hj hfp (by simp [exec_put]; omega) hn
    (by simp [exec_put]; omega) $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `400062d8`: put the word in `a1`, then box the boolean. -/
theorem gb_putBool {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {w : W} (h : GbR x y k bop tgt)
    (h11 : (y 11).setWidth 32 = w)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 9 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (storeStack 13 (k : Int) 3) i
        (exec (put 0x136e6b3#32) i (exec (put w) i s).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x450#64, y, f⟩) {{ Φ }} := by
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
  iapply gb_boxBool (f := f) g2 hsp hpm hj hfp (by simp [exec_put]; omega) hn
    (by simp [exec_put]; omega) $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `40006168`: put the (sign-extended) branch word in `a1`, then emit the jump. -/
theorem gb_br {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {w : W} (h : GbR x y k bop tgt)
    (h11 : (y 11).setWidth 32 = w)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (ht : tgt < 2 ^ 31)
    (hl : s.buf.length + 2 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (jumpToPc tgt) i (exec (put w) i s).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x2e0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := w) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8])
      (by subst hy1; simp [updX]; rw [← h11]; bv_decide)
      (by subst hy1; simp [updX]; rfl) rfl
      (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  rw [← g2.r2]
  iapply gb_jtp (f := f) g2 hsp hpm hj ht (by simp [exec_put]; omega) (by simp [exec_put]; omega)
    $$ Hc HR HΦ HW Fr K

omit G in
theorem deoptIf_len (f3 a b : Nat) (i : JIn) (s : JS) :
    (exec (deoptIf f3 a b) i s).2.buf.length ≤ s.buf.length + 1 ∧
      (exec (deoptIf f3 a b) i s).2.stype = s.stype := by
  rw [exec_deoptIf']; unfold deoptRes; split <;> simp

set_option maxHeartbeats 8000000 in
/-- `40006218`: overflow guard `deopt_if(BNE, a2, a3)`, then box. -/
theorem gb_ovf {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (deoptIf 1 12 13) i s).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x390#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_deopt (i := i) (s := s) (j := x 10) (f3 := 1) (rs1 := 12) (rs2 := 13) g1.r0 g1.r3
      (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX, h.r0]) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simp [updX, h.r0]) (by omega) (by omega) (by omega)
      (by subst hy1; simp [updX]; rfl) rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  have dl := deoptIf_len 1 12 13 i s
  iapply gb_boxInt (f := f) g2 hsp hpm hj hfp (by rw [dl.2]; exact hk) hn (by omega) $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- The one-instruction integer operations (`AND`/`OR`/`XOR`/`SLLW`/`SRAW`): put, then box. -/
theorem gb_op1 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {pc : Addr} {w : W} (h : GbR x y k bop tgt)
    (hpc : (pc = &gen_binop+0x530#64 ∧ w = 0xb576b3#32) ∨ (pc = &gen_binop+0x6e4#64 ∧ w = 0xb566b3#32) ∨
      (pc = &gen_binop+0x6d0#64 ∧ w = 0xb546b3#32) ∨ (pc = &gen_binop+0x6f8#64 ∧ w = 0xb516bb#32) ∨
      (pc = &gen_binop+0x51c#64 ∧ w = 0x40b556bb#32))
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (put w) i s).2).2 Φ -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  rcases hpc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply g_lift g1 $$ [] HW
    · iintro HW K
      iapply w_put (i := i) (s := s) (j := x 10) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
        (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX, h.r0]; rfl) (by subst hy1; simp [updX]; rfl) rfl
        (by omega) $$ Hc HR HΦ HW K
    iintro %y2 %g2 %e2 HW
    sl_step Hc
    iapply gb_boxInt (f := f) g2 hsp hpm hj hfp (by simp [exec_put]; omega) hn (by simp [exec_put]; omega)
      $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `ADD`/`SUB`: two puts, then the overflow guard. -/
theorem gb_op2 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {pc : Addr} {w1 w2 : W} (h : GbR x y k bop tgt)
    (hpc : (pc = &gen_binop+0x810#64 ∧ w1 = 0xb50633#32 ∧ w2 = 0xb506bb#32) ∨
      (pc = &gen_binop+0x370#64 ∧ w1 = 0x40b50633#32 ∧ w2 = 0x40b506bb#32))
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 13 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (deoptIf 1 12 13) i (exec (put w2) i (exec (put w1) i s).2).2).2).2 Φ -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  rcases hpc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    iapply g_lift g1 $$ [] HW
    · iintro HW K
      iapply w_put (i := i) (s := s) (j := x 10) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
        (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX, h.r0]; rfl) (by subst hy1; simp [updX]; rfl) rfl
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
      iapply w_put (i := i) (j := x 10) g3.r0 g3.r3 (by rw [g3.r2]; bv_omega) hpm hj
        (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX, g2.r0]; rfl) (by subst hy3; simp [updX]; rfl)
        rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
    iintro %y4 %g4 %e4 HW
  · sl_step Hc
    iapply gb_ovf (f := f) g4 hsp hpm hj hfp (by simp [exec_put]; omega) hn (by simp [exec_put]; omega)
      $$ Hc HR HΦ Hnl HW Fr K
  · iapply gb_ovf (f := f) g4 hsp hpm hj hfp (by simp [exec_put]; omega) hn (by simp [exec_put]; omega)
      $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `40006530` (`USHR`): put, `deopt_if(BLT, a3, zero)`, then box. -/
theorem gb_ushr {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 13 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (deoptIf 4 13 0) i (exec (put 0xb556bb#32) i s).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x6a8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX, h.r0]; rfl) (by subst hy1; simp [updX]; rfl) rfl
      (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
  iapply g_lift g3 $$ [] HW
  · iintro HW K
    iapply w_deopt (i := i) (j := x 10) (f3 := 4) (rs1 := 13) (rs2 := 0) g3.r0 g3.r3
      (by rw [g3.r2]; bv_omega) hpm hj
      (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, g2.r0])
      (by subst hy3; simp [updX, g2.r0]) (by omega) (by omega) (by omega)
      (by subst hy3; simp [updX]; rfl) rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y4 %g4 %e4 HW
  have dl := deoptIf_len 4 13 0 i (exec (put 0xb556bb#32) i s).2
  have hp : (exec (put 0xb556bb#32) i s).2.buf.length = s.buf.length + 1 := by simp [exec_put]
  have hq : (exec (put 0xb556bb#32) i s).2.stype = s.stype := by simp [exec_put]
  sl_step Hc
  iapply gb_boxInt (f := f) g4 hsp hpm hj hfp (by rw [dl.2, hq]; exact hk) hn (by omega)
    $$ Hc HR HΦ Hnl HW Fr K

end JuicySteak.Jit
