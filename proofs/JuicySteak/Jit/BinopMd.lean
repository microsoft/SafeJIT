import JuicySteak.Jit.BinopTl

/-! `gen_binop`: the integer `MUL`/`DIV`/`MOD` blocks. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

/-- The `len` field of `struct J`, borrowed from `gbW`. -/
theorem gbW_len {os : OS} {j fp sp : Addr} {dq : DFrac} {s : JS} :
    gbW os j fp dq sp s ⊢ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗ gbW os j fp dq sp s) := by
  unfold gbW jCore jBuf
  iintro ⟨Hs, Hos, HS, He, HA, ⟨⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩, HF, HG, HT⟩, HX, Hfn⟩
  isplitl [Hlen]
  · iexact Hlen
  iintro Hlen
  iframe Hs Hos HS He HA HF HG HT HX Hfn
  iexists b; iexists cap; iexists rest
  isplitr
  · exact BI.pure_intro hinv
  iframe Hbp Hlen Hcap Hold


omit G in
theorem patchTo_stype (a t : Nat) (i : JIn) (s : JS) : (exec (patchTo a t) i s).2.stype = s.stype := by
  simp [exec_patchTo]

set_option maxHeartbeats 8000000 in
/-- `40006418`: `deopt_if(BLT, r, zero)`, patch the forward branch at `s1` to here, then box. -/
theorem gb_dpatch {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {r at_ : Nat} (h : GbR x y k bop tgt)
    (h10 : y 10 = x 10) (h11 : y 11 = 4#64) (h12 : y 12 = BitVec.ofNat 64 r) (h13 : y 13 = 0#64)
    (h9 : y 9 = BitVec.ofNat 64 at_) (hr : r < 32) (hat : at_ < s.buf.length)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 12 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (patchTo at_ (exec (deoptIf 4 r 0) i s).2.buf.length) i (exec (deoptIf 4 r 0) i s).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x590#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_deopt (i := i) (s := s) (j := x 10) (f3 := 4) (rs1 := r) (rs2 := 0) g1.r0 g1.r3
      (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h10]) (by subst hy1; simp [updX, h11]) (by subst hy1; simp [updX, h12])
      (by subst hy1; simp [updX, h13]) (by omega) hr (by omega)
      (by subst hy1; simp [updX]; rfl) rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  have dl := deoptIf_len 4 r 0 i s
  have dg : s.buf.length ≤ (exec (deoptIf 4 r 0) i s).2.buf.length := by
    rw [exec_deoptIf']; unfold deoptRes; split <;> simp
  have y29 : y2 9 = BitVec.ofNat 64 at_ := by
    rw [e2 9 (by decide)]; subst hy1; simp [updX, h9]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try (rw [g2.r8]; done)
  all_goals try (rw [g2.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
  ispecialize HW $$ HL
  iapply g_lift g3 $$ [] HW
  · iintro HW K
    iapply w_patch (i := i) (j := x 10) (at_ := at_) (t := (exec (deoptIf 4 r 0) i s).2.buf.length) g3.r0 hj
      (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX, y29])
      (by subst hy3; simp [updX]; rw [sext_ofNat (by omega)])
      (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl $$ Hc HW K
  iintro %y4 %g4 %e4 HW
  sl_step Hc
  iapply gb_boxInt (f := f) g4 hsp hpm hj hfp (by rw [patchTo_stype, dl.2]; exact hk) hn
    (by rw [patchTo_len]; omega) $$ Hc HR HΦ Hnl HW Fr K

/-- The state after `MOD`'s first part: guard `b ≠ 0`, `REM`, forward branch. -/
def modS (i : JIn) (s : JS) : JS :=
  (exec (put 0x69063#32) i (exec (put 0x2b566b3#32) i (exec (deoptIf 0 11 0) i s).2).2).2

set_option maxHeartbeats 8000000 in
/-- `400063cc` (`MOD`). -/
theorem gb_mod {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (patchTo ((modS i s).buf.length - 1) (exec (deoptIf 4 10 0) i (modS i s)).2.buf.length) i
          (exec (deoptIf 4 10 0) i (modS i s)).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x544#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  have dl := deoptIf_len 0 11 0 i s
  have hm : (modS i s).buf.length = (exec (deoptIf 0 11 0) i s).2.buf.length + 2 ∧
      (modS i s).stype = s.stype := by
    unfold modS; simp [exec_put, dl.2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_deopt (i := i) (s := s) (j := x 10) (f3 := 0) (rs1 := 11) (rs2 := 0) g1.r0 g1.r3
      (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX, h.r0]) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simp [updX, h.r0]) (by omega) (by omega) (by omega)
      (by subst hy1; simp [updX]; rfl) rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
  iapply g_lift g3 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0x2b566b3#32) g3.r0 g3.r3 (by rw [g3.r2]; bv_omega) hpm hj
      (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX]; try rfl) (by subst hy3; simp [updX]; rfl)
      rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y4 %g4 %e4 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : GbR x y5 k bop tgt := by subst hy5; gbr; exact g4
  iapply g_lift g5 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0x69063#32) g5.r0 g5.r3 (by rw [g5.r2]; bv_omega) hpm hj
      (by subst hy5; simp [updX, g4.r8]) (by subst hy5; simp [updX]; try rfl) (by subst hy5; simp [updX]; rfl)
      rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y6 %g6 %e6 HW
  rw [show (exec (put 0x69063#32) i (exec (put 0x2b566b3#32) i (exec (deoptIf 0 11 0) i s).2).2).2 = modS i s
    from rfl]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try (rw [g6.r8]; done)
  all_goals try (rw [g6.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : GbR x y7 k bop tgt := by subst hy7; gbr; exact g6
  ispecialize HW $$ HL
  obtain ⟨n1, hn1⟩ : ∃ n, (modS i s).buf.length = n + 1 := ⟨_, (by omega : _ = ((modS i s).buf.length - 1) + 1)⟩
  iapply gb_dpatch (f := f) (r := 10) (at_ := (modS i s).buf.length - 1) g7
    (by subst hy7; simp [updX, g6.r8]) (by subst hy7; simp [updX, g6.r0]) (by subst hy7; simp [updX, g6.r0])
    (by subst hy7; simp [updX, g6.r0])
    (by subst hy7; simp [updX]; rw [hn1, sext_ofNat (by omega), addiw_m1 (by omega)]; simp)
    (by omega) (by omega) hsp hpm hj hfp (by rw [hm.2]; exact hk) hn (by omega) $$ Hc HR HΦ Hnl HW Fr K

/-- The state after `MUL`'s first part: `MUL`, `SEXT.W`, overflow guard, forward branch. -/
def mulS (i : JIn) (s : JS) : JS :=
  (exec (put 0x69063#32) i (exec (deoptIf 1 12 13) i (exec (put 0x6069b#32) i
    (exec (put 0x2b50633#32) i s).2).2).2).2

set_option maxHeartbeats 8000000 in
/-- `400064c0` (`MUL`). -/
theorem gb_mul {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 18 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (patchTo ((mulS i s).buf.length - 1)
            (exec (deoptIf 4 5 0) i (exec (put 0xb562b3#32) i (mulS i s)).2).2.buf.length) i
          (exec (deoptIf 4 5 0) i (exec (put 0xb562b3#32) i (mulS i s)).2).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x638#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  have dl := deoptIf_len 1 12 13 i (exec (put 0x6069b#32) i (exec (put 0x2b50633#32) i s).2).2
  have hm : (mulS i s).buf.length ≤ s.buf.length + 4 ∧ 0 < (mulS i s).buf.length ∧
      (mulS i s).stype = s.stype := by
    unfold mulS; simp [exec_put] at dl ⊢; simp [dl.2]; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := s) (j := x 10) (w := 0x2b50633#32) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; rfl)
      rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
  iapply g_lift g3 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0x6069b#32) g3.r0 g3.r3 (by rw [g3.r2]; bv_omega) hpm hj
      (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX]; try rfl) (by subst hy3; simp [updX]; rfl)
      rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y4 %g4 %e4 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : GbR x y5 k bop tgt := by subst hy5; gbr; exact g4
  iapply g_lift g5 $$ [] HW
  · iintro HW K
    iapply w_deopt (i := i) (j := x 10) (f3 := 1) (rs1 := 12) (rs2 := 13) g5.r0 g5.r3
      (by rw [g5.r2]; bv_omega) hpm hj
      (by subst hy5; simp [updX, g4.r8]) (by subst hy5; simp [updX, g4.r0]) (by subst hy5; simp [updX, g4.r0])
      (by subst hy5; simp [updX, g4.r0]) (by omega) (by omega) (by omega)
      (by subst hy5; simp [updX]; rfl) rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y6 %g6 %e6 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : GbR x y7 k bop tgt := by subst hy7; gbr; exact g6
  iapply g_lift g7 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0x69063#32) g7.r0 g7.r3 (by rw [g7.r2]; bv_omega) hpm hj
      (by subst hy7; simp [updX, g6.r8]) (by subst hy7; simp [updX]; try rfl) (by subst hy7; simp [updX]; rfl)
      rfl (by simp [exec_put] at dl ⊢; omega) $$ Hc HR HΦ HW K
  iintro %y8 %g8 %e8 HW
  rw [show (exec (put 0x69063#32) i (exec (deoptIf 1 12 13) i (exec (put 0x6069b#32) i
    (exec (put 0x2b50633#32) i s).2).2).2).2 = mulS i s from rfl]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc
  sl_step Hc with HL
  all_goals try (rw [g8.r8]; done)
  all_goals try (rw [g8.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y9 hy9
  have g9 : GbR x y9 k bop tgt := by subst hy9; gbr; exact g8
  ispecialize HW $$ HL
  iapply g_lift g9 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0xb562b3#32) g9.r0 g9.r3 (by rw [g9.r2]; bv_omega) hpm hj
      (by subst hy9; simp [updX, g8.r8]) (by subst hy9; simp [updX]; try rfl) (by subst hy9; simp [updX]; rfl)
      rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y10 %g10 %e10 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y11 hy11
  have g11 : GbR x y11 k bop tgt := by subst hy11; gbr; exact g10
  obtain ⟨n1, hn1⟩ : ∃ n, (mulS i s).buf.length = n + 1 := ⟨_, (by omega : _ = ((mulS i s).buf.length - 1) + 1)⟩
  have y109 : y10 9 = BitVec.signExtend 64 (BitVec.ofNat 32 (mulS i s).buf.length) := by
    rw [e10 9 (by decide)]; subst hy9; simp [updX]
  iapply gb_dpatch (f := f) (r := 5) (at_ := (mulS i s).buf.length - 1) g11
    (by subst hy11; simp [updX, g10.r8]) (by subst hy11; simp [updX, g10.r0]) (by subst hy11; simp [updX, g10.r0])
    (by subst hy11; simp [updX, g10.r0])
    (by subst hy11; simp [updX]; rw [y109, hn1, sext_ofNat (by omega), addiw_m1 (by omega)]; simp)
    (by omega) (by simp [exec_put]; omega) hsp hpm hj hfp (by simp [exec_put, hm.2.2]; exact hk) hn
    (by simp [exec_put]; omega) $$ Hc HR HΦ Hnl HW Fr K

set_option maxHeartbeats 8000000 in
/-- `40006210`: put the word in `a1`, then the overflow guard. -/
theorem gb_put_ovf {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} {w : W} (h : GbR x y k bop tgt)
    (h11 : (y 11).setWidth 32 = w)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 12 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (deoptIf 1 12 13) i (exec (put w) i s).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x388#64, y, f⟩) {{ Φ }} := by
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
  iapply gb_ovf (f := f) g2 hsp hpm hj hfp (by simp [exec_put]; exact hk) hn (by simp [exec_put]; omega)
    $$ Hc HR HΦ Hnl HW Fr K

omit G in
theorem put_len' (w : W) (i : JIn) (s : JS) :
    (exec (put w) i s).2.buf.length = s.buf.length + 1 ∧ (exec (put w) i s).2.stype = s.stype := by
  simp [exec_put]

/-- The state after `DIV`'s first part: guard `b ≠ 0`, `REM`, guard exact, forward branch. -/
def divS (i : JIn) (s : JS) : JS :=
  (exec (put 0x51063#32) i (exec (deoptIf 1 12 0) i (exec (put 0x2b56633#32) i
    (exec (deoptIf 0 11 0) i s).2).2).2).2

/-- `DIV` after the `-0` guard and patch. -/
def divP (i : JIn) (s : JS) : JS :=
  (exec (patchTo ((divS i s).buf.length - 1) (exec (deoptIf 4 11 0) i (divS i s)).2.buf.length) i
    (exec (deoptIf 4 11 0) i (divS i s)).2).2

set_option maxHeartbeats 8000000 in
/-- `40006430` (`DIV`). -/
theorem gb_div {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 22 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
        (exec (deoptIf 1 12 13) i (exec (put 0x6069b#32) i
          (exec (put 0x2b54633#32) i (divP i s)).2).2).2).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x5a8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  have d1 := deoptIf_len 0 11 0 i s
  have d2 := deoptIf_len 1 12 0 i (exec (put 0x2b56633#32) i (exec (deoptIf 0 11 0) i s).2).2
  have hm : (divS i s).buf.length ≤ s.buf.length + 4 ∧ 0 < (divS i s).buf.length ∧
      (divS i s).stype = s.stype := by
    unfold divS
    have p1 := put_len' 0x2b56633#32 i (exec (deoptIf 0 11 0) i s).2
    have p2 := put_len' 0x51063#32 i (exec (deoptIf 1 12 0) i
      (exec (put 0x2b56633#32) i (exec (deoptIf 0 11 0) i s).2).2).2
    rw [p2.1, p2.2, d2.2, p1.2, d1.2]; have := d1.1; have := d2.1; have := p1.1; exact ⟨by omega, by omega, rfl⟩
  have d3 := deoptIf_len 4 11 0 i (divS i s)
  have hp : (divP i s).buf.length ≤ s.buf.length + 5 ∧ (divP i s).stype = s.stype := by
    unfold divP; rw [patchTo_len, patchTo_stype, d3.2, hm.2.2]; have := d3.1; have := hm.1; exact ⟨by omega, rfl⟩
  -- deopt_if(BEQ, a1, zero)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift g1 $$ [] HW
  · iintro HW K
    iapply w_deopt (i := i) (s := s) (j := x 10) (f3 := 0) (rs1 := 11) (rs2 := 0) g1.r0 g1.r3
      (by rw [g1.r2]; bv_omega) hpm hj
      (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX, h.r0]) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simp [updX, h.r0]) (by omega) (by omega) (by omega)
      (by subst hy1; simp [updX]; rfl) rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  -- REM a2, a0, a1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
  iapply g_lift g3 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0x2b56633#32) g3.r0 g3.r3 (by rw [g3.r2]; bv_omega) hpm hj
      (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX]; try rfl) (by subst hy3; simp [updX]; rfl)
      rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y4 %g4 %e4 HW
  -- deopt_if(BNE, a2, zero)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : GbR x y5 k bop tgt := by subst hy5; gbr; exact g4
  iapply g_lift g5 $$ [] HW
  · iintro HW K
    iapply w_deopt (i := i) (j := x 10) (f3 := 1) (rs1 := 12) (rs2 := 0) g5.r0 g5.r3
      (by rw [g5.r2]; bv_omega) hpm hj
      (by subst hy5; simp [updX, g4.r8]) (by subst hy5; simp [updX, g4.r0]) (by subst hy5; simp [updX, g4.r0])
      (by subst hy5; simp [updX, g4.r0]) (by omega) (by omega) (by omega)
      (by subst hy5; simp [updX]; rfl) rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y6 %g6 %e6 HW
  -- bne a0, zero (forward)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : GbR x y7 k bop tgt := by subst hy7; gbr; exact g6
  iapply g_lift g7 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0x51063#32) g7.r0 g7.r3 (by rw [g7.r2]; bv_omega) hpm hj
      (by subst hy7; simp [updX, g6.r8]) (by subst hy7; simp [updX]; try rfl) (by subst hy7; simp [updX]; rfl)
      rfl (by simp [exec_put] at d2 ⊢; omega) $$ Hc HR HΦ HW K
  iintro %y8 %g8 %e8 HW
  rw [show (exec (put 0x51063#32) i (exec (deoptIf 1 12 0) i (exec (put 0x2b56633#32) i
    (exec (deoptIf 0 11 0) i s).2).2).2).2 = divS i s from rfl]
  -- s1 = len; deopt_if(BLT, a1, zero)
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc
  sl_step Hc with HL
  all_goals try (rw [g8.r8]; done)
  all_goals try (rw [g8.r8]; bv_omega)
  ispecialize HW $$ HL
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y9 hy9
  have g9 : GbR x y9 k bop tgt := by subst hy9; gbr; exact g8
  iapply g_lift g9 $$ [] HW
  · iintro HW K
    iapply w_deopt (i := i) (j := x 10) (f3 := 4) (rs1 := 11) (rs2 := 0) g9.r0 g9.r3
      (by rw [g9.r2]; bv_omega) hpm hj
      (by subst hy9; simp [updX, g8.r8]) (by subst hy9; simp [updX, g8.r0]) (by subst hy9; simp [updX, g8.r0])
      (by subst hy9; simp [updX, g8.r0]) (by omega) (by omega) (by omega)
      (by subst hy9; simp [updX]; rfl) rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y10 %g10 %e10 HW
  have y109 : y10 9 = BitVec.signExtend 64 (BitVec.ofNat 32 (divS i s).buf.length) := by
    rw [e10 9 (by decide)]; subst hy9; simp [updX]
  -- patch_to(s1 - 1, len)
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try (rw [g10.r8]; done)
  all_goals try (rw [g10.r8]; bv_omega)
  ispecialize HW $$ HL
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y11 hy11
  have g11 : GbR x y11 k bop tgt := by subst hy11; gbr; exact g10
  obtain ⟨n1, hn1⟩ : ∃ n, (divS i s).buf.length = n + 1 := ⟨_, (by omega : _ = ((divS i s).buf.length - 1) + 1)⟩
  have dg : (divS i s).buf.length ≤ (exec (deoptIf 4 11 0) i (divS i s)).2.buf.length := by
    rw [exec_deoptIf']; unfold deoptRes; split <;> simp
  iapply g_lift g11 $$ [] HW
  · iintro HW K
    iapply w_patch (i := i) (j := x 10) (at_ := (divS i s).buf.length - 1)
      (t := (exec (deoptIf 4 11 0) i (divS i s)).2.buf.length) g11.r0 hj
      (by subst hy11; simp [updX, g10.r8])
      (by subst hy11; simp [updX]; rw [y109, hn1, sext_ofNat (by omega), addiw_m1 (by omega)]; simp)
      (by subst hy11; simp [updX]; rw [sext_ofNat (by omega)])
      (by omega) (by omega) (by subst hy11; simp [updX]; rfl) rfl $$ Hc HW K
  iintro %y12 %g12 %e12 HW
  rw [show (exec (patchTo ((divS i s).buf.length - 1) (exec (deoptIf 4 11 0) i (divS i s)).2.buf.length) i
    (exec (deoptIf 4 11 0) i (divS i s)).2).2 = divP i s from rfl]
  -- DIV a2, a0, a1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y13 hy13
  have g13 : GbR x y13 k bop tgt := by subst hy13; gbr; exact g12
  iapply g_lift g13 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (j := x 10) (w := 0x2b54633#32) g13.r0 g13.r3 (by rw [g13.r2]; bv_omega) hpm hj
      (by subst hy13; simp [updX, g12.r8]) (by subst hy13; simp [updX]; try rfl) (by subst hy13; simp [updX]; rfl)
      rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y14 %g14 %e14 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y15 hy15
  have g15 : GbR x y15 k bop tgt := by subst hy15; gbr; exact g14
  iapply gb_put_ovf (f := f) (w := 0x6069b#32) g15 (by subst hy15; simp [updX]; try rfl) hsp hpm hj hfp
    (by simp [exec_put, hp.2]; exact hk) hn (by simp [exec_put]; omega) $$ Hc HR HΦ Hnl HW Fr K

end JuicySteak.Jit
