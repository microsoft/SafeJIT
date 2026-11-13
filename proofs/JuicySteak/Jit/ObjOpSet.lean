import JuicySteak.Jit.ObjOpBin
import JuicySteak.Jit.GuardBin

/-! `gen_obj_op`'s `SET_PROP` path. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

theorem gbW_ty {os : OS} {j fp : Addr} {dq : DFrac} {sp : Addr} {s : JS} (k : Nat) (hk : k < s.stype.length) :
    gbW os j fp dq sp s ⊢ ∃ ps : Addr, ⌜s.stype.getD k 0 < 256⌝ ∗ ptsN (j + 320#64) (.own 1) rwPerm 8 ps ∗
      (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (s.stype.getD k 0)⟩ ∗
      (ptsN (j + 320#64) (.own 1) rwPerm 8 ps -∗
        (ps + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (s.stype.getD k 0)⟩ -∗ gbW os j fp dq sp s) := by
  unfold gbW jCore
  iintro ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %h, Hps, Hb, Hcl⟩ := ty_read j k hk $$ HT
  iexists ps
  isplitr; · ipureintro; exact h
  iframe Hps; iframe Hb
  iintro Hps Hb
  ihave HT := Hcl $$ Hps Hb
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn

omit G in
theorem sub2_val (k : Nat) (h : k + 2 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k + 2) + 18446744073709551614#64)) =
      BitVec.ofNat 64 k := by
  have e : ∀ b : BitVec 64, BitVec.extractLsb' 0 32 (b + 18446744073709551614#64) =
      BitVec.extractLsb' 0 32 b - 2 := by intro b; bv_decide
  rw [e, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k + 2)) - 2 = BitVec.ofNat 32 k by
    apply BitVec.eq_of_toNat_eq; simp; omega]
  exact sext_ofNat (by omg)

set_option maxHeartbeats 16000000 in
/-- `40006964`: `SET_PROP`. -/
theorem oo_set {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp cp : Addr} {dq : DFrac} {pc k : Nat}
    (g : OoR x y [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 (k + 1)), (22, BitVec.ofNat 64 (k + 1)),
      (18, x 18)])
    (h10 : y 10 = x 10) (h12 : y 12 = BitVec.ofNat 64 (k + 2))
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hk : k + 1 < s.stype.length) (hn : i.fc.nlocals + k + 1 < 2 ^ 20) (hl : s.buf.length + 80 < 2 ^ 28)
    (hpc : pc + 2 < 2 ^ 31) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      □ ptsN (fp + 32#64) .discard rwPerm 8 cp -∗ □ ptsN (fp + 120#64) .discard rwPerm 8 i.ics -∗
      □ (cp + BitVec.ofNat 64 (pc + 1)) ↦ₘ{.discard} ⟨rwPerm, i.fc.code.getD (pc + 1) 0⟩ -∗
      □ (cp + BitVec.ofNat 64 (pc + 2)) ↦ₘ{.discard} ⟨rwPerm, i.fc.code.getD (pc + 2) 0⟩ -∗
      ooW x os fp dq s -∗ slots (x 2 - 464) 2 -∗ slots (x 2 - 80) 2 -∗
      ptsN (x 2 - 64) (.own 1) rwPerm 8 (x 22) -∗ ptsN (x 2 - 56) (.own 1) rwPerm 8 (x 21) -∗
      ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗ ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗
      slots (x 2 - 32) 1 -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      gbK x f os fp dq (exec (genSetProp pc ((k + 2 : Nat) : Int)) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_obj_op+0x54#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl #Hcp #Hics #Hb1 #Hb2 HW H2 Hm F22 F21 F20 F19 S2 F9 F8 F1 K
  rw [exec_genSetProp]; simp only []
  rw [show ((k + 2 : Nat) : Int) - 2 = (k : Int) by omega, show ((k + 2 : Nat) : Int) - 1 = ((k + 1 : Nat) : Int) by omega,
    Int.toNat_natCast, show A0 = 10 from rfl, show A1 = 11 from rfl, show A2 = 12 from rfl]
  have hv : OoV [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 (k + 1)), (22, BitVec.ofNat 64 (k + 1)),
      (18, x 18)] := by simp [OoV, callerSaved]
  ihave ⟨%ps, %ht, Hps, Hb, HWc⟩ := gbW_ty (k + 1) hk $$ HW
  ihave ⟨⟨%v2, P2⟩, -⟩ := slots_succ.1 $$ S2
  sl_step Hc with Hps
  all_goals try first | (rw [h10]; done) | (rw [h10]; bv_omega)
  sl_step Hc
  sl_step Hc with P2
  all_goals try first | exact g.r2 | (rw [g.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have e22 : y 22 = BitVec.ofNat 64 (k + 1) := g.vs (22, BitVec.ofNat 64 (k + 1)) (by simp)
  sl_step Hc with Hb
  all_goals try (rw [e22]; done)
  sl_step Hc
  sl_regs y1 hy1
  rw [h12, sub2_val k (by omg)] at hy1
  ispecialize HWc $$ Hps Hb
  have g1 : OoR x y1 [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (k + 1)),
      (18, x 18), (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0)))] := by subst hy1; oor g
  have hv1 : OoV [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (k + 1)),
      (18, x 18), (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0)))] := by simp [OoV, callerSaved]
  iapply w_oldst (i := i) (rd := 10) (k := k) g1 hv1 hsp hpm hj hfp
    (by subst hy1; simp [updX, h10]) (by subst hy1; simp [updX, g.r0])
    (by subst hy1; simp [updX]) (by decide) (by omg)
    (by subst hy1; simp [updX]; rfl) rfl (by omg) $$ Hc HR HΦ Hnl HWc
  iintro %y2 %g2 HW
  ihave ⟨Hfn, HWc⟩ := gbW_fn $$ HW
  sl_step Hc with Hfn
  all_goals try first | exact g2.r8 | (rw [g2.r8]; done) | (rw [g2.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hcp
  sl_step Hc with Hics
  sl_step Hc
  sl_step Hc
  have e9 : y2 9 = BitVec.ofNat 64 (pc + 1) := g2.vs (9, BitVec.ofNat 64 (pc + 1)) (by simp)
  sl_step Hc with Hb2
  all_goals try (rw [e9]; bv_omega)
  sl_step Hc with Hb1
  all_goals try (rw [e9]; bv_omega)
  iterate 7 sl_step Hc
  sl_regs y3 hy3
  have e12 : y3 12 = i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1)) := by
    have := ic_bv i.ics i.fc (pc + 1); simp only [show pc + 1 + 1 = pc + 2 from rfl] at this
    rw [← this]; subst hy3; simp [updX]
  rw [show icAddr i pc = (y3 12).toInt by rw [e12]; rfl]
  have l1 := ldst_len (i := i) 10 k (by decide) (by omg) s
  have e20 : y2 20 = BitVec.ofNat 64 k := g2.vs (20, BitVec.ofNat 64 k) (by simp)
  have hv3 : OoV [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (k + 1)),
      (18, x 18), (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0))), (19, BitVec.ofNat 64 k)] := by
    simp [OoV, callerSaved]
  rw [e20] at hy3
  iapply w_oli (i := i) (s := (exec (loadStack 10 (k : Int)) i s).2) (rd := 11) (by subst hy3; oor g2) hv3 hsp hpm hj
    (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX, g2.r0]) (by decide)
    (by subst hy3; simp [updX]; rfl) rfl (by omg) $$ Hc HR HΦ H2 [HWc Hfn]
  · iapply HWc $$ Hfn
  iintro %y4 %g4 H2 HW
  iterate 4 sl_step Hc
  sl_regs y5 hy5
  have l2 := li_len (i := i) 11 (by decide) (y3 12) (exec (loadStack 10 (k : Int)) i s).2
  iapply w_oldst (i := i) (rd := 12) (k := k + 1) (s := (exec (LI 11 (y3 12).toInt) i (exec (loadStack 10 (k : Int)) i s).2).2)
    (by subst hy5; oor g4) hv3 hsp hpm hj hfp
    (by subst hy5; simp [updX, g4.r8]) (by subst hy5; simp [updX, g4.r0])
    (by subst hy5; simp [updX]; exact g4.vs (22, BitVec.ofNat 64 (k + 1)) (by simp)) (by decide) (by omg)
    (by subst hy5; simp [updX]; rfl) rfl (by omg) $$ Hc HR HΦ Hnl HW
  iintro %y6 %g6 HW
  ihave ⟨M0, M1, M2, M3⟩ := miss_open (b := x 2 - 76) (c := x 2 - 72) (e := x 2 - 68) (by bv_omega) (by bv_omega)
    (by bv_omega) $$ Hm
  iterate 3 sl_step Hc
  sl_regs y7 hy7
  have l3 := ldst_len (i := i) 12 (k + 1) (by decide) (by omg)
    (exec (LI 11 (y3 12).toInt) i (exec (loadStack 10 (k : Int)) i s).2).2
  iapply w_oicc (s := (exec (loadStack 12 ((k + 1 : Nat) : Int)) i
      (exec (LI 11 (y3 12).toInt) i (exec (loadStack 10 (k : Int)) i s).2).2).2)
    (by subst hy7; oor g6) hv3 hsp hpm hj (by subst hy7; simp [updX, g6.r8])
    (by subst hy7; simp [updX, g6.r2]) (by subst hy7; simp [updX]; rfl) rfl (by omg) $$ Hc HR HΦ HW M0 M1 M2
  iintro %y8 %⟨g8, y810⟩ HW M0 M1 M2
  have lS2 : (exec (loadStack 12 ((k + 1 : Nat) : Int)) i
      (exec (LI 11 (y3 12).toInt) i (exec (loadStack 10 (k : Int)) i s).2).2).2.buf.length + 60 < 2 ^ 28 := by
    omega
  have t2 : (exec (loadStack 12 ((k + 1 : Nat) : Int)) i
      (exec (LI 11 (y3 12).toInt) i (exec (loadStack 10 (k : Int)) i s).2).2).2.stype = s.stype := by
    rw [ldst_st _ _ (by decide) (by omg), li_st _ (by decide), ldst_st _ _ (by decide) (by omg)]
  clear l1 l2 l3
  generalize (exec (loadStack 12 ((k + 1 : Nat) : Int)) i
      (exec (LI 11 (y3 12).toInt) i (exec (loadStack 10 (k : Int)) i s).2).2).2 = S2 at *
  generalize eL : S2.buf.length = L at *
  generalize eS3 : ({ S2 with buf := S2.buf ++ icW } : JS) = S3 at *
  have l3 : S3.buf.length = L + 11 := by rw [← eS3, ← eL]; simp [icW]
  have hv4 : OoV [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (k + 1)), (18, 3#64),
      (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0))), (19, BitVec.ofNat 64 k)] := by
    simp [OoV, callerSaved]
  iterate 5 sl_step Hc
  sl_regs y9 hy9
  simp only [y810] at hy9
  have g9 : OoR x y9 [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (k + 1)), (18, 3#64),
      (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0))), (19, BitVec.ofNat 64 k)] := by
    subst hy9; oor g8
  iapply w_oput (i := i) (s := S3) (w := 0x145e683#32) g9 hv4 hsp hpm hj (by subst hy9; simp [updX, g8.r8])
    (by subst hy9; sl_simp) (by subst hy9; simp [updX]; rfl) rfl (by omg) $$ Hc HR HΦ HW
  iintro %y10 %g10 HW
  generalize eS4 : (exec (put 0x145e683#32) i S3).2 = S4 at *
  have l4 : S4.buf.length = L + 12 := by rw [← eS4]; simp [l3]
  iterate 4 sl_step Hc
  sl_regs y11 hy11
  iapply w_oput (i := i) (s := S4) (w := 0x102b303#32) (by subst hy11; oor g10) hv4 hsp hpm hj
    (by subst hy11; simp [updX, g10.r8]) (by subst hy11; sl_simp) (by subst hy11; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y12 %g12 HW
  generalize eS5 : (exec (put 0x102b303#32) i S4).2 = S5 at *
  have l5 : S5.buf.length = L + 13 := by rw [← eS5]; simp [l4]
  iterate 4 sl_step Hc
  sl_regs y13 hy13
  iapply w_oput (i := i) (s := S5) (w := 0x369693#32) (by subst hy13; oor g12) hv4 hsp hpm hj
    (by subst hy13; simp [updX, g12.r8]) (by subst hy13; sl_simp) (by subst hy13; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y14 %g14 HW
  generalize eS6 : (exec (put 0x369693#32) i S5).2 = S6 at *
  have l6 : S6.buf.length = L + 14 := by rw [← eS6]; simp [l5]
  iterate 4 sl_step Hc
  sl_regs y15 hy15
  iapply w_oput (i := i) (s := S6) (w := 0xd30333#32) (by subst hy15; oor g14) hv4 hsp hpm hj
    (by subst hy15; simp [updX, g14.r8]) (by subst hy15; sl_simp) (by subst hy15; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y16 %g16 HW
  generalize eS7 : (exec (put 0xd30333#32) i S6).2 = S7 at *
  have l7 : S7.buf.length = L + 15 := by rw [← eS7]; simp [l6]
  iterate 4 sl_step Hc
  sl_regs y17 hy17
  iapply w_oput (i := i) (s := S7) (w := 0xc33023#32) (by subst hy17; oor g16) hv4 hsp hpm hj
    (by subst hy17; simp [updX, g16.r8]) (by subst hy17; sl_simp) (by subst hy17; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y18 %g18 HW
  generalize eS8 : (exec (put 0xc33023#32) i S7).2 = S8 at *
  have l8 : S8.buf.length = L + 16 := by rw [← eS8]; simp [l7]
  iterate 4 sl_step Hc
  sl_regs y19 hy19
  iapply w_oput (i := i) (s := S8) (w := 0x85b683#32) (by subst hy19; oor g18) hv4 hsp hpm hj
    (by subst hy19; simp [updX, g18.r8]) (by subst hy19; sl_simp) (by subst hy19; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y20 %g20 HW
  generalize eS9 : (exec (put 0x85b683#32) i S8).2 = S9 at *
  have l9 : S9.buf.length = L + 17 := by rw [← eS9]; simp [l8]
  iterate 4 sl_step Hc
  sl_regs y21 hy21
  iapply w_oput (i := i) (s := S9) (w := 0x68063#32) (by subst hy21; oor g20) hv4 hsp hpm hj
    (by subst hy21; simp [updX, g20.r8]) (by subst hy21; sl_simp) (by subst hy21; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y22 %g22 HW
  generalize eS10 : (exec (put 0x68063#32) i S9).2 = S10 at *
  have l10 : S10.buf.length = L + 18 := by rw [← eS10]; simp [l9]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc
  sl_step Hc with HL
  all_goals try first | exact g22.r8 | (rw [g22.r8]; done) | (rw [g22.r8]; bv_omega)
  iterate 3 sl_step Hc
  sl_regs y23 hy23
  rw [l10] at hy23
  ispecialize HW $$ HL
  have hv5 : OoV [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (k + 1)), (18, 3#64),
      (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0))), (19, BitVec.ofNat 64 k),
      (9, BitVec.signExtend 64 (BitVec.ofNat 32 (L + 18)))] := by simp [OoV, callerSaved]
  have g23 : OoR x y23 [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (k + 1)), (18, 3#64),
      (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0))), (19, BitVec.ofNat 64 k),
      (9, BitVec.signExtend 64 (BitVec.ofNat 32 (L + 18)))] := by subst hy23; oor g22
  iapply w_oput (i := i) (s := S10) (w := 0xd2b423#32) g23 hv5 hsp hpm hj
    (by subst hy23; simp [updX, g22.r8]) (by subst hy23; sl_simp) (by subst hy23; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y24 %g24 HW
  generalize eS11 : (exec (put 0xd2b423#32) i S10).2 = S11 at *
  have l11 : S11.buf.length = L + 19 := by rw [← eS11]; simp [l10]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try first | exact g24.r8 | (rw [g24.r8]; done) | (rw [g24.r8]; bv_omega)
  iterate 4 sl_step Hc
  sl_regs y25 hy25
  rw [g24.vs (9, BitVec.signExtend 64 (BitVec.ofNat 32 (L + 18))) (by simp), m2_val (L + 18) (by omg) (by omg),
    l11] at hy25
  ispecialize HW $$ HL
  iapply w_opatch (i := i) (s := S11) (at_ := L + 17) (t := L + 19) (by subst hy25; oor g24) hv4 hj
    (by subst hy25; simp [updX, g24.r8]) (by subst hy25; simp [updX])
    (by subst hy25; simp [updX]; exact sext_ofNat (by omg)) (by omg) (by omg)
    (by subst hy25; simp [updX]; rfl) rfl $$ Hc HW
  iintro %y26 %g26 HW
  generalize eS12 : (exec (patchTo (L + 17) (L + 19)) i S11).2 = S12 at *
  have l12 : S12.buf.length = L + 19 := by rw [← eS12]; simp [l11]
  iterate 4 sl_step Hc
  sl_regs y27 hy27
  iapply w_oput (i := i) (s := S12) (w := 0x60513#32) (by subst hy27; oor g26) hv4 hsp hpm hj
    (by subst hy27; simp [updX, g26.r8]) (by subst hy27; sl_simp) (by subst hy27; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y28 %g28 HW
  generalize eS13 : (exec (put 0x60513#32) i S12).2 = S13 at *
  have l13 : S13.buf.length = L + 20 := by rw [← eS13]; simp [l12]
  iterate 3 sl_step Hc
  sl_regs y29 hy29
  iapply w_oput (i := i) (s := S13) (w := 111#32) (by subst hy29; oor g28) hv4 hsp hpm hj
    (by subst hy29; simp [updX, g28.r8]) (by subst hy29; simp [updX, g28.r0]) (by subst hy29; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y30 %g30 HW
  generalize eS14 : (exec (put 111#32) i S13).2 = S14 at *
  have l14 : S14.buf.length = L + 21 := by rw [← eS14]; simp [l13]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try first | exact g30.r8 | (rw [g30.r8]; done) | (rw [g30.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  rw [g30.r0, g30.vs (18, 3#64) (by simp), m2_val S14.buf.length (by omg) (by omg), l14]
  simp only [show (0 : BitVec 64).slt 3#64 = true by decide, Bool.not_true, Bool.false_eq_true, if_false]
  sl_step Hc
  sl_step Hc with M0
  all_goals try first | exact g30.r2 | (rw [g30.r2]; bv_omega)
  iterate 5 sl_step Hc
  sl_regs y31 hy31
  rw [g30.vs (18, 3#64) (by simp), g30.r2, show x 2 - 80 + 3#64 <<< 2#6 = x 2 - 68 by bv_decide,
    show x 2 - 80 + 4#64 = x 2 - 76 by bv_omega, show L + 21 - 1 = L + 20 by omega] at hy31
  have hv6 : OoV [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (L + 20)), (18, x 2 - 68),
      (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0))), (19, BitVec.ofNat 64 k),
      (9, x 2 - 76)] := by simp [OoV, callerSaved]
  ispecialize HW $$ HL
  iapply w_opatch (i := i) (s := S14) (at_ := L + 2) (t := L + 21) (by subst hy31; oor g30) hv6 hj
    (by subst hy31; simp [updX, g30.r8]) (by subst hy31; simp [updX]; exact sext_ofNat (by omg))
    (by subst hy31; simp [updX]; exact sext_ofNat (by omg)) (by omg) (by omg)
    (by subst hy31; simp [updX]; rfl) rfl $$ Hc HW
  iintro %y32 %g32 HW
  generalize eS15 : (exec (patchTo (L + 2) (L + 21)) i S14).2 = S15 at *
  have l15 : S15.buf.length = L + 21 := by rw [← eS15]; simp [l14]
  sl_step Hc
  rw [g32.vs (9, x 2 - 76) (by simp), g32.vs (18, x 2 - 68) (by simp), if_neg (by bv_omega)]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with M1
  all_goals try first | exact g32.vs (9, x 2 - 76) (by simp) | (rw [g32.vs (9, x 2 - 76) (by simp)]; bv_omega)
  sl_step Hc with HL
  all_goals try first | exact g32.r8 | (rw [g32.r8]; done) | (rw [g32.r8]; bv_omega)
  iterate 3 sl_step Hc
  sl_regs y33 hy33
  rw [g32.vs (9, x 2 - 76) (by simp), show x 2 - 76 + 4#64 = x 2 - 72 by bv_omega, l15] at hy33
  ispecialize HW $$ HL
  iapply w_opatch (i := i) (s := S15) (at_ := L + 7) (t := L + 21)
    (vs := [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (L + 20)), (18, x 2 - 68),
      (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0))), (19, BitVec.ofNat 64 k), (9, x 2 - 72)])
    (by subst hy33; oor g32) (by simp [OoV, callerSaved]) hj
    (by subst hy33; simp [updX, g32.r8]) (by subst hy33; simp [updX]; exact sext_ofNat (by omg))
    (by subst hy33; simp [updX]; exact sext_ofNat (by omg)) (by omg) (by omg)
    (by subst hy33; simp [updX]; rfl) rfl $$ Hc HW
  iintro %y34 %g34 HW
  generalize eS16 : (exec (patchTo (L + 7) (L + 21)) i S15).2 = S16 at *
  have l16 : S16.buf.length = L + 21 := by rw [← eS16]; simp [l15]
  sl_step Hc
  rw [g34.vs (9, x 2 - 72) (by simp), g34.vs (18, x 2 - 68) (by simp), if_pos (by dsimp only; bv_omega)]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with M2
  all_goals try first | exact g34.vs (9, x 2 - 72) (by simp) | (rw [g34.vs (9, x 2 - 72) (by simp)]; bv_omega)
  sl_step Hc with HL
  all_goals try first | exact g34.r8 | (rw [g34.r8]; done) | (rw [g34.r8]; bv_omega)
  iterate 3 sl_step Hc
  sl_regs y35 hy35
  rw [g34.vs (9, x 2 - 72) (by simp), show x 2 - 72 + 4#64 = x 2 - 68 by bv_omega, l16] at hy35
  ispecialize HW $$ HL
  iapply w_opatch (i := i) (s := S16) (at_ := L + 10) (t := L + 21)
    (vs := [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (L + 20)), (18, x 2 - 68),
      (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0))), (19, BitVec.ofNat 64 k), (9, x 2 - 68)])
    (by subst hy35; oor g34) (by simp [OoV, callerSaved]) hj
    (by subst hy35; simp [updX, g34.r8]) (by subst hy35; simp [updX]; exact sext_ofNat (by omg))
    (by subst hy35; simp [updX]; exact sext_ofNat (by omg)) (by omg) (by omg)
    (by subst hy35; simp [updX]; rfl) rfl $$ Hc HW
  iintro %y36 %g36 HW
  generalize eS17 : (exec (patchTo (L + 10) (L + 21)) i S16).2 = S17 at *
  have l17 : S17.buf.length = L + 21 := by rw [← eS17]; simp [l16]
  sl_step Hc
  rw [g36.vs (9, x 2 - 68) (by simp), g36.vs (18, x 2 - 68) (by simp), if_neg (by simp)]
  have hv7 : OoV [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 (L + 20)), (18, x 2 - 68),
      (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0))), (19, BitVec.ofNat 64 k), (9, x 2 - 68)] := by
    simp [OoV, callerSaved]
  iterate 4 sl_step Hc
  sl_regs y37 hy37
  iapply w_oput (i := i) (s := S17) (w := 0x50b3283#32) (by subst hy37; oor g36) hv7 hsp hpm hj
    (by subst hy37; simp [updX, g36.r8]) (by subst hy37; sl_simp) (by subst hy37; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y38 %g38 HW
  generalize eS18 : (exec (put 0x50b3283#32) i S17).2 = S18 at *
  have l18 : S18.buf.length = L + 22 := by rw [← eS18]; simp [l17]
  iterate 4 sl_step Hc
  sl_regs y39 hy39
  iapply w_oput (i := i) (s := S18) (w := 0x280e7#32) (by subst hy39; oor g38) hv7 hsp hpm hj
    (by subst hy39; simp [updX, g38.r8]) (by subst hy39; sl_simp) (by subst hy39; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y40 %g40 HW
  generalize eS19 : (exec (put 0x280e7#32) i S18).2 = S19 at *
  have l19 : S19.buf.length = L + 23 := by rw [← eS19]; simp [l18]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try first | exact g40.r8 | (rw [g40.r8]; done) | (rw [g40.r8]; bv_omega)
  iterate 3 sl_step Hc
  sl_regs y41 hy41
  have e22 := g40.vs (22, BitVec.ofNat 64 (L + 20)) (by simp)
  ispecialize HW $$ HL
  iapply w_opatch (i := i) (s := S19) (at_ := L + 20) (t := L + 23) (by subst hy41; oor g40) hv7 hj
    (by subst hy41; simp [updX, g40.r8]) (by subst hy41; simp [updX, e22])
    (by subst hy41; simp [updX, l19]; exact sext_ofNat (by omg)) (by omg) (by omg)
    (by subst hy41; simp [updX]; rfl) rfl $$ Hc HW
  iintro %y42 %g42 HW
  generalize eS20 : (exec (patchTo (L + 20) (L + 23)) i S19).2 = S20 at *
  have l20 : S20.buf.length = L + 23 := by rw [← eS20]; simp [l19]
  have tS : S20.stype = s.stype := by
    simp only [← eS20, ← eS19, ← eS18, ← eS17, ← eS16, ← eS15, ← eS14, ← eS13, ← eS12, ← eS11, ← eS10, ← eS9, ← eS8,
      ← eS7, ← eS6, ← eS5, ← eS4, ← eS3, patchTo_stype, exec_put, t2]
  ihave ⟨Hfn, HWc⟩ := gbW_fn $$ HW
  sl_step Hc with Hfn
  all_goals try first | exact g42.r8 | (rw [g42.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try bv_omega
  iterate 4 sl_step Hc
  sl_regs y43 hy43
  have y13 : y43 13 = BitVec.ofInt 64 (((i.fc.nlocals : Int) + (k : Int)) * 8) := by
    subst hy43; sl_simp
    rw [g42.vs (19, BitVec.ofNat 64 k) (by simp), off_bv (by omg)]
  iapply w_osdx (i := i) (rd := 10) (base := 9) (by subst hy43; oor g42) hv7 hsp hpm hj
    (by subst hy43; simp [updX, g42.r8]) (by subst hy43; simp [updX, g42.r0])
    (by subst hy43; simp [updX, g42.r0]) y13 (by decide) (by decide) (by omg) (by omg)
    (by subst hy43; simp [updX]; rfl) rfl (s := S20) (by omg) $$ Hc HR HΦ [HWc Hfn]
  · iapply HWc $$ Hfn
  iintro %y44 %g44 HW
  rw [exec_SDX (show 10 < 32 by decide) (show 9 < 32 by decide) _ (by omg) (by omg)]
  unfold ooW gbW jCore
  icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps', %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (x 10) k (s.stype.getD (k + 1) 0)
    (by simp [tS]; omega) ht $$ HT
  have e20 : y44 20 = BitVec.ofNat 64 k := g44.vs (20, BitVec.ofNat 64 k) (by simp)
  sl_step Hc with Hps
  all_goals try first | exact g44.r8 | (rw [g44.r8]; done) | (rw [g44.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [e20]; rfl)
  sl_step Hc with Hpq
  all_goals try first | exact g44.r8 | (rw [g44.r8]; done) | (rw [g44.r8]; bv_omega)
  have z2 := g44.r2
  sl_step Hc with F1
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc with F8
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc
  sl_step Hc
  have hsh : y44 20 <<< 2#6 = BitVec.ofNat 64 (4 * k) := by
    rw [e20]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc with Hw4
  all_goals try (rw [hsh])
  sl_step Hc with F9
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc with P2
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc with F20
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc with F21
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc with F22
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc with F19
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have ey : Clobbers x z callerSaved := by
    intro j hj; subst hz
    by_cases a2 : j = 2; · subst a2; sl_simp; rw [z2]; bv_omega
    by_cases a1 : j = 1; · subst a1; simp [updX]
    by_cases a8 : j = 8; · subst a8; simp [updX]
    by_cases a9 : j = 9; · subst a9; simp [updX]
    by_cases a18 : j = 18; · subst a18; simp [updX]; exact g.vs (18, x 18) (by simp)
    by_cases a19 : j = 19; · subst a19; simp [updX]
    by_cases a20 : j = 20; · subst a20; simp [updX]
    by_cases a21 : j = 21; · subst a21; simp [updX]
    by_cases a22 : j = 22; · subst a22; simp [updX]
    have a14 : j ≠ 14 := by intro e; subst e; exact hj (by decide)
    have a15 : j ≠ 15 := by intro e; subst e; exact hj (by decide)
    simp only [updX, a1, a2, a8, a9, a18, a19, a20, a21, a22, a14, a15, false_and, if_false]
    exact g44.ro j hj (by simp [ooSaved]; omega)
  have hw : BitVec.extractLsb' 0 32 (y44 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g44.r0]; decide
  have hb : BitVec.extractLsb' 0 8 (y44 21) = BitVec.ofNat 8 (s.stype.getD (k + 1) 0) := by
    rw [g44.vs (21, BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 1) 0))) (by simp)]
    apply BitVec.eq_of_toNat_eq; simp
  rw [hw, hb]
  ihave HT := Hcl $$ Hps Hk Hpq Hw4
  rw [exec_storeStack (show 10 < 32 by decide) (k : Int) _ (by omg) (by omg)]
  unfold gbK
  iapply K $$ Hfn %z %ey [Hs H2 M0 M1 M2 M3 F22 F21 F20 F19 P2 F9 F8 F1] Hos HS He HA [HJ HF HG HT] HX
  · iapply oo_close; iframe H2
    isplitl [Hs]; · iapply slots_mv (by bv_omega) $$ Hs
    iapply (slots_split (a := x 2 - 80) (b := x 2 - 64) 2 8 (by bv_omega)).2
    isplitl [M0 M1 M2 M3]
    · iapply miss_close (b := x 2 - 76) (c := x 2 - 72) (e := x 2 - 68) (by bv_omega) (by bv_omega) (by bv_omega)
      isplitl [M0]; · iexists _; iexact M0
      isplitl [M1]; · iexists _; iexact M1
      isplitl [M2]; · iexists _; iexact M2
      iexact M3
    iapply slots_succ.2; isplitl [F22]; · iexists _; iexact F22
    iapply slots_succ.2; isplitl [F21]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F21
    iapply slots_succ.2; isplitl [F20]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F20
    iapply slots_succ.2; isplitl [F19]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F19
    iapply slots_succ.2; isplitl [P2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ P2
    iapply slots_succ.2; isplitl [F9]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F9
    iapply slots_succ.2; isplitl [F8]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F8
    iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
    simp only [slots]; iempintro
  · unfold jCore; simp only [Int.toNat_natCast]; iframe HF HG HT
    rw [show S1 = 9 from rfl]; try rw [show A0 = 10 from rfl]
    iexact HJ

end JuicySteak.Jit
