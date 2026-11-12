import JuicySteak.Jit.GuardArrBin
import JuicySteak.Jit.JcUnopI

/-! `jit_compile`: the `GET_LENGTH` case. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem guardArray_fix (k : Nat) (i : JIn) (s : JS) : (exec (guardArray A0 k) i s).2.fix = s.fix := by
  rw [exec_guardArray']
  unfold gaFin gaT gaTagS gaM deoptRes refineRes
  repeat' split
  all_goals rfl

theorem guardArray_keep (k : Nat) (i : JIn) (s : JS) :
    (exec (guardArray A0 k) i s).2.pcMap = s.pcMap ∧ (exec (guardArray A0 k) i s).2.deoptExit = s.deoptExit ∧
    (exec (guardArray A0 k) i s).2.epilogue = s.epilogue ∧
    (exec (guardArray A0 k) i s).2.stype.length = s.stype.length ∧
    (exec (guardArray A0 k) i s).2.buf.length ≤ s.buf.length + 8 := by
  rw [exec_guardArray']
  unfold gaFin gaT gaTagS gaM deoptRes refineRes refineTy
  repeat' split
  all_goals simp
  all_goals omega

/-- The four instructions of `GET_LENGTH` after the array guard. -/
def glP (s : JS) : JS :=
  { s with buf := s.buf ++ [0x456683#32] ++ [0x2069693#32] ++ [0x206d693#32] ++ [0x126e6b3#32] }

theorem exec_glA (k : Nat) (i : JIn) (s : JS) :
    (exec (glA k) i s).2 = (exec (storeStack A3 (k : Int) AT_INT) i (glP (exec (guardArray A0 k) i s).2)).2 := by
  simp only [glA, glT, glB, boxInt, exec_bind, LWU, SLLI, SRLI, OR, glP]
  have e1 : encI AR_LEN A0 6 A3 3 = 0x456683#32 := by decide
  have e2 : encI 32 A3 1 A3 0x13 = 0x2069693#32 := by decide
  have e3 : encI 32 A3 5 A3 0x13 = 0x206d693#32 := by decide
  have e4 : encR 0 S2 A3 6 A3 0x33 = 0x126e6b3#32 := by decide
  rw [e1, e2, e3, e4]
  simp [exec_put]

theorem exec_glG (k : Nat) (i : JIn) (s : JS) :
    (exec (glG k) i s).2 =
      (exec (storeStack A0 (k : Int) AT_UNKNOWN) i { s with buf := s.buf ++ [0x28b3283#32] ++ [0x280e7#32] }).2 := by
  simp only [glG, callHelper, exec_bind, LD, JALR]
  have e2 : encI ((H_GET_LENGTH : Int) * 8) S6 3 T0 3 = 0x28b3283#32 := by decide
  have e3 : encI 0 T0 0 RA 103 = 164071#32 := by decide
  rw [e2, e3]
  simp [exec_put]

variable [G : JuicyGS]

set_option maxHeartbeats 8000000 in
/-- A call of `guard_array(j, k)` from the body. -/
theorem w_garr {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {k : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 k) (hk : k < s.stype.length)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 8 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (guardArray A0 k) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&guard_array#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  unfold gbW
  icases HW with ⟨Hs, Hos, HS, He, HA, HJ, HX, Hfn⟩
  ihave ⟨Hs1, Hs2⟩ := (slots_split (a := y 2 - 368) (b := y 2 - 320) 6 40 (by bv_omega)).1 $$ Hs
  iapply guard_array_bin y f os Φ pm i s k hy0 hy3 hsp hpm (by rw [h10]; exact hj) h11 hk hl
    $$ Hc HR HΦ [Hs2] Hos HS He HA [HJ]
  · iexact Hs2
  · rw [h10]; iexact HJ
  iintro %y' %hc Hs2 Hos HS He HA HJ
  rw [h1, hP]
  iapply K $$ %y' %hc
  rw [guardArray_fix, h10]
  iframe Hos HS He HA HJ HX Hfn
  iapply (slots_split (a := y 2 - 368) (b := y 2 - 320) 6 40 (by bv_omega)).2
  iframe Hs1 Hs2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `GET_LENGTH` (`400072e0`). -/
theorem jc_glen {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc k : Nat}
    (h : JcR x y S fp fi.codeP pc Sep.Op.GET_LENGTH (k + 1)) (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length) (hfz : fbAt i pc ≠ 0)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20) (hl : s.buf.length + 40 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc Sep.Op.GET_LENGTH (exec (genInsn pc Sep.Op.GET_LENGTH ((k + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xb8c#64, y, f⟩) {{ Φ }} := by
  have hn59 : i.fc.nlocals + k + 1 < 2 ^ 59 := by rw [hfc]; omega
  rw [exec_GL hfz, exec_genGetLength (k := k) (by push_cast; rfl) hn59, hfc]
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, #Hfbp, #Hcode, -⟩
  ihave ⟨#Hb0, -⟩ := bytesQ_read _ pc fi.codeP (by unfold Sep.FnCode.len at hpcl; omega) $$ Hcode
  unfold jcW; icases HW with ⟨HG, HXX⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have e24 : y1 24 = BitVec.ofNat 64 k := by
    subst hy1; simp [updX, h.r23]; exact addiw_m1 (by omega)
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (k := k)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, h.r2])
    (by subst hy1; simp [updX, h.r0]; try rfl) (by subst hy1; simp [updX, e24]; exact e24) (by decide)
    (by rw [hfc]; omega) (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [Hnl] [HG]
  · rw [hfc]; iexact Hnl
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2, loadStack_exec, hfc, exec_LDX (show 10 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega),
    show A0 = 10 from rfl]
  unfold gbW jCore jcX
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  icases HXX with ⟨H12, ⟨%w, Hsp⟩, HPM, HDE, HFB⟩
  ihave ⟨Hf0, Hfc⟩ := bytesQ_read fb pc fi.fbP hpfb $$ HFB
  sl_step Hc with HFP
  all_goals try (first | (rw [g2.r2]; done) | (rw [g2.r2]; rfl))
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hfbp
  all_goals try (simp [updX]; done)
  sl_step Hc with Hcp
  all_goals try (simp [updX]; done)
  sl_step Hc
  sl_regs y3 hy3
  have e10 : y3 10 = fi.codeP := by subst hy3; simp [updX]
  have e11 : y3 11 = fi.fbP := by subst hy3; simp [updX]
  have e12 : y3 12 = BitVec.ofNat 64 pc := by subst hy3; simp [updX]; exact g2.r25
  have SS := strategy_spec (x := y3) (f := f) (Φ := Φ) (dq1 := .discard) (dq2 := .own 1)
    (o := fi.fc.code.getD pc 0) (b := fb.getD pc 0) (i := i)
    (by subst hy3; simp [updX, g2.r0]) e12 (by rw [hfc]; rfl) (by unfold fbAt; rw [hfb])
  rw [e10, e11] at SS
  iapply SS $$ Hc Hb0 Hf0
  iintro - Hf0 %y4 %⟨hc4, hst⟩
  ihave HFB := Hfc $$ Hf0
  have ra : y3 1 &&& 18446744073709551614#64 = &jit_compile+0xbb8#64 := by subst hy3; simp [updX]
  rw [ra]
  have g4 : JcB x y4 S fp pc := by
    have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
    exact g3.clob hc4
  have q4 : y4 24 = BitVec.ofNat 64 k ∧ y4 23 = BitVec.ofNat 64 (4 * k) ∧
      y4 18 = BitVec.ofNat 64 (pc + opSize Op.GET_LENGTH) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hc4 _ (by decide)] <;> subst hy3 <;> simp [updX] <;>
      rw [hc2 _ (by decide)] <;> subst hy1 <;> simp [updX]
    · rw [h.r23]; exact addiw_m1 (by omega)
    · rw [h.r23, addiw_m1 (by omega)]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · exact h.r18
  have hsl := strategy_lt i pc
  sl_step Hc
  sl_step Hc
  sl_cases c
  · have hA : strategy i pc = S_ARRAY := by
      apply (bv8 hsl (by decide)).1; rw [← hst]; simp [g4.r0] at c; exact c
    rw [if_pos hA, exec_glA]
    have hB0 : (s.buf ++ ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8)).length ≤ s.buf.length + 4 := by
      have := liCode_short T6 (((fi.fc.nlocals : Int) + k) * 8) (by omega) (by omega)
      unfold ldxCode; split <;> simp at this ⊢ <;> omega
    generalize s.buf ++ ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8) = B0 at hB0 ⊢
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y5 hy5
    have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
    iapply w_garr (i := i) (s := { s with buf := B0 }) (j := S + 32#64) (fp := fp) (dq := .own 1) (k := k)
      g5.r0 g5.r3 (by rw [g5.r2]; exact hS) hpm (by bv_omega) (by subst hy5; simp [updX, g4.r2])
      (by subst hy5; simp [updX]; exact q4.1) (by simpa using hk) (by subst hy5; simp [updX]; try rfl) rfl
      (by simp; omega)
      $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP]
    · rw [g5.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
    iintro %y6 %hc6 HG
    have g6 := g5.clob hc6
    rw [g5.r2]
    have hkeep := guardArray_keep k i { s with buf := B0 }
    generalize (exec (guardArray A0 k) i { s with buf := B0 }).2 = s1 at hkeep ⊢
    simp only at hkeep
    obtain ⟨k1, k2, k3, k4, k5⟩ := hkeep
    unfold glP
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y7 hy7
    have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
    iapply w_put (i := i) (s := s1) (j := S + 32#64) (fp := fp) (dq := .own 1)
      (w := 0x456683#32)
      g7.r0 g7.r3 (by rw [g7.r2]; exact hS) hpm (by bv_omega) (by subst hy7; simp [updX, g6.r2])
      (by subst hy7; simp [updX]; try rfl) (by subst hy7; simp [updX]; try rfl) rfl (by simp; omega)
      $$ Hc HR HΦ [HG]
    · rw [g7.r2]; iexact HG
    iintro %y8 %hc8 HG
    have g8 := g7.clob hc8
    rw [g7.r2]
    simp only [exec_put]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y9 hy9
    have g9 : JcB x y9 S fp pc := by subst hy9; jcb; exact g8
    iapply w_put (i := i) (s := { s1 with buf := s1.buf ++ [0x456683#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
      (w := 0x2069693#32)
      g9.r0 g9.r3 (by rw [g9.r2]; exact hS) hpm (by bv_omega) (by subst hy9; simp [updX, g8.r2])
      (by subst hy9; simp [updX]; try rfl) (by subst hy9; simp [updX]; try rfl) rfl (by simp; omega)
      $$ Hc HR HΦ [HG]
    · rw [g9.r2]; iexact HG
    iintro %y10 %hc10 HG
    have g10 := g9.clob hc10
    rw [g9.r2]
    simp only [exec_put]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y11 hy11
    have g11 : JcB x y11 S fp pc := by subst hy11; jcb; exact g10
    iapply w_put (i := i) (s := { s1 with buf := s1.buf ++ [0x456683#32] ++ [0x2069693#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
      (w := 0x206d693#32)
      g11.r0 g11.r3 (by rw [g11.r2]; exact hS) hpm (by bv_omega) (by subst hy11; simp [updX, g10.r2])
      (by subst hy11; simp [updX]; try rfl) (by subst hy11; simp [updX]; try rfl) rfl (by simp; omega)
      $$ Hc HR HΦ [HG]
    · rw [g11.r2]; iexact HG
    iintro %y12 %hc12 HG
    have g12 := g11.clob hc12
    rw [g11.r2]
    simp only [exec_put]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y13 hy13
    have g13 : JcB x y13 S fp pc := by subst hy13; jcb; exact g12
    iapply w_put (i := i) (s := { s1 with buf := s1.buf ++ [0x456683#32] ++ [0x2069693#32] ++ [0x206d693#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
      (w := 0x126e6b3#32)
      g13.r0 g13.r3 (by rw [g13.r2]; exact hS) hpm (by bv_omega) (by subst hy13; simp [updX, g12.r2])
      (by subst hy13; simp [updX]; try rfl) (by subst hy13; simp [updX]; try rfl) rfl (by simp; omega)
      $$ Hc HR HΦ [HG]
    · rw [g13.r2]; iexact HG
    iintro %y14 %hc14 HG
    have g14 := g13.clob hc14
    rw [g13.r2]
    simp only [exec_put]
    have e24' : y14 24 = BitVec.ofNat 64 k ∧ y14 23 = BitVec.ofNat 64 (4 * k) ∧
        y14 18 = BitVec.ofNat 64 (pc + opSize Op.GET_LENGTH) := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [hc14 _ (by decide)] <;> subst hy13 <;> simp [updX] <;>
        rw [hc12 _ (by decide)] <;> subst hy11 <;> simp [updX] <;>
        rw [hc10 _ (by decide)] <;> subst hy9 <;> simp [updX] <;>
        rw [hc8 _ (by decide)] <;> subst hy7 <;> simp [updX] <;>
        rw [hc6 _ (by decide)] <;> subst hy5 <;> simp [updX]
      all_goals first | exact q4.1 | exact q4.2.1 | exact q4.2.2
    generalize hB1 : s1.buf ++ [0x456683#32] ++ [0x2069693#32] ++ [0x206d693#32] ++ [0x126e6b3#32] = B1
    have hB1l : B1.length ≤ s.buf.length + 16 := by rw [← hB1]; simp; omega
    unfold gbW jCore
    icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
    sl_step Hc with HFP
    all_goals try (rw [g14.r2]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hnl
    all_goals try (simp [updX]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y15 hy15
    have g15 : JcB x y15 S fp pc := by subst hy15; jcb; exact g14
    have y13 : y15 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
      have e := off_bv (show fi.fc.nlocals + k < 2 ^ 20 by omega); simp at e
      subst hy15; simp only [updX]; simp; rw [e24'.1]; exact e
    iapply w_sdx (i := i) (s := { s1 with buf := B1 })
      (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 13) (base := 9)
      g15.r0 g15.r3 (by rw [g15.r2]; exact hS) hpm (by bv_omega) (by subst hy15; simp [updX, g14.r2])
      (by subst hy15; simp [updX, g14.r0]) (by subst hy15; simp [updX, g14.r0]) y13 (by decide) (by decide)
      (by omega) (by omega) (by subst hy15; simp [updX]; rfl) rfl (by simp; omega)
      $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP]
    · rw [g15.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
    iintro %y16 %hc16 HG
    have g16 := g15.clob hc16
    have z24 : y16 24 = BitVec.ofNat 64 k := by
      rw [hc16 24 (by decide)]; subst hy15; simp [updX]; exact e24'.1
    have z23 : y16 23 = BitVec.ofNat 64 (4 * k) := by
      rw [hc16 23 (by decide)]; subst hy15; simp [updX]; exact e24'.2.1
    rw [exec_SDX (show 13 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
    rw [g15.r2]
    unfold gbW jCore
    icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
    ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) k AT_INT
      (by simp; omega) (by decide) $$ HT
    sl_step Hc with Hps
    all_goals try (rw [g16.r2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y17 hy17
    have v14 : BitVec.extractLsb' 0 8 (y17 14) = BitVec.ofNat 8 AT_INT := by
      subst hy17; simp [updX, g16.r0]; decide
    have g17 : JcB x y17 S fp pc := by subst hy17; jcb; exact g16
    have z23' : y17 23 = BitVec.ofNat 64 (4 * k) := by subst hy17; simp [updX, z23]
    sl_step Hc with Hk
    all_goals try (subst hy17; simp [updX, z24]; done)
    sl_step Hc with Hpq
    all_goals try (rw [g17.r2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hw4
    all_goals try (rw [z23'])
    sl_regs z hz
    have gz : JcB x z S fp pc := by subst hz; jcb; exact g17
    have hw : BitVec.extractLsb' 0 32 (y17 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
      rw [g17.r0]; decide
    rw [hw]
    ihave HT := Hcl $$ Hps [Hk] Hpq Hw4
    · rw [← v14]; iexact Hk
    have z18 : z 18 = BitVec.ofNat 64 (pc + opSize Op.GET_LENGTH) := by
      subst hz; simp [updX]; subst hy17; simp [updX]; rw [hc16 18 (by decide)]; subst hy15; simp [updX]
      exact e24'.2.2
    have eS := exec_storeStack (show A3 < 32 by decide) (k : Int) AT_INT (i := i)
      (s := { s1 with buf := B1 }) (by rw [hfc]; omega) (by rw [hfc]; omega)
    rw [hfc] at eS
    rw [eS]
    simp only [Int.toNat_natCast]
    iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fi.fbP) (fb := fb)
      (s := { s1 with
        buf := B1 ++ sdxCode A3 S1 (((fi.fc.nlocals : Int) + k) * 8)
        stype := s1.stype.set k AT_INT, ssrc := s1.ssrc.set k (-1) })
      (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX HFP H12 Hsp HPM HDE HFB]
    · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX HFP HJ]
      · iframe Hs Hos HS He HA HF HG HT HX HFP; rw [show A3 = 13 from rfl, show S1 = 9 from rfl]; iexact HJ
      · unfold jcX; simp only; rw [k1, k2, k3]; iframe H12 HPM HDE HFB; iexists w; iexact Hsp
    iintro %y' %hy' HW
    iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW
  have n : strategy i pc ≠ S_ARRAY := by
    intro h1; apply c; rw [hst, h1, g4.r0]; rfl
  rw [if_neg n, exec_glG]
  have hB0 : (s.buf ++ ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8)).length ≤ s.buf.length + 4 := by
    have := liCode_short T6 (((fi.fc.nlocals : Int) + k) * 8) (by omega) (by omega)
    unfold ldxCode; split <;> simp at this ⊢ <;> omega
  generalize s.buf ++ ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8) = B0 at hB0 ⊢
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
  iapply w_put (i := i) (s := { s with buf := B0 }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x28b3283#32)
    g5.r0 g5.r3 (by rw [g5.r2]; exact hS) hpm (by bv_omega) (by subst hy5; simp [updX, g4.r2])
    (by subst hy5; simp [updX]; try rfl) (by subst hy5; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP]
  · rw [g5.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
  iintro %y6 %hc6 HG
  have g6 := g5.clob hc6
  rw [g5.r2]
  simp only [exec_put]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
  iapply w_put (i := i) (s := { s with buf := B0 ++ [0x28b3283#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x280e7#32)
    g7.r0 g7.r3 (by rw [g7.r2]; exact hS) hpm (by bv_omega) (by subst hy7; simp [updX, g6.r2])
    (by subst hy7; simp [updX]; try rfl) (by subst hy7; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g7.r2]; iexact HG
  iintro %y8 %hc8 HG
  have g8 := g7.clob hc8
  rw [g7.r2]
  simp only [exec_put]
  have e24' : y8 24 = BitVec.ofNat 64 k ∧ y8 23 = BitVec.ofNat 64 (4 * k) ∧
      y8 18 = BitVec.ofNat 64 (pc + opSize Op.GET_LENGTH) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hc8 _ (by decide)] <;> subst hy7 <;> simp [updX] <;>
      rw [hc6 _ (by decide)] <;> subst hy5 <;> simp [updX]
    all_goals first | exact q4.1 | exact q4.2.1 | exact q4.2.2
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  sl_step Hc with HFP
  all_goals try (rw [g8.r2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try (simp [updX]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y9 hy9
  have g9 : JcB x y9 S fp pc := by subst hy9; jcb; exact g8
  have y13 : y9 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
    have e := off_bv (show fi.fc.nlocals + k < 2 ^ 20 by omega); simp at e
    subst hy9; simp only [updX]; simp; rw [e24'.1]; exact e
  iapply w_sdx (i := i) (s := { s with buf := B0 ++ [0x28b3283#32] ++ [0x280e7#32] })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (base := 9)
    g9.r0 g9.r3 (by rw [g9.r2]; exact hS) hpm (by bv_omega) (by subst hy9; simp [updX, g8.r2])
    (by subst hy9; simp [updX, g8.r0]) (by subst hy9; simp [updX, g8.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy9; simp [updX]; rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP]
  · rw [g9.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
  iintro %y10 %hc10 HG
  have g10 := g9.clob hc10
  have z24 : y10 24 = BitVec.ofNat 64 k := by
    rw [hc10 24 (by decide)]; subst hy9; simp [updX]; exact e24'.1
  have z23 : y10 23 = BitVec.ofNat 64 (4 * k) := by
    rw [hc10 23 (by decide)]; subst hy9; simp [updX]; exact e24'.2.1
  rw [exec_SDX (show 10 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g9.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) k AT_UNKNOWN
    (by simpa using hk) (by decide) $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g10.r2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z24]; done)
  sl_step Hc
  sl_step Hc with Hpq
  all_goals try (rw [g10.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw4
  all_goals try (rw [z23])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g10
  have hb0 : BitVec.extractLsb' 0 8 (y10 0) = BitVec.ofNat 8 AT_UNKNOWN := by rw [g10.r0]; decide
  have hw : BitVec.extractLsb' 0 32 (y10 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g10.r0]; decide
  rw [hw]
  ihave HT := Hcl $$ Hps [Hk] Hpq Hw4
  · rw [← hb0]; iexact Hk
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize Op.GET_LENGTH) := by
    subst hz; simp [updX]; rw [hc10 18 (by decide)]; subst hy9; simp [updX]; exact e24'.2.2
  have eS := exec_storeStack (show A0 < 32 by decide) (k : Int) AT_UNKNOWN (i := i)
    (s := { s with buf := B0 ++ [0x28b3283#32] ++ [0x280e7#32] }) (by rw [hfc]; omega) (by rw [hfc]; omega)
  rw [hfc] at eS
  rw [eS]
  simp only [Int.toNat_natCast]
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fi.fbP) (fb := fb)
    (s := { s with
      buf := B0 ++ [0x28b3283#32] ++ [0x280e7#32] ++ sdxCode A0 S1 (((fi.fc.nlocals : Int) + k) * 8)
      stype := s.stype.set k AT_UNKNOWN, ssrc := s.ssrc.set k (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX HFP H12 Hsp HPM HDE HFB]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX HFP HJ]
    · iframe Hs Hos HS He HA HF HG HT HX HFP; rw [show A0 = 10 from rfl, show S1 = 9 from rfl]; iexact HJ
    · unfold jcX; iframe H12 HPM HDE HFB; iexists w; iexact Hsp
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW
