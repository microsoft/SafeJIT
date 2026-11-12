import JuicySteak.Jit.JcLen

/-!
# `jit_compile`: `GET_ELEM`
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def geP1 (s : JS) : JS := { s with buf := s.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }
def geP2 (s : JS) : JS :=
  { s with buf := s.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] ++ [0x2b683#32] }

theorem exec_geA (k : Nat) (i : JIn) (s : JS) :
    (exec (geA k ((k + 1 : Nat) : Int)) i s).2 = (exec (storeStack A3 (k : Int) AT_UNKNOWN) i (geP2 (exec (deoptIf 7 11 5) i
      (geP1 (exec (guardInt A1 ((k + 1 : Nat) : Int)) i (exec (guardArray A0 k) i s).2).2)).2)).2 := by
  simp only [geA, geI, geT, geL, arrIdx, aiD, exec_bind, LWU, SLLI, SRLI, LD, ADD, geP1, geP2]
  have e1 : encI AR_LEN A0 6 T0 3 = 0x456283#32 := by decide
  have e2 : encI 32 A1 1 A1 0x13 = 0x2059593#32 := by decide
  have e3 : encI 32 A1 5 A1 0x13 = 0x205d593#32 := by decide
  have e4 : encI AR_DATA A0 3 T0 3 = 0x1053283#32 := by decide
  have e5 : encI 3 A1 1 A1 0x13 = 0x359593#32 := by decide
  have e6 : encR 0 A1 T0 0 T0 0x33 = 0xb282b3#32 := by decide
  have e7 : encI 0 T0 3 A3 3 = 0x2b683#32 := by decide
  rw [e1, e2, e3, e4, e5, e6, e7]
  simp [exec_put]
  rfl

theorem exec_geG (k : Nat) (i : JIn) (s : JS) :
    (exec (geG k) i s).2 =
      (exec (storeStack A0 (k : Int) AT_UNKNOWN) i { s with buf := s.buf ++ [0x18b3283#32] ++ [0x280e7#32] }).2 := by
  simp only [geG, callHelper, exec_bind, LD, JALR]
  have e2 : encI ((H_GET_ELEM : Int) * 8) S6 3 T0 3 = 0x18b3283#32 := by decide
  have e3 : encI 0 T0 0 RA 103 = 164071#32 := by decide
  rw [e2, e3]
  simp [exec_put]

theorem ldx_len (rd b : Nat) (off : Int) (h1 : -2 ^ 31 ≤ off) (h2 : off < 2 ^ 31) :
    (ldxCode rd b off).length ≤ 4 := by
  have := liCode_short T6 off h1 h2
  unfold ldxCode; split <;> simp <;> omega

theorem guardInt_keep' (r k : Nat) (i : JIn) (s : JS) :
    (exec (guardInt r k) i s).2.stype.length = s.stype.length ∧
    (exec (guardInt r k) i s).2.buf.length ≤ s.buf.length + 3 := by
  by_cases h : s.stype.getD k 0 = AT_INT
  · rw [exec_guardInt_triv' _ _ _ _ h]; simp
  · rw [exec_guardInt' _ _ _ _ h]; unfold giRes refineRes deoptRes refineTy
    split <;> simp <;> omega

theorem deoptIf_keep' (f3 a b : Nat) (i : JIn) (s : JS) :
    (exec (deoptIf f3 a b) i s).2.stype.length = s.stype.length ∧
    (exec (deoptIf f3 a b) i s).2.buf.length ≤ s.buf.length + 1 := by
  rw [exec_deoptIf']; unfold deoptRes; split <;> simp

variable [G : JuicyGS]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The tail of `GET_ELEM` (`400075c8`): store the result, type `AT_UNKNOWN`. -/
theorem ge_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc k rd : Nat}
    (g : JcB x y S fp pc) (h10 : y 10 = S + 32#64) (h11 : y 11 = BitVec.ofNat 64 rd) (h12 : y 12 = 9#64)
    (h13 : y 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8)) (h24 : y 24 = BitVec.ofNat 64 k)
    (h18 : y 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM)) (hrd : rd < 32)
    (hfc : i.fc = fi.fc) (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 7 < 2 ^ 28) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (S + 32#64) fp (.own 1) S s -∗
      ptsN S (.own 1) rwPerm 8 (BitVec.ofNat 64 (4 * k)) -∗ slots (S - 464) 12 -∗ jPcMap (S + 32) s.pcMap -∗
      jDE (S + 32) s.deoptExit s.epilogue -∗ bytesQ fbp (.own 1) rwPerm fb -∗
      jcK x f os S fp fbp fb Φ pc Sep.Op.GET_ELEM (0, (exec (storeStack rd (k : Int) AT_UNKNOWN) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0xdf4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HG Hsl H12 HPM HDE HFB K
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  iapply w_sdx (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := rd) (base := 9)
    (off := ((fi.fc.nlocals : Int) + k) * 8) g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, h10])
    (by subst hy1; simp [updX, h11]) (by subst hy1; simp [updX, h12]) (by subst hy1; simp [updX, h13])
    hrd (by decide) (by omega) (by omega) (by subst hy1; simp [updX]; rfl) rfl hl
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have z24 : y2 24 = BitVec.ofNat 64 k := by rw [hc2 24 (by decide)]; subst hy1; simp [updX, h24]
  have z18 : y2 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc2 18 (by decide)]; subst hy1; simp [updX, h18]
  rw [exec_SDX hrd (show 9 < 32 by decide) _ (by omega) (by omega), g1.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) k AT_UNKNOWN
    (by simpa using hk) (by decide) $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g2.r2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z24]; done)
  sl_step Hc with Hsl
  all_goals try (rw [g2.r2]; done)
  sl_step Hc with Hpq
  all_goals try (rw [g2.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (simp [updX])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g2
  have hb0 : BitVec.extractLsb' 0 8 (y2 0) = BitVec.ofNat 8 AT_UNKNOWN := by rw [g2.r0]; decide
  ihave HT := Hcl $$ Hps [Hk] Hpq [Hw4]
  · rw [← hb0]; iexact Hk
  · have hw2 : BitVec.extractLsb' 0 32 (y2 0 + 18446744073709551615#64) = 4294967295#32 := by
      rw [g2.r0]; decide
    rw [← hw2]; iexact Hw4
  have eS := exec_storeStack (show rd < 32 from hrd) (k : Int) AT_UNKNOWN (i := i) (s := s)
    (by rw [hfc]; omega) (by rw [hfc]; omega)
  rw [hfc] at eS
  rw [eS]
  simp only [Int.toNat_natCast]
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ sdxCode rd S1 (((fi.fc.nlocals : Int) + k) * 8)
      stype := s.stype.set k AT_UNKNOWN, ssrc := s.ssrc.set k (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX HFP H12 Hsl HPM HDE HFB]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX HFP HJ]
    · iframe Hs Hos HS He HA HF HG HT HX HFP; rw [show S1 = 9 from rfl]; iexact HJ
    · unfold jcX; iframe H12 HPM HDE HFB; iexists _; iexact Hsl
  iintro %y' %hy' HW
  have z18' : z 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hz; simp [updX, z18]
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18']; simp) hy') HW

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `GET_ELEM` (`400074c0`). -/
theorem jc_gelem {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc k : Nat}
    (h : JcR x y S fp fi.codeP pc Sep.Op.GET_ELEM (k + 2)) (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length) (hfz : fbAt i pc ≠ 0)
    (hk : k + 1 < s.stype.length) (hn : fi.fc.nlocals + k + 2 < 2 ^ 20) (hl : s.buf.length + 60 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc Sep.Op.GET_ELEM (exec (genInsn pc Sep.Op.GET_ELEM ((k + 2 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xd6c#64, y, f⟩) {{ Φ }} := by
  have hn59 : i.fc.nlocals + k + 2 < 2 ^ 59 := by rw [hfc]; omega
  rw [exec_GE hfz, exec_genGetElem (k := k) (by push_cast; rfl) hn59, hfc]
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
    subst hy1; simp [updX, h.r23]; exact addiw_m2 (by omega)
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (k := k)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, h.r2])
    (by subst hy1; simp [updX, h.r0]; try rfl) (by subst hy1; simp [updX, e24]; exact e24) (by decide)
    (by rw [hfc]; omega) (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [Hnl] [HG]
  · rw [hfc]; iexact Hnl
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2, loadStack_exec, hfc, exec_LDX (show 10 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have e23 : y3 23 = BitVec.ofNat 64 (k + 1) := by
    subst hy3; simp [updX]; rw [hc2 23 (by decide)]; subst hy1; simp [updX, h.r23]; exact addiw_m1 (by omega)
  iapply w_ldstack (i := i) (s := { s with buf := s.buf ++ ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8) })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 11) (k := k + 1)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]; try rfl) (by subst hy3; simp [updX]; exact e23) (by decide)
    (by rw [hfc]; omega) (by subst hy3; simp [updX]; rfl) rfl
    (by have := ldx_len 10 S1 (((fi.fc.nlocals : Int) + k) * 8) (by omega) (by omega); simp; omega)
    $$ Hc HR HΦ [Hnl] [HG]
  · rw [hfc]; iexact Hnl
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  rw [g3.r2, loadStack_exec, hfc, exec_LDX (show 11 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
  simp only [show A0 = 10 from rfl, show A1 = 11 from rfl, List.append_assoc]
  have hB0 : (s.buf ++ (ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8) ++
      ldxCode 11 S1 (((fi.fc.nlocals : Int) + ((k + 1 : Nat) : Int)) * 8))).length ≤ s.buf.length + 8 := by
    have := ldx_len 10 S1 (((fi.fc.nlocals : Int) + k) * 8) (by omega) (by omega)
    have := ldx_len 11 S1 (((fi.fc.nlocals : Int) + ((k + 1 : Nat) : Int)) * 8) (by omega) (by omega)
    simp only [List.length_append]; omega
  rw [show (k : Int) + 1 = ((k + 1 : Nat) : Int) by push_cast; rfl]
  generalize s.buf ++ (ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8) ++
      ldxCode 11 S1 (((fi.fc.nlocals : Int) + ((k + 1 : Nat) : Int)) * 8)) = B0 at hB0 ⊢
  unfold gbW jCore jcX
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  icases HXX with ⟨H12, ⟨%w, Hsp⟩, HPM, HDE, HFB⟩
  ihave ⟨Hf0, Hfc⟩ := bytesQ_read fb pc fi.fbP hpfb $$ HFB
  sl_step Hc with HFP
  all_goals try (first | (rw [g4.r2]; done) | (rw [g4.r2]; rfl))
  sl_step Hc
  sl_step Hc with Hfbp
  all_goals try (simp [updX]; done)
  sl_step Hc with Hcp
  all_goals try (simp [updX]; done)
  sl_step Hc
  sl_regs y5 hy5
  have e10 : y5 10 = fi.codeP := by subst hy5; simp [updX]
  have e11 : y5 11 = fi.fbP := by subst hy5; simp [updX]
  have e12 : y5 12 = BitVec.ofNat 64 pc := by subst hy5; simp [updX]; exact g4.r25
  have SS := strategy_spec (x := y5) (f := f) (Φ := Φ) (dq1 := .discard) (dq2 := .own 1)
    (o := fi.fc.code.getD pc 0) (b := fb.getD pc 0) (i := i)
    (by subst hy5; simp [updX, g4.r0]) e12 (by rw [hfc]; rfl) (by unfold fbAt; rw [hfb])
  rw [e10, e11] at SS
  iapply SS $$ Hc Hb0 Hf0
  iintro - Hf0 %y6 %⟨hc6, hst⟩
  ihave HFB := Hfc $$ Hf0
  have ra : y5 1 &&& 18446744073709551614#64 = &jit_compile+0xda8#64 := by subst hy5; simp [updX]
  rw [ra]
  have g6 : JcB x y6 S fp pc := by
    have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
    exact g5.clob hc6
  have q6 : y6 24 = BitVec.ofNat 64 k ∧ y6 23 = BitVec.ofNat 64 (k + 1) ∧
      y6 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hc6 _ (by decide)] <;> subst hy5 <;> simp [updX] <;>
      rw [hc4 _ (by decide)] <;> subst hy3 <;> simp [updX]
    · rw [hc2 _ (by decide)]; subst hy1; simp [updX]; exact e24
    · exact e23
    · rw [hc2 _ (by decide)]; subst hy1; simp [updX]; exact h.r18
  have hsl := strategy_lt i pc
  sl_step Hc
  rw [q6.1, shl2_ofNat']
  sl_step Hc
  sl_step Hc with Hsp
  all_goals try (rw [g6.r2]; done)
  sl_step Hc
  sl_cases c
  rotate_left
  · have n : strategy i pc ≠ S_ARRAY := by
      intro h1; apply c; rw [hst, h1, g6.r0]; rfl
    rw [if_neg n, exec_geG]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y7 hy7
    have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
    iapply w_put (i := i) (s := { s with buf := B0 }) (j := S + 32#64) (fp := fp) (dq := .own 1)
      (w := 0x18b3283#32)
      g7.r0 g7.r3 (by rw [g7.r2]; exact hS) hpm (by bv_omega) (by subst hy7; simp [updX, g6.r2])
      (by subst hy7; simp [updX]; try rfl) (by subst hy7; simp [updX]; try rfl) rfl (by simp; omega)
      $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP]
    · rw [g7.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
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
    iapply w_put (i := i) (s := { s with buf := B0 ++ [0x18b3283#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
      (w := 0x280e7#32)
      g9.r0 g9.r3 (by rw [g9.r2]; exact hS) hpm (by bv_omega) (by subst hy9; simp [updX, g8.r2])
      (by subst hy9; simp [updX]; try rfl) (by subst hy9; simp [updX]; try rfl) rfl (by simp; omega)
      $$ Hc HR HΦ [HG]
    · rw [g9.r2]; iexact HG
    iintro %y10 %hc10 HG
    have g10 := g9.clob hc10
    rw [g9.r2]
    simp only [exec_put]
    have e' : y10 24 = BitVec.ofNat 64 k ∧ y10 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
      refine ⟨?_, ?_⟩ <;> rw [hc10 _ (by decide)] <;> subst hy9 <;> simp [updX] <;>
        rw [hc8 _ (by decide)] <;> subst hy7 <;> simp [updX]
      all_goals first | exact q6.1 | exact q6.2.2
    unfold gbW jCore
    icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
    sl_step Hc with HFP
    all_goals try (rw [g10.r2]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hnl
    all_goals try (simp [updX]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y11 hy11
    have g11 : JcB x y11 S fp pc := by subst hy11; jcb; exact g10
    have y13 : y11 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
      have e := off_bv (show fi.fc.nlocals + k < 2 ^ 20 by omega); simp at e
      subst hy11; simp only [updX]; simp; rw [e'.1]; exact e
    rw [show A0 = 10 from rfl]
    iapply ge_tail (s := { s with buf := B0 ++ [0x18b3283#32] ++ [0x280e7#32] }) (fi := fi) (k := k) (rd := 10)
      g11 (by subst hy11; simp [updX, g10.r2]) (by subst hy11; simp [updX, g10.r0]; try rfl)
      (by subst hy11; simp [updX, g10.r0]; try rfl)
      y13 (by subst hy11; simp [updX, e'.1]) (by subst hy11; simp [updX, e'.2]) (by decide) hfc
      (by simp; omega) (by omega) (by simp; omega) hS hpm
      $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP] Hsp H12 HPM HDE HFB K
    unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
  have hA : strategy i pc = S_ARRAY := by
    apply (bv8 hsl (by decide)).1; rw [← hst]; simp [g6.r0] at c; exact c
  rw [if_pos hA, exec_geA]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
  have q7 : y7 24 = BitVec.ofNat 64 k ∧ y7 23 = BitVec.ofNat 64 (k + 1) ∧
      y7 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hy7; simp [updX]; exact q6
  iapply w_garr (i := i) (s := { s with buf := B0 }) (j := S + 32#64) (fp := fp) (dq := .own 1) (k := k)
    g7.r0 g7.r3 (by rw [g7.r2]; exact hS) hpm (by bv_omega) (by subst hy7; simp [updX, g6.r2])
    (by subst hy7; simp [updX]; exact q6.1) (by simp; omega) (by subst hy7; simp [updX]; try rfl) rfl
    (by simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP]
  · rw [g7.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
  iintro %y8 %hc8 HG
  have g8 := g7.clob hc8
  have q8 : y8 24 = BitVec.ofNat 64 k ∧ y8 23 = BitVec.ofNat 64 (k + 1) ∧
      y8 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc8 24 (by decide), hc8 23 (by decide), hc8 18 (by decide)]; exact q7
  rw [g7.r2]
  have hkeep := guardArray_keep k i { s with buf := B0 }
  generalize (exec (guardArray A0 k) i { s with buf := B0 }).2 = s1 at hkeep ⊢
  simp only at hkeep
  obtain ⟨k1, k2, k3, k4, k5⟩ := hkeep
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y9 hy9
  have g9 : JcB x y9 S fp pc := by subst hy9; jcb; exact g8
  have q9 : y9 24 = BitVec.ofNat 64 k ∧ y9 23 = BitVec.ofNat 64 (k + 1) ∧
      y9 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hy9; simp [updX]; exact q8
  iapply w_gint (i := i) (s := s1) (j := S + 32#64) (fp := fp) (dq := .own 1) (r := 11) (k := k + 1)
    g9.r0 g9.r3 (by rw [g9.r2]; exact hS) hpm (by bv_omega) (by subst hy9; simp [updX, g8.r2])
    (by subst hy9; simp [updX, g8.r0]; try rfl) (by subst hy9; simp [updX]; exact q8.2.1) (by decide)
    (by omega) (by subst hy9; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g9.r2]; iexact HG
  iintro %y10 %hc10 HG
  have g10 := g9.clob hc10
  have q10 : y10 24 = BitVec.ofNat 64 k ∧ y10 23 = BitVec.ofNat 64 (k + 1) ∧
      y10 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc10 24 (by decide), hc10 23 (by decide), hc10 18 (by decide)]; exact q9
  rw [g9.r2, show A1 = 11 from rfl]
  have gk1 := guardInt_keep 11 (k + 1) i s1
  have gk2 := guardInt_keep' 11 (k + 1) i s1
  generalize (exec (guardInt 11 ((k + 1 : Nat) : Int)) i s1).2 = s2 at gk1 gk2 ⊢
  obtain ⟨k6, k7, k8⟩ := gk1
  obtain ⟨k9, k10⟩ := gk2
  unfold geP1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y11 hy11
  have g11 : JcB x y11 S fp pc := by subst hy11; jcb; exact g10
  have q11 : y11 24 = BitVec.ofNat 64 k ∧ y11 23 = BitVec.ofNat 64 (k + 1) ∧
      y11 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hy11; simp [updX]; exact q10
  iapply w_put (i := i) (s := s2) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x456283#32)
    g11.r0 g11.r3 (by rw [g11.r2]; exact hS) hpm (by bv_omega) (by subst hy11; simp [updX, g10.r2])
    (by subst hy11; simp [updX]; try rfl) (by subst hy11; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g11.r2]; iexact HG
  iintro %y12 %hc12 HG
  have g12 := g11.clob hc12
  have q12 : y12 24 = BitVec.ofNat 64 k ∧ y12 23 = BitVec.ofNat 64 (k + 1) ∧
      y12 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc12 24 (by decide), hc12 23 (by decide), hc12 18 (by decide)]; exact q11
  rw [g11.r2]
  simp only [exec_put]

  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y13 hy13
  have g13 : JcB x y13 S fp pc := by subst hy13; jcb; exact g12
  have q13 : y13 24 = BitVec.ofNat 64 k ∧ y13 23 = BitVec.ofNat 64 (k + 1) ∧
      y13 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hy13; simp [updX]; exact q12
  iapply w_put (i := i) (s := { s2 with buf := s2.buf ++ [0x456283#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x2059593#32)
    g13.r0 g13.r3 (by rw [g13.r2]; exact hS) hpm (by bv_omega) (by subst hy13; simp [updX, g12.r2])
    (by subst hy13; simp [updX]; try rfl) (by subst hy13; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g13.r2]; iexact HG
  iintro %y14 %hc14 HG
  have g14 := g13.clob hc14
  have q14 : y14 24 = BitVec.ofNat 64 k ∧ y14 23 = BitVec.ofNat 64 (k + 1) ∧
      y14 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc14 24 (by decide), hc14 23 (by decide), hc14 18 (by decide)]; exact q13
  rw [g13.r2]
  simp only [exec_put]

  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y15 hy15
  have g15 : JcB x y15 S fp pc := by subst hy15; jcb; exact g14
  have q15 : y15 24 = BitVec.ofNat 64 k ∧ y15 23 = BitVec.ofNat 64 (k + 1) ∧
      y15 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hy15; simp [updX]; exact q14
  iapply w_put (i := i) (s := { s2 with buf := s2.buf ++ [0x456283#32] ++ [0x2059593#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x205d593#32)
    g15.r0 g15.r3 (by rw [g15.r2]; exact hS) hpm (by bv_omega) (by subst hy15; simp [updX, g14.r2])
    (by subst hy15; simp [updX]; try rfl) (by subst hy15; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g15.r2]; iexact HG
  iintro %y16 %hc16 HG
  have g16 := g15.clob hc16
  have q16 : y16 24 = BitVec.ofNat 64 k ∧ y16 23 = BitVec.ofNat 64 (k + 1) ∧
      y16 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc16 24 (by decide), hc16 23 (by decide), hc16 18 (by decide)]; exact q15
  rw [g15.r2]
  simp only [exec_put]

  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y17 hy17
  have g17 : JcB x y17 S fp pc := by subst hy17; jcb; exact g16
  have q17 : y17 24 = BitVec.ofNat 64 k ∧ y17 23 = BitVec.ofNat 64 (k + 1) ∧
      y17 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hy17; simp [updX]; exact q16
  iapply w_deopt (i := i) (s := { s2 with buf := s2.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (f3 := 7) (rs1 := 11) (rs2 := 5)
    g17.r0 g17.r3 (by rw [g17.r2]; exact hS) hpm (by bv_omega) (by subst hy17; simp [updX, g16.r2])
    (by subst hy17; simp [updX, g16.r0]; try rfl) (by subst hy17; simp [updX, g16.r0]; try rfl)
    (by subst hy17; simp [updX, g16.r0]; try rfl) (by decide) (by decide) (by decide)
    (by subst hy17; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g17.r2]; iexact HG
  iintro %y18 %hc18 HG
  have g18 := g17.clob hc18
  have q18 : y18 24 = BitVec.ofNat 64 k ∧ y18 23 = BitVec.ofNat 64 (k + 1) ∧
      y18 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc18 24 (by decide), hc18 23 (by decide), hc18 18 (by decide)]; exact q17
  rw [g17.r2]
  have dk1 := deoptIf_keep 7 11 5 i { s2 with buf := s2.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }
  have dk2 := deoptIf_keep' 7 11 5 i { s2 with buf := s2.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }
  generalize (exec (deoptIf 7 11 5) i { s2 with buf := s2.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }).2 = s3 at dk1 dk2 ⊢
  simp only [List.length_append, List.length_cons, List.length_nil] at dk1 dk2
  obtain ⟨d1, d2, d3⟩ := dk1
  obtain ⟨d4, d5⟩ := dk2
  unfold geP2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y19 hy19
  have g19 : JcB x y19 S fp pc := by subst hy19; jcb; exact g18
  have q19 : y19 24 = BitVec.ofNat 64 k ∧ y19 23 = BitVec.ofNat 64 (k + 1) ∧
      y19 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hy19; simp [updX]; exact q18
  iapply w_put (i := i) (s := s3) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x1053283#32)
    g19.r0 g19.r3 (by rw [g19.r2]; exact hS) hpm (by bv_omega) (by subst hy19; simp [updX, g18.r2])
    (by subst hy19; simp [updX]; try rfl) (by subst hy19; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g19.r2]; iexact HG
  iintro %y20 %hc20 HG
  have g20 := g19.clob hc20
  have q20 : y20 24 = BitVec.ofNat 64 k ∧ y20 23 = BitVec.ofNat 64 (k + 1) ∧
      y20 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc20 24 (by decide), hc20 23 (by decide), hc20 18 (by decide)]; exact q19
  rw [g19.r2]
  simp only [exec_put]

  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y21 hy21
  have g21 : JcB x y21 S fp pc := by subst hy21; jcb; exact g20
  have q21 : y21 24 = BitVec.ofNat 64 k ∧ y21 23 = BitVec.ofNat 64 (k + 1) ∧
      y21 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hy21; simp [updX]; exact q20
  iapply w_put (i := i) (s := { s3 with buf := s3.buf ++ [0x1053283#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x359593#32)
    g21.r0 g21.r3 (by rw [g21.r2]; exact hS) hpm (by bv_omega) (by subst hy21; simp [updX, g20.r2])
    (by subst hy21; simp [updX]; try rfl) (by subst hy21; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g21.r2]; iexact HG
  iintro %y22 %hc22 HG
  have g22 := g21.clob hc22
  have q22 : y22 24 = BitVec.ofNat 64 k ∧ y22 23 = BitVec.ofNat 64 (k + 1) ∧
      y22 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc22 24 (by decide), hc22 23 (by decide), hc22 18 (by decide)]; exact q21
  rw [g21.r2]
  simp only [exec_put]

  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y23 hy23
  have g23 : JcB x y23 S fp pc := by subst hy23; jcb; exact g22
  have q23 : y23 24 = BitVec.ofNat 64 k ∧ y23 23 = BitVec.ofNat 64 (k + 1) ∧
      y23 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hy23; simp [updX]; exact q22
  iapply w_put (i := i) (s := { s3 with buf := s3.buf ++ [0x1053283#32] ++ [0x359593#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0xb282b3#32)
    g23.r0 g23.r3 (by rw [g23.r2]; exact hS) hpm (by bv_omega) (by subst hy23; simp [updX, g22.r2])
    (by subst hy23; simp [updX]; try rfl) (by subst hy23; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g23.r2]; iexact HG
  iintro %y24 %hc24 HG
  have g24 := g23.clob hc24
  have q24 : y24 24 = BitVec.ofNat 64 k ∧ y24 23 = BitVec.ofNat 64 (k + 1) ∧
      y24 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc24 24 (by decide), hc24 23 (by decide), hc24 18 (by decide)]; exact q23
  rw [g23.r2]
  simp only [exec_put]

  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y25 hy25
  have g25 : JcB x y25 S fp pc := by subst hy25; jcb; exact g24
  have q25 : y25 24 = BitVec.ofNat 64 k ∧ y25 23 = BitVec.ofNat 64 (k + 1) ∧
      y25 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by subst hy25; simp [updX]; exact q24
  iapply w_put (i := i) (s := { s3 with buf := s3.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x2b683#32)
    g25.r0 g25.r3 (by rw [g25.r2]; exact hS) hpm (by bv_omega) (by subst hy25; simp [updX, g24.r2])
    (by subst hy25; simp [updX]; try rfl) (by subst hy25; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g25.r2]; iexact HG
  iintro %y26 %hc26 HG
  have g26 := g25.clob hc26
  have q26 : y26 24 = BitVec.ofNat 64 k ∧ y26 23 = BitVec.ofNat 64 (k + 1) ∧
      y26 18 = BitVec.ofNat 64 (pc + opSize Op.GET_ELEM) := by
    rw [hc26 24 (by decide), hc26 23 (by decide), hc26 18 (by decide)]; exact q25
  rw [g25.r2]
  simp only [exec_put]

  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  sl_step Hc with HFP
  all_goals try (rw [g26.r2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try (simp [updX]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y27 hy27
  have g27 : JcB x y27 S fp pc := by subst hy27; jcb; exact g26
  have y13 : y27 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
    have e := off_bv (show fi.fc.nlocals + k < 2 ^ 20 by omega); simp at e
    subst hy27; simp only [updX]; simp; rw [q26.1]; exact e
  rw [show A3 = 13 from rfl]
  iapply ge_tail (s := { s3 with buf := s3.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] ++ [0x2b683#32] })
    (fi := fi) (k := k) (rd := 13)
    g27 (by subst hy27; simp [updX, g26.r2]) (by subst hy27; simp [updX, g26.r0]; try rfl)
    (by subst hy27; simp [updX, g26.r0]; try rfl)
    y13 (by subst hy27; simp [updX, q26.1]) (by subst hy27; simp [updX, q26.2.2]) (by decide) hfc
    (by simp; omega) (by omega) (by simp; omega) hS hpm
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP] Hsp H12 [HPM] [HDE] HFB K
  · unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
  · simp only; rw [d1, k6, k1]; iexact HPM
  · simp only; rw [d2, d3, k7, k8, k2, k3]; iexact HDE

