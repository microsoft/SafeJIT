import JuicySteak.Jit.JcFrame

/-! `jit_compile`: the `CALL` case. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The state after the call sequence of `CALL`, before the result is stored. -/
def caP (k argc : Nat) (i : JIn) (s : JS) : JS :=
  (exec (put 0x280e7#32) i (exec (put 0x38b3283#32) i (exec (LI A2 (argc : Int)) i
    (exec (LI A1 ((i.fc.nlocals : Int) + k)) i (exec (put 0xa8513#32) i s).2).2).2).2).2

theorem exec_CALL' {pc k argc : Nat} (i : JIn) (s : JS) (hb : i.fc.byte (pc + 1) = argc) :
    exec (genInsn pc Sep.Op.CALL ((k + argc + 1 : Nat) : Int)) i s =
      (0, (exec (storeStack A0 (k : Int) AT_UNKNOWN) i (caP k argc i s)).2) := by
  rw [exec_CALL, hb]
  have e : ((k + argc + 1 : Nat) : Int) - 1 - argc = k := by omega
  rw [e]
  simp only [caA, caB, caC, caS, caP, exec_bind, callHelper, ADDI, LD, JALR]
  have e1 : encI 0 S5 0 A0 0x13 = 0xa8513#32 := by decide
  have e2 : encI ((H_CALL : Int) * 8) S6 3 T0 0x03 = 0x38b3283#32 := by decide
  have e3 : encI 0 T0 0 RA 0x67 = 0x280e7#32 := by decide
  rw [e1, e2, e3]

theorem li_small (argc : Nat) (h : argc < 256) (i : JIn) (s : JS) :
    (exec (LI A2 (argc : Int)) i s).2 =
      (exec (put (BitVec.setWidth 32 ((BitVec.ofNat 64 argc <<< 20) ||| 1555#64))) i s).2 := by
  rw [exec_LI (by decide) _ (by omega) (by omega)]
  rw [liCode, if_pos (by omega)]
  have e : ∀ a : Fin 256, (Instr.addi (rg A2) (rg 0) (BitVec.ofInt 12 (a.val : Int))).encode =
      BitVec.setWidth 32 ((BitVec.ofNat 64 a.val <<< 20) ||| 1555#64) := by decide +kernel
  have := e ⟨argc, h⟩
  simp only at this
  rw [this, exec_put]

theorem ext32_ofNat {m : Nat} (h : m < 2 ^ 32) :
    BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m := by
  apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem call_off {n k a : Nat} (h : n + k + a + 1 < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k + a + 1) + 18446744073709551615#64))) -
        BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a))) +
      BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n))) =
    BitVec.ofNat 64 (n + k) := by
  rw [addiw_m1 (by omega), ext32_ofNat (by omega), ext32_ofNat (by omega),
    show BitVec.ofNat 32 (k + a) - BitVec.ofNat 32 a = BitVec.ofNat 32 k by
      apply BitVec.eq_of_toNat_eq; simp; omega,
    sext_ofNat (by omega), sext_ofNat (by omega), ext32_ofNat (by omega), ext32_ofNat (by omega),
    show BitVec.ofNat 32 k + BitVec.ofNat 32 n = BitVec.ofNat 32 (n + k) by
      apply BitVec.eq_of_toNat_eq; simp; omega, sext_ofNat (by omega)]

theorem call_off' {n k : Nat} (h : n + k < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 k) +
      BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n))) = BitVec.ofNat 64 (n + k) := by
  rw [sext_ofNat (by omega), ext32_ofNat (by omega), ext32_ofNat (by omega),
    show BitVec.ofNat 32 k + BitVec.ofNat 32 n = BitVec.ofNat 32 (n + k) by
      apply BitVec.eq_of_toNat_eq; simp; omega, sext_ofNat (by omega)]

theorem call_k {k a : Nat} (h : k + a + 1 < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k + a + 1) + 18446744073709551615#64))) -
        BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a)) =
    BitVec.ofNat 64 k := by
  rw [addiw_m1 (by omega), ext32_ofNat (by omega), ext32_ofNat (by omega),
    show BitVec.ofNat 32 (k + a) - BitVec.ofNat 32 a = BitVec.ofNat 32 k by
      apply BitVec.eq_of_toNat_eq; simp; omega,
    sext_ofNat (by omega)]

variable [G : JuicyGS]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `CALL argc` (`40007148`). -/
theorem jc_call {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc k argc : Nat}
    (h : JcR x y S fp fi.codeP pc Sep.Op.CALL (k + argc + 1)) (hfc : i.fc = fi.fc)
    (hpcl : pc + 1 < fi.fc.code.length) (hb : fi.fc.byte (pc + 1) = argc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + argc + 1 < 2 ^ 20) (hl : s.buf.length + 30 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Sep.Op.CALL (exec (genInsn pc Sep.Op.CALL ((k + argc + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xb1c#64, y, f⟩) {{ Φ }} := by
  have ha : argc < 256 := by rw [← hb]; unfold Sep.FnCode.byte; exact (fi.fc.code.getD (pc + 1) 0).isLt
  have hn' : i.fc.nlocals + k < 2 ^ 20 := by rw [hfc]; omega
  rw [exec_CALL' i s (by rw [hfc]; exact hb)]
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, -, #Hcode, -⟩
  ihave ⟨#Hb1, -⟩ := bytesQ_read _ (pc + 1) fi.codeP (by omega) $$ Hcode
  unfold jcW; icases HW with ⟨HG, HXX⟩
  unfold jcX; icases HXX with ⟨H12, ⟨%w0, Hsp⟩, HPM, HDE, HFB⟩
  have hab : BitVec.setWidth 64 (fi.fc.code[pc + 1]?.getD 0#8) = BitVec.ofNat 64 argc := by
    rw [← hb]; unfold Sep.FnCode.byte; apply BitVec.eq_of_toNat_eq; simp
  have hab32 : BitVec.setWidth 32 (fi.fc.code[pc + 1]?.getD 0#8) = BitVec.ofNat 32 argc := by
    rw [← hb]; unfold Sep.FnCode.byte; apply BitVec.eq_of_toNat_eq; simp
  sl_step Hc with Hb1
  all_goals try exact h.r15
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsp
  all_goals try exact h.r2
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have e23 : y1 23 = BitVec.ofNat 64 k := by
    subst hy1; simp [updX]; rw [h.r24]; try rw [hab]
    exact call_k (by omega)
  iapply w_put (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0xa8513#32)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, h.r2])
    (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2]
  sl_step Hc with Hnl
  all_goals try (rw [g2.r8]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have h23 : y3 23 = BitVec.ofNat 64 k := by
    subst hy3; simp [updX]; rw [hc2 23 (by decide), e23]
  have e12 : y3 12 = BitVec.ofNat 64 (fi.fc.nlocals + k) := by
    subst hy3; simp [updX]; rw [hc2 23 (by decide), e23]
    exact call_off' (by omega)
  rw [caP, li_small argc ha, hfc, show ((fi.fc.nlocals : Int) + k) = ((fi.fc.nlocals + k : Nat) : Int) by omega]
  iapply w_li (i := i) (s := (exec (put 0xa8513#32) i s).2) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (rd := 11) (v := fi.fc.nlocals + k)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]; try rfl) e12 (by decide) (by omega)
    (by subst hy3; simp [updX]; try rfl) rfl (by simp [exec_put]; omega)
    $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  rw [g3.r2, show A1 = 11 from rfl, exec_LI (rd := 11) (by decide) _ (by omega) (by omega)]
  have hL := liCode_short 11 ((fi.fc.nlocals + k : Nat) : Int) (by omega) (by omega)
  sl_step Hc with Hsp
  all_goals try exact g4.r2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
  have h5 : y5 23 = BitVec.ofNat 64 k := by subst hy5; simp [updX]; rw [hc4 23 (by decide), h23]
  iapply w_put (i := i) (s := { (exec (put 0xa8513#32) i s).2 with
      buf := (exec (put 0xa8513#32) i s).2.buf ++ liCode 11 ((fi.fc.nlocals + k : Nat) : Int) })
    (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := BitVec.setWidth 32 ((BitVec.ofNat 64 argc <<< 20) ||| 1555#64))
    g5.r0 g5.r3 (by rw [g5.r2]; exact hS) hpm (by bv_omega) (by subst hy5; simp [updX, g4.r2])
    (by subst hy5; simp [updX]; rw [hab32])
    (by subst hy5; simp [updX]; try rfl) rfl (by simp [exec_put] at hL ⊢; omega)
    $$ Hc HR HΦ [HG]
  · rw [g5.r2]; iexact HG
  iintro %y6 %hc6 HG
  have g6 := g5.clob hc6
  rw [g5.r2]
  simp only [exec_put]
  have hB0 : (s.buf ++ [689427#32] ++ liCode 11 ↑(fi.fc.nlocals + k) ++
      [BitVec.setWidth 32 (BitVec.ofNat 64 argc <<< 20 ||| 1555#64)]).length ≤ s.buf.length + 4 := by
    simp at hL ⊢; omega
  generalize s.buf ++ [689427#32] ++ liCode 11 ↑(fi.fc.nlocals + k) ++
    [BitVec.setWidth 32 (BitVec.ofNat 64 argc <<< 20 ||| 1555#64)] = B0 at hB0 ⊢
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
  iapply w_put (i := i) (s := { s with buf := B0 }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 59454083#32)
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
  iapply w_put (i := i) (s := { s with buf := B0 ++ [59454083#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 164071#32)
    g9.r0 g9.r3 (by rw [g9.r2]; exact hS) hpm (by bv_omega) (by subst hy9; simp [updX, g8.r2])
    (by subst hy9; simp [updX]; try rfl) (by subst hy9; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g9.r2]; iexact HG
  iintro %y10 %hc10 HG
  have g10 := g9.clob hc10
  rw [g9.r2]
  simp only [exec_put]
  have e24 : y10 23 = BitVec.ofNat 64 k := by
    rw [hc10 23 (by decide)]; subst hy9; simp [updX]; rw [hc8 23 (by decide)]; subst hy7; simp [updX]
    rw [hc6 23 (by decide)]; exact h5
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  sl_step Hc with Hfn
  all_goals try (rw [g10.r2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (simp [updX]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y11 hy11
  have g11 : JcB x y11 S fp pc := by subst hy11; jcb; exact g10
  have y13 : y11 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
    have e := off_bv hn'; rw [hfc] at e; simp at e
    subst hy11; simp only [updX]; simp; rw [e24]; exact e
  iapply w_sdx (i := i) (s := { s with buf := B0 ++ [59454083#32] ++ [164071#32] })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (base := 9)
    g11.r0 g11.r3 (by rw [g11.r2]; exact hS) hpm (by bv_omega) (by subst hy11; simp [updX, g10.r2])
    (by subst hy11; simp [updX, g10.r0]) (by subst hy11; simp [updX, g10.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy11; simp [updX]; rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g11.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y12 %hc12 HG
  have g12 := g11.clob hc12
  have z24 : y12 23 = BitVec.ofNat 64 k := by
    rw [hc12 23 (by decide)]; subst hy11; simp [updX]; exact e24
  rw [exec_SDX (show 10 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g11.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) k AT_UNKNOWN
    (by simpa using hk) (by decide) $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g12.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z24]; done)
  sl_step Hc with Hpq
  all_goals try (rw [g12.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  have hsh : y12 23 <<< 2#6 = BitVec.ofNat 64 (4 * k) := by
    rw [z24]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc with Hw4
  all_goals try (rw [hsh])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g12
  have hb : BitVec.extractLsb' 0 8 (y12 0) = BitVec.ofNat 8 AT_UNKNOWN := by rw [g12.r0]; decide
  have hw : BitVec.extractLsb' 0 32 (y12 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g12.r0]; decide
  rw [hw]
  ihave HT := Hcl $$ Hps [Hk] Hpq Hw4
  · rw [← hb]; iexact Hk
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize Op.CALL) := by
    subst hz; simp [updX]; rw [hc12 18 (by decide)]; subst hy11; simp [updX]; rw [hc10 18 (by decide)]
    subst hy9; simp [updX]; rw [hc8 18 (by decide)]; subst hy7; simp [updX]; rw [hc6 18 (by decide)]
    subst hy5; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; rw [hc2 18 (by decide)]
    subst hy1; simp [updX]; exact h.r18
  have eS := exec_storeStack (show A0 < 32 by decide) (k : Int) AT_UNKNOWN (i := i)
    (s := { s with buf := B0 ++ [59454083#32] ++ [164071#32] }) (by rw [hfc]; omega) (by rw [hfc]; omega)
  rw [hfc] at eS
  rw [eS]
  simp only [Int.toNat_natCast]
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := B0 ++ [59454083#32] ++ [164071#32] ++ sdxCode A0 S1 (((fi.fc.nlocals : Int) + k) * 8)
      stype := s.stype.set k AT_UNKNOWN, ssrc := s.ssrc.set k (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn H12 HPM HDE HFB Hsp]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX Hfn HJ]
    · iframe Hs Hos HS He HA HF HG HT HX Hfn; rw [show A0 = 10 from rfl, show S1 = 9 from rfl]; iexact HJ
    · unfold jcX; iframe H12 HPM HDE HFB; iexists _; iexact Hsp
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW
