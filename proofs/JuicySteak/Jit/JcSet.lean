import JuicySteak.Jit.JcElem

/-!
# `jit_compile`: `SET_ELEM`
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def seP2 (s : JS) : JS :=
  { s with buf := s.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] ++ [0xc2b023#32] }

theorem exec_seA (k t : Nat) (i : JIn) (s : JS) :
    (exec (seA k ((k + 1 : Nat) : Int) t) i s).2 = (exec (storeStack A2 (k : Int) t) i (seP2 (exec (deoptIf 7 11 5) i
      (geP1 (exec (guardInt A1 ((k + 1 : Nat) : Int)) i (exec (guardArray A0 k) i s).2).2)).2)).2 := by
  simp only [seA, seI, seT, seL, arrIdx, aiD, exec_bind, LWU, SLLI, SRLI, SD, LD, ADD, geP1, seP2]
  have e1 : encI AR_LEN A0 6 T0 3 = 0x456283#32 := by decide
  have e2 : encI 32 A1 1 A1 0x13 = 0x2059593#32 := by decide
  have e3 : encI 32 A1 5 A1 0x13 = 0x205d593#32 := by decide
  have e4 : encI AR_DATA A0 3 T0 3 = 0x1053283#32 := by decide
  have e5 : encI 3 A1 1 A1 0x13 = 0x359593#32 := by decide
  have e6 : encR 0 A1 T0 0 T0 0x33 = 0xb282b3#32 := by decide
  have e7 : encS 0 A2 T0 3 0x23 = 0xc2b023#32 := by decide
  rw [e1, e2, e3, e4, e5, e6, e7]
  simp [exec_put]
  rfl

theorem exec_seG (k t : Nat) (i : JIn) (s : JS) :
    (exec (seG k t) i s).2 =
      (exec (storeStack A0 (k : Int) t) i { s with buf := s.buf ++ [0x20b3283#32] ++ [0x280e7#32] }).2 := by
  simp only [seG, callHelper, exec_bind, LD, JALR]
  have e2 : encI ((H_SET_ELEM : Int) * 8) S6 3 T0 3 = 0x20b3283#32 := by decide
  have e3 : encI 0 T0 0 RA 103 = 164071#32 := by decide
  rw [e2, e3]
  simp [exec_put]

theorem addiw_m3 {n : Nat} (h : n + 3 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (n + 3) + 18446744073709551613#64)) =
      BitVec.ofNat 64 n := by
  have e : BitVec.ofNat 64 (n + 3) + 18446744073709551613#64 = BitVec.ofNat 64 n := by
    rw [show ∀ v : BitVec 64, v + 18446744073709551613#64 = v - 3#64 from fun v => by bv_decide,
      BitVec.ofNat_add, BitVec.add_sub_cancel]
  have e2 : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, e2, sext_ofNat (by omega)]

theorem shl2_nat (k : Nat) : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mul_mod]

variable [G : JuicyGS]

/-- The continuation of `SET_ELEM`, which also gets back the spill slot at `S + 24`. -/
abbrev jcK24 (x f : Nat → BitVec 64) (os : OS) (S fp fbp : Addr) (fb : List Byte) (Φ : Byte → IP)
    (pc op : Nat) (r : Nat × JS) : IP :=
  iprop((∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w) -∗ jcK x f os S fp fbp fb Φ pc op r)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The generic tail of `SET_ELEM` (`jal SDX`): store the result with the static type `t` (in `s8`) of the value; `4 * k` is spilled at `S`. -/
theorem se_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc k rd t : Nat}
    (g : JcB x y S fp pc) (h10 : y 10 = S + 32#64) (h11 : y 11 = BitVec.ofNat 64 rd) (h12 : y 12 = 9#64)
    (h13 : y 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8)) (h23 : y 23 = BitVec.ofNat 64 k)
    (h24 : y 24 = BitVec.ofNat 64 t)
    (h18 : y 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM)) (hrd : rd < 32) (ht : t < 256)
    (hfc : i.fc = fi.fc) (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 7 < 2 ^ 28) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (S + 32#64) fp (.own 1) S s -∗
      ptsN S (.own 1) rwPerm 8 (BitVec.ofNat 64 (4 * k)) -∗
      (∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w) -∗ slots (S - 464) 12 -∗ jPcMap (S + 32) s.pcMap -∗
      jDE (S + 32) s.deoptExit s.epilogue -∗ bytesQ fbp (.own 1) rwPerm fb -∗
      jcK24 x f os S fp fbp fb Φ pc Sep.Op.SET_ELEM (0, (exec (storeStack rd (k : Int) t) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0xcd4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HG HK4 HE4 H12 HPM HDE HFB K
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  iapply w_sdx (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := rd) (base := 9)
    (off := ((fi.fc.nlocals : Int) + k) * 8) g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega)
    (by subst hy1; simp [updX, h10])
    (by subst hy1; simp [updX, h11]) (by subst hy1; simp [updX, h12]) (by subst hy1; simp [updX, h13])
    hrd (by decide) (by omega) (by omega) (by subst hy1; simp [updX]; rfl) rfl hl
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have z23 : y2 23 = BitVec.ofNat 64 k := by rw [hc2 23 (by decide)]; subst hy1; simp [updX, h23]
  have z24 : y2 24 = BitVec.ofNat 64 t := by rw [hc2 24 (by decide)]; subst hy1; simp [updX, h24]
  have z18 : y2 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc2 18 (by decide)]; subst hy1; simp [updX, h18]
  rw [exec_SDX hrd (show 9 < 32 by decide) _ (by omega) (by omega), g1.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) k t
    (by simpa using hk) ht $$ HT
  sl_step Hc with Hps
  all_goals try (first | (rw [g2.r2]; done) | (rw [g2.r2]; bv_omega) | exact g2.r2)
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z23]; done)
  sl_step Hc
  sl_step Hc with HK4
  all_goals try (first | (rw [g2.r2]; done) | (rw [g2.r2]; bv_omega) | exact g2.r2)
  sl_step Hc with Hpq
  all_goals try (first | (rw [g2.r2]; done) | (rw [g2.r2]; bv_omega) | exact g2.r2)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw4
  all_goals try (simp [updX])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g2
  have hb0 : BitVec.extractLsb' 0 8 (y2 24) = BitVec.ofNat 8 t := by
    rw [z24]; apply BitVec.eq_of_toNat_eq; simp; try omega
  ihave HT := Hcl $$ Hps [Hk] Hpq [Hw4]
  · rw [← hb0]; iexact Hk
  · have hw2 : BitVec.extractLsb' 0 32 (y2 0 + 18446744073709551615#64) = 4294967295#32 := by
      rw [g2.r0]; decide
    rw [← hw2]; iexact Hw4
  have eS := exec_storeStack (show rd < 32 from hrd) (k : Int) t (i := i) (s := s)
    (by rw [hfc]; omega) (by rw [hfc]; omega)
  rw [hfc] at eS
  rw [eS]
  simp only [Int.toNat_natCast]
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ sdxCode rd S1 (((fi.fc.nlocals : Int) + k) * 8)
      stype := s.stype.set k t, ssrc := s.ssrc.set k (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX HFP H12 HK4 HPM HDE HFB]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX HFP HJ]
    · iframe Hs Hos HS He HA HF HG HT HX HFP; rw [show S1 = 9 from rfl]; iexact HJ
    · unfold jcX; iframe H12 HPM HDE HFB; iexists _; iexact HK4
  iintro %y' %hy' HW
  have z18' : z 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hz; simp [updX, z18]
  iapply K $$ [HE4] %y' %(JcP.mk15 gz (by rw [z18']; simp) hy') HW
  iexact HE4


set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The array tail of `SET_ELEM` (`jal SDX`): as `se_tail`, but `4 * k` is spilled at `S + 24`. -/
theorem se_tailA {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc k rd t : Nat}
    (g : JcB x y S fp pc) (h10 : y 10 = S + 32#64) (h11 : y 11 = BitVec.ofNat 64 rd) (h12 : y 12 = 9#64)
    (h13 : y 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8)) (h23 : y 23 = BitVec.ofNat 64 k)
    (h24 : y 24 = BitVec.ofNat 64 t)
    (h18 : y 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM)) (hrd : rd < 32) (ht : t < 256)
    (hfc : i.fc = fi.fc) (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 7 < 2 ^ 28) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (S + 32#64) fp (.own 1) S s -∗
      ptsN (S + 24#64) (.own 1) rwPerm 8 (BitVec.ofNat 64 (4 * k)) -∗
      (∃ w : BitVec 64, ptsN S (.own 1) rwPerm 8 w) -∗ slots (S - 464) 12 -∗ jPcMap (S + 32) s.pcMap -∗
      jDE (S + 32) s.deoptExit s.epilogue -∗ bytesQ fbp (.own 1) rwPerm fb -∗
      jcK24 x f os S fp fbp fb Φ pc Sep.Op.SET_ELEM (0, (exec (storeStack rd (k : Int) t) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x12f0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HG HK4 HE4 H12 HPM HDE HFB K
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  iapply w_sdx (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := rd) (base := 9)
    (off := ((fi.fc.nlocals : Int) + k) * 8) g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega)
    (by subst hy1; simp [updX, h10])
    (by subst hy1; simp [updX, h11]) (by subst hy1; simp [updX, h12]) (by subst hy1; simp [updX, h13])
    hrd (by decide) (by omega) (by omega) (by subst hy1; simp [updX]; rfl) rfl hl
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have z23 : y2 23 = BitVec.ofNat 64 k := by rw [hc2 23 (by decide)]; subst hy1; simp [updX, h23]
  have z24 : y2 24 = BitVec.ofNat 64 t := by rw [hc2 24 (by decide)]; subst hy1; simp [updX, h24]
  have z18 : y2 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc2 18 (by decide)]; subst hy1; simp [updX, h18]
  rw [exec_SDX hrd (show 9 < 32 by decide) _ (by omega) (by omega), g1.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) k t
    (by simpa using hk) ht $$ HT
  sl_step Hc with Hps
  all_goals try (first | (rw [g2.r2]; done) | (rw [g2.r2]; bv_omega) | exact g2.r2)
  sl_step Hc with HK4
  all_goals try (first | (rw [g2.r2]; done) | (rw [g2.r2]; bv_omega) | exact g2.r2)
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z23]; done)
  sl_step Hc with Hpq
  all_goals try (first | (rw [g2.r2]; done) | (rw [g2.r2]; bv_omega) | exact g2.r2)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw4
  all_goals try (simp [updX])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g2
  have hb0 : BitVec.extractLsb' 0 8 (y2 24) = BitVec.ofNat 8 t := by
    rw [z24]; apply BitVec.eq_of_toNat_eq; simp; try omega
  ihave HT := Hcl $$ Hps [Hk] Hpq [Hw4]
  · rw [← hb0]; iexact Hk
  · have hw2 : BitVec.extractLsb' 0 32 (y2 0 + 18446744073709551615#64) = 4294967295#32 := by
      rw [g2.r0]; decide
    rw [← hw2]; iexact Hw4
  have eS := exec_storeStack (show rd < 32 from hrd) (k : Int) t (i := i) (s := s)
    (by rw [hfc]; omega) (by rw [hfc]; omega)
  rw [hfc] at eS
  rw [eS]
  simp only [Int.toNat_natCast]
  iapply jc_tail2 (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ sdxCode rd S1 (((fi.fc.nlocals : Int) + k) * 8)
      stype := s.stype.set k t, ssrc := s.ssrc.set k (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX HFP H12 HE4 HPM HDE HFB]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX HFP HJ]
    · iframe Hs Hos HS He HA HF HG HT HX HFP; rw [show S1 = 9 from rfl]; iexact HJ
    · unfold jcX; iframe H12 HPM HDE HFB HE4
  iintro %y' %hy' HW
  have z18' : z 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hz; simp [updX, z18]
  iapply K $$ [HK4] %y' %(JcP.mk15 gz (by rw [z18']; simp) hy') HW
  iexists _; iexact HK4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `SET_ELEM` (`40007364`). -/
theorem jc_selem {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc k : Nat}
    (h : JcR x y S fp fi.codeP pc Sep.Op.SET_ELEM (k + 3)) (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length) (hfz : fbAt i pc ≠ 0)
    (hk : k + 2 < s.stype.length) (hn : fi.fc.nlocals + k + 3 < 2 ^ 20) (hl : s.buf.length + 64 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      (∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w) -∗
      jcK24 x f os S fp fi.fbP fb Φ pc Sep.Op.SET_ELEM (exec (genInsn pc Sep.Op.SET_ELEM ((k + 3 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xc28#64, y, f⟩) {{ Φ }} := by
  have hn59 : i.fc.nlocals + k + 3 < 2 ^ 59 := by rw [hfc]; omega
  rw [exec_SE hfz, exec_genSetElem (k := k) (by push_cast; rfl) hn59, hfc]
  rw [show (k : Int) + 1 = ((k + 1 : Nat) : Int) by push_cast; rfl,
    show (k : Int) + 2 = ((k + 2 : Nat) : Int) by push_cast; rfl]
  iintro #Hc #HR #HΦ #Hfn HW ⟨%w24, S24⟩ K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, #Hfbp, #Hcode, -⟩
  ihave ⟨#Hb0, -⟩ := bytesQ_read _ pc fi.codeP (by unfold Sep.FnCode.len at hpcl; omega) $$ Hcode
  unfold jcW jcX; icases HW with ⟨HG, ⟨H12, ⟨%w, Hsp⟩, HPM, HDE, HFB⟩⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsp
  all_goals try (rw [h.r2]; done)
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have e23 : y1 23 = BitVec.ofNat 64 k := by
    subst hy1; simp [updX, h.r24]; exact addiw_m3 (by omega)
  have e1 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 24 + 18446744073709551614#64)) =
      BitVec.ofNat 64 (k + 1) := by rw [h.r24]; exact addiw_m2 (n := k + 1) (by omega)
  rw [e1]
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (k := k)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, h.r2])
    (by subst hy1; simp [updX, h.r0]; try rfl) (by subst hy1; simp [updX, e23]; exact e23) (by decide)
    (by rw [hfc]; omega) (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [Hnl] [HG]
  · rw [hfc]; iexact Hnl
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2, loadStack_exec, hfc, exec_LDX (show 10 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
  sl_step Hc with Hsp
  all_goals try (rw [g2.r2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  iapply w_ldstack (i := i) (s := { s with buf := s.buf ++ ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8) })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 11) (k := k + 1)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]; try rfl) (by subst hy3; simp [updX]) (by decide)
    (by rw [hfc]; omega) (by subst hy3; simp [updX]; rfl) rfl
    (by have := ldx_len 10 S1 (((fi.fc.nlocals : Int) + k) * 8) (by omega) (by omega); simp; omega)
    $$ Hc HR HΦ [Hnl] [HG]
  · rw [hfc]; iexact Hnl
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  rw [g3.r2, loadStack_exec, hfc, exec_LDX (show 11 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
  have e24 : y5 24 = BitVec.ofNat 64 (k + 2) := by
    subst hy5; simp [updX]; rw [hc4 24 (by decide)]; subst hy3; simp [updX]; rw [hc2 24 (by decide)]
    subst hy1; simp [updX, h.r24]; exact addiw_m1 (n := k + 2) (by omega)
  have := ldx_len 10 S1 (((fi.fc.nlocals : Int) + k) * 8) (by omega) (by omega)
  have := ldx_len 11 S1 (((fi.fc.nlocals : Int) + ((k + 1 : Nat) : Int)) * 8) (by omega) (by omega)
  iapply w_ldstack (i := i) (s := { s with buf := (s.buf ++ ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8) ++
      ldxCode 11 S1 (((fi.fc.nlocals : Int) + ((k + 1 : Nat) : Int)) * 8)) })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 12) (k := k + 2)
    g5.r0 g5.r3 (by rw [g5.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy5; simp [updX, g4.r2])
    (by subst hy5; simp [updX, g4.r0]; try rfl) (by subst hy5; simp [updX]; exact e24) (by decide)
    (by rw [hfc]; omega) (by subst hy5; simp [updX]; rfl) rfl
    (by simp only [List.length_append]; omega)
    $$ Hc HR HΦ [Hnl] [HG]
  · rw [hfc]; iexact Hnl
  · rw [g5.r2]; iexact HG
  iintro %y6 %hc6 HG
  have g6 := g5.clob hc6
  rw [g5.r2, loadStack_exec, hfc, exec_LDX (show 12 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
  simp only [show A0 = 10 from rfl, show A1 = 11 from rfl, show A2 = 12 from rfl, List.append_assoc]
  have hB0 : (s.buf ++ (ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8) ++
      (ldxCode 11 S1 (((fi.fc.nlocals : Int) + ((k + 1 : Nat) : Int)) * 8) ++
      ldxCode 12 S1 (((fi.fc.nlocals : Int) + ((k + 2 : Nat) : Int)) * 8)))).length ≤ s.buf.length + 12 := by
    have := ldx_len 10 S1 (((fi.fc.nlocals : Int) + k) * 8) (by omega) (by omega)
    have := ldx_len 11 S1 (((fi.fc.nlocals : Int) + ((k + 1 : Nat) : Int)) * 8) (by omega) (by omega)
    have := ldx_len 12 S1 (((fi.fc.nlocals : Int) + ((k + 2 : Nat) : Int)) * 8) (by omega) (by omega)
    simp only [List.length_append]; omega
  generalize s.buf ++ (ldxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8) ++
      (ldxCode 11 S1 (((fi.fc.nlocals : Int) + ((k + 1 : Nat) : Int)) * 8) ++
      ldxCode 12 S1 (((fi.fc.nlocals : Int) + ((k + 2 : Nat) : Int)) * 8))) = B0 at hB0 ⊢
  have q6 : y6 23 = BitVec.ofNat 64 k ∧ y6 24 = BitVec.ofNat 64 (k + 2) ∧
      y6 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    have e18 : y1 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy1; simp [updX, h.r18]
    have q5 : y5 23 = BitVec.ofNat 64 k ∧ y5 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
      subst hy5; simp only [updX]; simp; rw [hc4 23 (by decide), hc4 18 (by decide)]; subst hy3; simp only [updX]
      simp; rw [hc2 23 (by decide), hc2 18 (by decide)]; exact ⟨e23, e18⟩
    exact ⟨by rw [hc6 23 (by decide)]; exact q5.1, by rw [hc6 24 (by decide)]; exact e24,
      by rw [hc6 18 (by decide)]; exact q5.2⟩
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  ihave ⟨%ps, %ht, Hps, Hk, Hcl⟩ := ty_read (S + 32#64) (k + 2) (by simpa using hk) $$ HT
  ihave ⟨Hf0, Hfc⟩ := bytesQ_read fb pc fi.fbP hpfb $$ HFB
  sl_step Hc with HFP
  all_goals try (first | (rw [g6.r2]; done) | (rw [g6.r2]; rfl))
  sl_step Hc
  sl_step Hc with Hfbp
  all_goals try (simp [updX]; done)
  sl_step Hc with Hcp
  all_goals try (simp [updX]; done)
  sl_step Hc with Hps
  all_goals try (first | (rw [g6.r2]; done) | (rw [g6.r2]; bv_omega))
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (simp [updX, q6.2.1]; done)
  have hw : BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD (k + 2) 0)) =
      BitVec.ofNat 64 (s.stype.getD (k + 2) 0) := by
    simp at ht; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hw]
  ihave HT := Hcl $$ Hps Hk
  sl_step Hc
  sl_regs y7 hy7
  have e10 : y7 10 = fi.codeP := by subst hy7; simp [updX]
  have e11 : y7 11 = fi.fbP := by subst hy7; simp [updX]
  have e12 : y7 12 = BitVec.ofNat 64 pc := by subst hy7; simp [updX]; exact g6.r25
  have SS := strategy_spec (x := y7) (f := f) (Φ := Φ) (dq1 := .discard) (dq2 := .own 1)
    (o := fi.fc.code.getD pc 0) (b := fb.getD pc 0) (i := i)
    (by subst hy7; simp [updX, g6.r0]) e12 (by rw [hfc]; rfl) (by unfold fbAt; rw [hfb])
  rw [e10, e11] at SS
  iapply SS $$ Hc Hb0 Hf0
  iintro - Hf0 %y8 %⟨hc8, hst⟩
  ihave HFB := Hfc $$ Hf0
  have ra : y7 1 &&& 18446744073709551614#64 = &jit_compile+0xc88#64 := by subst hy7; simp [updX]
  rw [ra]
  have g8 : JcB x y8 S fp pc := by
    have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
    exact g7.clob hc8
  have q8 : y8 23 = BitVec.ofNat 64 k ∧ y8 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
      y8 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc8 23 (by decide), hc8 24 (by decide), hc8 18 (by decide)]; subst hy7; simp [updX]
    exact ⟨q6.1, q6.2.2⟩
  have hsl := strategy_lt i pc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases c
  rotate_left
  · have n : strategy i pc ≠ S_ARRAY := by
      intro h1; apply c; rw [hst, h1, g8.r0]; rfl
    rw [if_neg n, exec_seG]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hsp
    all_goals try (rw [g8.r2]; done)
    sl_step Hc
    sl_regs y9 hy9
    have g9 : JcB x y9 S fp pc := by subst hy9; jcb; exact g8
    iapply w_put (i := i) (s := { s with buf := B0 }) (j := S + 32#64) (fp := fp) (dq := .own 1)
      (w := 0x20b3283#32)
      g9.r0 g9.r3 (by rw [g9.r2]; exact hS) hpm (by bv_omega) (by subst hy9; simp [updX, g8.r2])
      (by subst hy9; simp [updX]; try rfl) (by subst hy9; simp [updX]; try rfl) rfl (by simp; omega)
      $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP]
    · rw [g9.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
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
    iapply w_put (i := i) (s := { s with buf := B0 ++ [0x20b3283#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
      (w := 0x280e7#32)
      g11.r0 g11.r3 (by rw [g11.r2]; exact hS) hpm (by bv_omega) (by subst hy11; simp [updX, g10.r2])
      (by subst hy11; simp [updX]; try rfl) (by subst hy11; simp [updX]; try rfl) rfl (by simp; omega)
      $$ Hc HR HΦ [HG]
    · rw [g11.r2]; iexact HG
    iintro %y12 %hc12 HG
    have g12 := g11.clob hc12
    rw [g11.r2]
    simp only [exec_put]
    have e' : y12 23 = BitVec.ofNat 64 k ∧ y12 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y12 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
      rw [hc12 23 (by decide), hc12 24 (by decide), hc12 18 (by decide)]; subst hy11; simp only [updX]; simp
      rw [hc10 23 (by decide), hc10 24 (by decide), hc10 18 (by decide)]; subst hy9; simp only [updX]; simp
      exact q8
    unfold gbW jCore
    icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
    sl_step Hc with HFP
    all_goals try (rw [g12.r2]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hnl
    all_goals try (simp [updX]; done)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y13 hy13
    have g13 : JcB x y13 S fp pc := by subst hy13; jcb; exact g12
    have y13' : y13 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
      have e := off_bv (show fi.fc.nlocals + k < 2 ^ 20 by omega); simp at e
      subst hy13; simp only [updX]; simp; rw [e'.1]; exact e
    rw [show A0 = 10 from rfl]
    rw [show y8 23 <<< 2#6 = BitVec.ofNat 64 (4 * k) by rw [q8.1]; first | exact shl2_nat k | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega)]
    iapply se_tail (s := { s with buf := B0 ++ [0x20b3283#32] ++ [0x280e7#32] }) (fi := fi) (k := k) (rd := 10)
      g13 (by subst hy13; simp [updX, g12.r2]) (by subst hy13; simp [updX, g12.r0]; try rfl)
      (by subst hy13; simp [updX, g12.r0]; try rfl)
      y13' (by subst hy13; simp [updX, e'.1]) (by subst hy13; simp [updX, e'.2.1])
      (by subst hy13; simp [updX, e'.2.2]) (by decide) ht hfc
      (by simp; omega) (by omega) (by simp; omega) hS hpm
      $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP] Hsp [S24] H12 HPM HDE HFB K
    · unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
    · iexists _; iexact S24
  have hA : strategy i pc = S_ARRAY := by
    apply (bv8 hsl (by decide)).1; rw [← hst]; simp [g8.r0] at c; exact c
  rw [if_pos hA, exec_seA]
  sl_step Hc
  sl_step Hc
  sl_step Hc with S24
  all_goals try (first | (rw [g8.r2]; done) | (rw [g8.r2]; bv_omega))
  sl_step Hc
  sl_regs y9 hy9
  have g9 : JcB x y9 S fp pc := by subst hy9; jcb; exact g8
  have q9 : y9 23 = BitVec.ofNat 64 k ∧ y9 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y9 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy9; simp [updX]; exact q8
  iapply w_garr (i := i) (s := { s with buf := B0 }) (j := S + 32#64) (fp := fp) (dq := .own 1) (k := k)
    g9.r0 g9.r3 (by rw [g9.r2]; exact hS) hpm (by bv_omega) (by subst hy9; simp [updX, g8.r2])
    (by subst hy9; simp [updX]; exact q8.1) (by simp; omega) (by subst hy9; simp [updX]; try rfl) rfl
    (by simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP]
  · rw [g9.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
  iintro %y10 %hc10 HG
  have g10 := g9.clob hc10
  have q10 : y10 23 = BitVec.ofNat 64 k ∧ y10 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y10 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc10 23 (by decide), hc10 24 (by decide), hc10 18 (by decide)]; exact q9
  rw [g9.r2]
  have hkeep := guardArray_keep k i { s with buf := B0 }
  generalize (exec (guardArray A0 k) i { s with buf := B0 }).2 = s1 at hkeep ⊢
  simp only at hkeep
  obtain ⟨k1, k2, k3, k4, k5⟩ := hkeep
  sl_step Hc with Hsp
  all_goals try (rw [g10.r2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y11 hy11
  have g11 : JcB x y11 S fp pc := by subst hy11; jcb; exact g10
  have q11 : y11 23 = BitVec.ofNat 64 k ∧ y11 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y11 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy11; simp [updX]; exact q10
  iapply w_gint (i := i) (s := s1) (j := S + 32#64) (fp := fp) (dq := .own 1) (r := 11) (k := k + 1)
    g11.r0 g11.r3 (by rw [g11.r2]; exact hS) hpm (by bv_omega) (by subst hy11; simp [updX, g10.r2])
    (by subst hy11; simp [updX, g10.r0]; try rfl) (by subst hy11; simp [updX]) (by decide)
    (by omega) (by subst hy11; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g11.r2]; iexact HG
  iintro %y12 %hc12 HG
  have g12 := g11.clob hc12
  have q12 : y12 23 = BitVec.ofNat 64 k ∧ y12 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y12 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc12 23 (by decide), hc12 24 (by decide), hc12 18 (by decide)]; exact q11
  rw [g11.r2, show A1 = 11 from rfl]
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
  sl_regs y13 hy13
  have g13 : JcB x y13 S fp pc := by subst hy13; jcb; exact g12
  have q13 : y13 23 = BitVec.ofNat 64 k ∧ y13 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y13 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy13; simp [updX]; exact q12
  iapply w_put (i := i) (s := s2) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x456283#32)
    g13.r0 g13.r3 (by rw [g13.r2]; exact hS) hpm (by bv_omega) (by subst hy13; simp [updX, g12.r2])
    (by subst hy13; simp [updX]; try rfl) (by subst hy13; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g13.r2]; iexact HG
  iintro %y14 %hc14 HG
  have g14 := g13.clob hc14
  have q14 : y14 23 = BitVec.ofNat 64 k ∧ y14 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y14 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc14 23 (by decide), hc14 24 (by decide), hc14 18 (by decide)]; exact q13
  rw [g13.r2]
  simp only [exec_put]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y15 hy15
  have g15 : JcB x y15 S fp pc := by subst hy15; jcb; exact g14
  have q15 : y15 23 = BitVec.ofNat 64 k ∧ y15 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y15 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy15; simp [updX]; exact q14
  iapply w_put (i := i) (s := { s2 with buf := s2.buf ++ [0x456283#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x2059593#32)
    g15.r0 g15.r3 (by rw [g15.r2]; exact hS) hpm (by bv_omega) (by subst hy15; simp [updX, g14.r2])
    (by subst hy15; simp [updX]; try rfl) (by subst hy15; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g15.r2]; iexact HG
  iintro %y16 %hc16 HG
  have g16 := g15.clob hc16
  have q16 : y16 23 = BitVec.ofNat 64 k ∧ y16 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y16 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc16 23 (by decide), hc16 24 (by decide), hc16 18 (by decide)]; exact q15
  rw [g15.r2]
  simp only [exec_put]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y17 hy17
  have g17 : JcB x y17 S fp pc := by subst hy17; jcb; exact g16
  have q17 : y17 23 = BitVec.ofNat 64 k ∧ y17 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y17 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy17; simp [updX]; exact q16
  iapply w_put (i := i) (s := { s2 with buf := s2.buf ++ [0x456283#32] ++ [0x2059593#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x205d593#32)
    g17.r0 g17.r3 (by rw [g17.r2]; exact hS) hpm (by bv_omega) (by subst hy17; simp [updX, g16.r2])
    (by subst hy17; simp [updX]; try rfl) (by subst hy17; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g17.r2]; iexact HG
  iintro %y18 %hc18 HG
  have g18 := g17.clob hc18
  have q18 : y18 23 = BitVec.ofNat 64 k ∧ y18 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y18 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc18 23 (by decide), hc18 24 (by decide), hc18 18 (by decide)]; exact q17
  rw [g17.r2]
  simp only [exec_put]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y19 hy19
  have g19 : JcB x y19 S fp pc := by subst hy19; jcb; exact g18
  have q19 : y19 23 = BitVec.ofNat 64 k ∧ y19 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y19 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy19; simp [updX]; exact q18
  iapply w_deopt (i := i) (s := { s2 with buf := s2.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (f3 := 7) (rs1 := 11) (rs2 := 5)
    g19.r0 g19.r3 (by rw [g19.r2]; exact hS) hpm (by bv_omega) (by subst hy19; simp [updX, g18.r2])
    (by subst hy19; simp [updX, g18.r0]; try rfl) (by subst hy19; simp [updX, g18.r0]; try rfl)
    (by subst hy19; simp [updX, g18.r0]; try rfl) (by decide) (by decide) (by decide)
    (by subst hy19; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g19.r2]; iexact HG
  iintro %y20 %hc20 HG
  have g20 := g19.clob hc20
  have q20 : y20 23 = BitVec.ofNat 64 k ∧ y20 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y20 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc20 23 (by decide), hc20 24 (by decide), hc20 18 (by decide)]; exact q19
  rw [g19.r2]
  have dk1 := deoptIf_keep 7 11 5 i { s2 with buf := s2.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }
  have dk2 := deoptIf_keep' 7 11 5 i { s2 with buf := s2.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }
  generalize (exec (deoptIf 7 11 5) i { s2 with buf := s2.buf ++ [0x456283#32] ++ [0x2059593#32] ++ [0x205d593#32] }).2 = s3 at dk1 dk2 ⊢
  simp only [List.length_append, List.length_cons, List.length_nil] at dk1 dk2
  obtain ⟨d1, d2, d3⟩ := dk1
  obtain ⟨d4, d5⟩ := dk2
  unfold seP2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y21 hy21
  have g21 : JcB x y21 S fp pc := by subst hy21; jcb; exact g20
  have q21 : y21 23 = BitVec.ofNat 64 k ∧ y21 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y21 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy21; simp [updX]; exact q20
  iapply w_put (i := i) (s := s3) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x1053283#32)
    g21.r0 g21.r3 (by rw [g21.r2]; exact hS) hpm (by bv_omega) (by subst hy21; simp [updX, g20.r2])
    (by subst hy21; simp [updX]; try rfl) (by subst hy21; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g21.r2]; iexact HG
  iintro %y22 %hc22 HG
  have g22 := g21.clob hc22
  have q22 : y22 23 = BitVec.ofNat 64 k ∧ y22 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y22 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc22 23 (by decide), hc22 24 (by decide), hc22 18 (by decide)]; exact q21
  rw [g21.r2]
  simp only [exec_put]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y23 hy23
  have g23 : JcB x y23 S fp pc := by subst hy23; jcb; exact g22
  have q23 : y23 23 = BitVec.ofNat 64 k ∧ y23 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y23 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy23; simp [updX]; exact q22
  iapply w_put (i := i) (s := { s3 with buf := s3.buf ++ [0x1053283#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x359593#32)
    g23.r0 g23.r3 (by rw [g23.r2]; exact hS) hpm (by bv_omega) (by subst hy23; simp [updX, g22.r2])
    (by subst hy23; simp [updX]; try rfl) (by subst hy23; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g23.r2]; iexact HG
  iintro %y24 %hc24 HG
  have g24 := g23.clob hc24
  have q24 : y24 23 = BitVec.ofNat 64 k ∧ y24 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y24 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc24 23 (by decide), hc24 24 (by decide), hc24 18 (by decide)]; exact q23
  rw [g23.r2]
  simp only [exec_put]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y25 hy25
  have g25 : JcB x y25 S fp pc := by subst hy25; jcb; exact g24
  have q25 : y25 23 = BitVec.ofNat 64 k ∧ y25 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y25 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy25; simp [updX]; exact q24
  iapply w_put (i := i) (s := { s3 with buf := s3.buf ++ [0x1053283#32] ++ [0x359593#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0xb282b3#32)
    g25.r0 g25.r3 (by rw [g25.r2]; exact hS) hpm (by bv_omega) (by subst hy25; simp [updX, g24.r2])
    (by subst hy25; simp [updX]; try rfl) (by subst hy25; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g25.r2]; iexact HG
  iintro %y26 %hc26 HG
  have g26 := g25.clob hc26
  have q26 : y26 23 = BitVec.ofNat 64 k ∧ y26 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y26 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc26 23 (by decide), hc26 24 (by decide), hc26 18 (by decide)]; exact q25
  rw [g25.r2]
  simp only [exec_put]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y27 hy27
  have g27 : JcB x y27 S fp pc := by subst hy27; jcb; exact g26
  have q27 : y27 23 = BitVec.ofNat 64 k ∧ y27 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y27 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by subst hy27; simp [updX]; exact q26
  iapply w_put (i := i) (s := { s3 with buf := s3.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0xc2b023#32)
    g27.r0 g27.r3 (by rw [g27.r2]; exact hS) hpm (by bv_omega) (by subst hy27; simp [updX, g26.r2])
    (by subst hy27; simp [updX]; try rfl) (by subst hy27; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g27.r2]; iexact HG
  iintro %y28 %hc28 HG
  have g28 := g27.clob hc28
  have q28 : y28 23 = BitVec.ofNat 64 k ∧ y28 24 = BitVec.ofNat 64 (s.stype.getD (k + 2) 0) ∧
        y28 18 = BitVec.ofNat 64 (pc + opSize Op.SET_ELEM) := by
    rw [hc28 23 (by decide), hc28 24 (by decide), hc28 18 (by decide)]; exact q27
  rw [g27.r2]
  simp only [exec_put]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  sl_step Hc with HFP
  all_goals try (rw [g28.r2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try (simp [updX]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y29 hy29
  have g29 : JcB x y29 S fp pc := by subst hy29; jcb; exact g28
  have y13 : y29 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
    have e := off_bv (show fi.fc.nlocals + k < 2 ^ 20 by omega); simp at e
    subst hy29; simp only [updX]; simp; rw [q28.1]; exact e
  rw [show A2 = 12 from rfl]
  rw [show y8 23 <<< 2#6 = BitVec.ofNat 64 (4 * k) by rw [q8.1]; first | exact shl2_nat k | (apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega)]
  iapply se_tailA (s := { s3 with buf := s3.buf ++ [0x1053283#32] ++ [0x359593#32] ++ [0xb282b3#32] ++ [0xc2b023#32] })
    (fi := fi) (k := k) (rd := 12)
    g29 (by subst hy29; simp [updX, g28.r2]) (by subst hy29; simp [updX, g28.r0]; try rfl)
    (by subst hy29; simp [updX, g28.r0]; try rfl)
    y13 (by subst hy29; simp [updX, q28.1]) (by subst hy29; simp [updX, q28.2.1])
    (by subst hy29; simp [updX, q28.2.2]) (by decide) ht hfc
    (by simp; omega) (by omega) (by simp; omega) hS hpm
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP] S24 [Hsp] H12 [HPM] [HDE] HFB K
  · unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
  · iexists _; iexact Hsp
  · simp only; rw [d1, k6, k1]; iexact HPM
  · simp only; rw [d2, d3, k7, k8, k2, k3]; iexact HDE

