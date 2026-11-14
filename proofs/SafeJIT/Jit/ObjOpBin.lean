import SafeJIT.Jit.Intf.ObjOpBin
import SafeJIT.Jit.Intf.IcCheckBin
import SafeJIT.Jit.Intf.JcOps

set_option linter.unusedSectionVars false

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem OoR.clob {x y y' : Nat → BitVec 64} {vs : List (Nat × BitVec 64)} (h : OoR x y vs)
    (hc : Clobbers y y' callerSaved) (hv : ∀ p ∈ vs, p.1 ∉ callerSaved) : OoR x y' vs :=
  ⟨by rw [hc 0 (by decide)]; exact h.r0, by rw [hc 3 (by decide)]; exact h.r3,
   by rw [hc 2 (by decide)]; exact h.r2, by rw [hc 8 (by decide)]; exact h.r8,
   fun p hp => by rw [hc p.1 (hv p hp)]; exact h.vs p hp,
   fun j h1 h2 => by rw [hc j h1]; exact h.ro j h1 h2⟩

example (x y : Nat → BitVec 64) (a b c : BitVec 64) (g : OoR x y [(9, a), (19, b)]) :
    OoR x (updX (updX (updX y 10 c) 19 c) 11 a) [(19, c), (9, a)] := by
  oor g

example (x y y' : Nat → BitVec 64) (a b : BitVec 64) (g : OoR x y [(9, a), (19, b)]) (hc : Clobbers y y' callerSaved) :
    OoR x y' [(9, a), (19, b)] := g.clob hc (by simp [callerSaved])

variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ic_check_bin.Stmt]
variable [Holds SafeJIT.Jit.li_bin.Stmt]
variable [Holds SafeJIT.Jit.w_ldstack.Stmt]
variable [Holds SafeJIT.Jit.w_patch.Stmt]
variable [Holds SafeJIT.Jit.w_put.Stmt]
variable [Holds SafeJIT.Jit.w_sdx.Stmt]
variable [Holds SafeJIT.Jit.wp_ldx.Stmt]
variable [Holds SafeJIT.Jit.wp_li.Stmt]
variable [Holds SafeJIT.Jit.wp_sdx.Stmt]
set_option maxHeartbeats 8000000 in
/-- `LI` of any 64-bit value from `gen_obj_op`'s body: its 48 slots are the 46 of `gbW` and 2 more. -/
theorem w_li48 {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {rd : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 rd) (hrd : rd < 32)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (y 2 - 384) 2 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ slots (y 2 - 384) 2 -∗
        gbW os j fp dq (y 2) (exec (LI rd (y 12).toInt) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&LI#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hx HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 46 (by omg) $$ HW
  ihave Hs := (slots_split (a := y 2 - 384) (b := y 2 - 368) 2 46 (by bv_omega)).2 $$ [Hx Hs]
  · isplitl [Hx]
    · iexact Hx
    · iapply slots_mv (by bv_omega) $$ Hs
  have hx1 := BitVec.le_toInt (y 12)
  have hx2 := BitVec.toInt_lt (x := y 12)
  simp only [Nat.add_one_sub_one] at hx1 hx2
  iapply li_bin 3 (by omg) y f os Φ pm s.buf rd hy0 hy3 hsp hpm
    (by rw [h10]; exact hj) hrd h11 (by omg) (by omg) $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
  · iapply slots_mvk (by simp only [liN]; bv_omega) (by rfl) $$ Hs
  · rw [h10]; iexact HJ
  iintro %y' %L %⟨hc, hE, -⟩ Hs Hos HS He HA HJ
  rw [h1, hP]
  ihave ⟨Hx, Hs⟩ := (slots_split (a := y 2 - 384) (b := y 2 - 368) 2 46 (by bv_omega)).1 $$ [Hs]
  · iapply slots_mvk (by simp only [liN]; bv_omega) (by rfl) $$ Hs
  iapply K $$ %y' %hc Hx
  rw [hE i s, h10]
  iapply gbW_close 46 (by omg)
  iframe Hos HS He HA HJ HF HG HT HX Hfn Hs1
  iapply slots_mv (by bv_omega) $$ Hs

set_option maxHeartbeats 8000000 in
/-- `gen_ic_check(j, sp)` from `gen_obj_op`'s body. -/
theorem w_icc {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {s : JS}
    {j fp : Addr} {dq : DFrac} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = y 2)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 12 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      word4 (y 2) -∗ word4 (y 2 + 4#64) -∗ word4 (y 2 + 8#64) -∗
      (∀ y', ⌜Clobbers y y' callerSaved ∧ y' 10 = 3#64⌝ -∗
        gbW os j fp dq (y 2) { s with buf := s.buf ++ icW } -∗
        ptsN (y 2) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.buf.length + 2)) -∗
        ptsN (y 2 + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.buf.length + 7)) -∗
        ptsN (y 2 + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (s.buf.length + 10)) -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_ic_check#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW M0 M1 M2 K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 28 (by omg) $$ HW
  iapply ic_check_bin (x := y) (ws := s.buf) hy0 hy3 hsp hpm (by rw [h10]; exact hj) h11 (by omg) hl
    $$ Hc HR HΦ [Hs] Hos HS He HA [HJ] M0 M1 M2
  · iapply slots_mv (by bv_omega) $$ Hs
  · rw [h10]; iexact HJ
  iintro %y' %hc Hs Hos HS He HA HJ M0 M1 M2
  rw [h1, hP]
  iapply K $$ %y' %hc [Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1] M0 M1 M2
  iapply gbW_close 28 (by omg)
  rw [h10]
  iframe Hos HS He HA HJ HF HG HT HX Hfn Hs1
  iapply slots_mv (by bv_omega) $$ Hs

set_option maxHeartbeats 8000000 in
spec_holds w_oput := by
  iintro #Hc #HR #HΦ HW K
  rw [ooW, ← g.r2]
  iapply w_put (i := i) g.r0 g.r3 (g.sp hsp) hpm hj h10 h11 h1 hP hl $$ Hc HR HΦ HW
  iintro %z %hc HW
  iapply K $$ %z %(g.clob hc hv)
  rw [ooW, ← g.r2]; iexact HW

set_option maxHeartbeats 8000000 in
spec_holds w_opatch := by
  iintro #Hc HW K
  rw [ooW, ← g.r2]
  iapply w_patch (i := i) g.r0 hj h10 h11 h12 hat ht h1 hP $$ Hc HW
  iintro %z %hc HW
  iapply K $$ %z %(g.clob hc hv)
  rw [ooW, ← g.r2]; iexact HW

set_option maxHeartbeats 8000000 in
spec_holds w_osdx := by
  iintro #Hc #HR #HΦ HW K
  rw [ooW, ← g.r2]
  iapply w_sdx (i := i) g.r0 g.r3 (g.sp hsp) hpm hj h10 h11 h12 h13 hrd hb ho1 ho2 h1 hP hl $$ Hc HR HΦ HW
  iintro %z %hc HW
  iapply K $$ %z %(g.clob hc hv)
  rw [ooW, ← g.r2]; iexact HW

set_option maxHeartbeats 8000000 in
spec_holds w_oldst := by
  iintro #Hc #HR #HΦ #Hnl HW K
  rw [ooW, ← g.r2]
  iapply w_ldstack (i := i) g.r0 g.r3 (g.sp hsp) hpm hj hfp h10 h11 h12 hrd hn h1 hP hl $$ Hc HR HΦ Hnl HW
  iintro %z %hc HW
  iapply K $$ %z %(g.clob hc hv)
  rw [ooW, ← g.r2]; iexact HW

set_option maxHeartbeats 8000000 in
spec_holds w_oli := by
  simp only [ooW]; rw [show x 2 - 464 = y 2 - 384 by rw [g.r2]; bv_omega, ← g.r2]
  iintro #Hc #HR #HΦ Hx HW K
  iapply w_li48 (i := i) g.r0 g.r3 (g.sp hsp) hpm hj h10 h11 hrd h1 hP hl $$ Hc HR HΦ Hx HW
  iintro %z %hc Hx HW
  iapply K $$ %z %(g.clob hc hv) Hx HW

set_option maxHeartbeats 8000000 in
spec_holds w_oicc := by
  simp only [ooW]; rw [show x 2 - 76 = y 2 + 4#64 by rw [g.r2]; bv_omega, show x 2 - 72 = y 2 + 8#64 by rw [g.r2]; bv_omega,
    ← g.r2]
  iintro #Hc #HR #HΦ HW M0 M1 M2 K
  iapply w_icc g.r0 g.r3 (g.sp hsp) hpm hj h10 (by rw [h11, g.r2]) h1 hP hl $$ Hc HR HΦ HW M0 M1 M2
  iintro %z %⟨hc, hz⟩ HW M0 M1 M2
  iapply K $$ %z %⟨g.clob hc hv, hz⟩ HW M0 M1 M2

/-- Ten cells of `gen_obj_op`'s frame back into `slots`. -/
theorem oo_cells {a : Addr} {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : BitVec 64} :
    ptsN (a - 80) (.own 1) rwPerm 8 w0 ∗ ptsN (a - 72) (.own 1) rwPerm 8 w1 ∗ ptsN (a - 64) (.own 1) rwPerm 8 w2 ∗
    ptsN (a - 56) (.own 1) rwPerm 8 w3 ∗ ptsN (a - 48) (.own 1) rwPerm 8 w4 ∗ ptsN (a - 40) (.own 1) rwPerm 8 w5 ∗
    ptsN (a - 32) (.own 1) rwPerm 8 w6 ∗ ptsN (a - 24) (.own 1) rwPerm 8 w7 ∗ ptsN (a - 16) (.own 1) rwPerm 8 w8 ∗
    ptsN (a - 8) (.own 1) rwPerm 8 w9 ⊢ slots (a - 80) 10 := by
  iintro ⟨F0, F1, F2, F3, F4, F5, F6, F7, F8, F9⟩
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
  simp only [slots]; iempintro

theorem exec_callHelper8 (i : JIn) (s : JS) :
    (exec (callHelper H_NEW_OBJECT) i s).2 = (exec (put 0x280e7#32) i (exec (put 0x40b3283#32) i s).2).2 := by
  simp only [callHelper, exec_bind, LD, JALR, exec_put]; rfl

set_option maxHeartbeats 8000000 in

spec_holds oo_new := by
  iintro #Hc #HR #HΦ #Hnl HW H2 H5 F19 H2b F8 F1 K
  rw [exec_bind, exec_callHelper8]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have hv : OoV [(19, BitVec.ofNat 64 d), (9, x 9), (18, x 18), (20, x 20), (21, x 21), (22, x 22)] := by
    simp [OoV, callerSaved]
  iapply w_oput (i := i) (w := 0x40b3283#32) (by subst hy1; oor g) hv hsp hpm hj (by subst hy1; simp [updX, h10])
    (by subst hy1; sl_simp) (by subst hy1; simp [updX]; rfl) rfl (by omg) $$ Hc HR HΦ HW
  iintro %y2 %g2 HW
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : OoR x y3 [(19, BitVec.ofNat 64 d), (9, x 9), (18, x 18), (20, x 20), (21, x 21), (22, x 22)] := by
    subst hy3; oor g2
  iapply w_oput (i := i) (w := 0x280e7#32) g3 hv hsp hpm hj (by subst hy3; simp [updX, g2.r8])
    (by subst hy3; sl_simp) (by subst hy3; simp [updX]; rfl) rfl (by simp; omega) $$ Hc HR HΦ HW
  iintro %y4 %g4 HW
  ihave ⟨Hfn, HWc⟩ := gbW_fn $$ HW
  sl_step Hc with Hfn
  all_goals try first | exact g4.r8 | (rw [g4.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have y13 : y5 13 = BitVec.ofInt 64 (((i.fc.nlocals : Int) + (d : Int)) * 8) := by
    subst hy5; sl_simp
    rw [g4.vs (19, BitVec.ofNat 64 d) (by simp), BitVec.add_comm, off_bv hn]
  iapply w_osdx (i := i) (rd := 10) (base := 9) (by subst hy5; oor g4) hv hsp hpm hj
    (by subst hy5; simp [updX, g4.r8]) (by subst hy5; simp [updX, g4.r0])
    (by subst hy5; simp [updX, g4.r0]) y13 (by decide) (by decide) (by omg) (by omg)
    (by subst hy5; simp [updX]; rfl) rfl (s := (exec (put 0x280e7#32) i (exec (put 0x40b3283#32) i s).2).2)
    (by simp; omega) $$ Hc HR HΦ [HWc Hfn]
  · iapply HWc $$ Hfn
  iintro %y6 %g6 HW
  rw [exec_SDX (show 10 < 32 by decide) (show 9 < 32 by decide) _ (by omg) (by omg)]
  unfold ooW gbW jCore
  icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (x 10) d 0 (by simpa using hk)
    (by omg) $$ HT
  have e19 : y6 19 = BitVec.ofNat 64 d := g6.vs (19, BitVec.ofNat 64 d) (by simp)
  sl_step Hc with Hps
  all_goals try first | exact g6.r8 | (rw [g6.r8]; done) | (rw [g6.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [e19]; rfl)
  sl_step Hc with Hpq
  all_goals try first | exact g6.r8 | (rw [g6.r8]; done) | (rw [g6.r8]; bv_omega)
  have z2 := g6.r2
  sl_step Hc with F1
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc with F8
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc
  sl_step Hc
  have hsh : y6 19 <<< 2#6 = BitVec.ofNat 64 (4 * d) := by
    rw [e19]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc with Hw4
  all_goals try (rw [hsh])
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
    by_cases a19 : j = 19; · subst a19; simp [updX]
    have a14 : j ≠ 14 := by intro e; subst e; exact hj (by decide)
    have a15 : j ≠ 15 := by intro e; subst e; exact hj (by decide)
    simp only [updX, a1, a2, a8, a19, a14, a15, false_and, if_false]
    by_cases a9 : j = 9; · subst a9; exact g6.vs (9, x 9) (by simp)
    by_cases a18 : j = 18; · subst a18; exact g6.vs (18, x 18) (by simp)
    by_cases a20 : j = 20; · subst a20; exact g6.vs (20, x 20) (by simp)
    by_cases a21 : j = 21; · subst a21; exact g6.vs (21, x 21) (by simp)
    by_cases a22 : j = 22; · subst a22; exact g6.vs (22, x 22) (by simp)
    exact g6.ro j hj (by simp [ooSaved]; omega)
  have hw : BitVec.extractLsb' 0 32 (y6 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g6.r0]; decide
  have hb : BitVec.extractLsb' 0 8 (y6 0) = 0#8 := by rw [g6.r0]; rfl
  rw [hw, hb]
  ihave HT := Hcl $$ Hps Hk Hpq Hw4
  rw [exec_storeStack (show A0 < 32 by decide) (d : Int) _ (by omg) (by omg)]
  unfold gbK
  iapply K $$ Hfn %z %ey [Hs H2 H5 H2b F1 F8 F19] Hos HS He HA [HJ HF HG HT] HX
  · iapply oo_close; iframe H2
    isplitl [Hs]; · iapply slots_mv (by bv_omega) $$ Hs
    iapply (slots_split (a := x 2 - 80) (b := x 2 - 40) 5 5 (by bv_omega)).2; iframe H5
    iapply slots_succ.2; isplitl [F19]; · iexists _; iexact F19
    iapply (slots_split (a := x 2 - 40 + 8) (b := x 2 - 16) 2 2 (by bv_omega)).2
    isplitl [H2b]; · iapply slots_mv (by bv_omega) $$ H2b
    iapply slots_succ.2; isplitl [F8]; · iexists _; iexact F8
    iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
    simp only [slots]; iempintro
  · unfold jCore; simp only [Int.toNat_natCast]; rw [show AT_UNKNOWN = 0 from rfl]; iframe HF HG HT
    rw [show S1 = 9 from rfl]; try rw [show A0 = 10 from rfl]
    iexact HJ

omit G in
theorem m3_val (n : Nat) (h1 : 1 ≤ n) (h : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n + 18446744073709551615#64))))
      = BitVec.ofNat 64 (n - 1) := by
  have e : ∀ b : BitVec 64, BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 18446744073709551615#64)))
      = BitVec.extractLsb' 0 32 b - 1 := by
    intro b; bv_decide
  rw [e, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) - 1 = BitVec.ofNat 32 (n - 1) by
    apply BitVec.eq_of_toNat_eq; simp; omega]
  exact sext_ofNat (by omg)

set_option maxHeartbeats 16000000 in

spec_holds oo_get := by
  iintro #Hc #HR #HΦ #Hnl #Hcp #Hics #Hb1 #Hb2 HW H2 Hm F22 F21 F20 F19 S2 F9 F8 F1 K
  rw [exec_genGetProp]; simp only []
  rw [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega, show A0 = 10 from rfl, show A1 = 11 from rfl]
  have hv : OoV [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (18, x 18)] := by
    simp [OoV, callerSaved]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  iapply w_oldst (i := i) (rd := 10) (k := k) (by subst hy1; oor g) hv hsp hpm hj hfp
    (by subst hy1; simp [updX, h10]) (by subst hy1; simp [updX, g.r0])
    (by subst hy1; simp [updX]; exact g.vs (22, BitVec.ofNat 64 k) (by simp)) (by decide) hn
    (by subst hy1; simp [updX]; rfl) rfl (by omg) $$ Hc HR HΦ Hnl HW
  iintro %y2 %g2 HW
  ihave ⟨Hfn, HWc⟩ := gbW_fn $$ HW
  sl_step Hc with Hfn
  all_goals try first | exact g2.r8 | (rw [g2.r8]; done) | (rw [g2.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hcp
  sl_step Hc with Hics
  sl_step Hc
  have e9 : y2 9 = BitVec.ofNat 64 (pc + 1) := g2.vs (9, BitVec.ofNat 64 (pc + 1)) (by simp)
  sl_step Hc with Hb2
  all_goals try (rw [e9]; bv_omega)
  sl_step Hc with Hb1
  all_goals try (rw [e9]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have e12 : y3 12 = i.ics + BitVec.ofNat 64 (IC_SIZE * i.fc.u16 (pc + 1)) := by
    have := ic_bv i.ics i.fc (pc + 1); simp only [show pc + 1 + 1 = pc + 2 from rfl] at this
    rw [← this]; subst hy3; simp [updX]
  rw [show icAddr i pc = (y3 12).toInt by rw [e12]; rfl]
  have l1 := ldst_len (i := i) 10 k (by decide) hn s
  iapply w_oli (i := i) (s := (exec (loadStack 10 (k : Int)) i s).2) (rd := 11) (by subst hy3; oor g2) hv hsp hpm hj
    (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX, g2.r0]) (by decide)
    (by subst hy3; simp [updX]; rfl) rfl (by omg) $$ Hc HR HΦ H2 [HWc Hfn]
  · iapply HWc $$ Hfn
  iintro %y4 %g4 H2 HW
  ihave ⟨M0, M1, M2, M3⟩ := miss_open (b := x 2 - 76) (c := x 2 - 72) (e := x 2 - 68) (by bv_omega) (by bv_omega)
    (by bv_omega) $$ Hm
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have l2 := li_len (i := i) 11 (by decide) (y3 12) (exec (loadStack 10 (k : Int)) i s).2
  iapply w_oicc (s := (exec (LI 11 (y3 12).toInt) i (exec (loadStack 10 (k : Int)) i s).2).2)
    (by subst hy5; oor g4) hv hsp hpm hj (by subst hy5; simp [updX, g4.r8])
    (by subst hy5; simp [updX, g4.r2]) (by subst hy5; simp [updX]; rfl) rfl (by omg) $$ Hc HR HΦ HW M0 M1 M2
  iintro %y6 %⟨g6, y610⟩ HW M0 M1 M2
  have lS2 : (exec (LI 11 (y3 12).toInt) i (exec (loadStack 10 (k : Int)) i s).2).2.buf.length + 49 < 2 ^ 28 := by
    omega
  have t2 : (exec (LI 11 (y3 12).toInt) i (exec (loadStack 10 (k : Int)) i s).2).2.stype = s.stype := by
    rw [li_st _ (by decide), ldst_st _ _ (by decide) hn]
  clear l1 l2
  generalize (exec (LI 11 (y3 12).toInt) i (exec (loadStack 10 (k : Int)) i s).2).2 = S2 at *
  generalize eL : S2.buf.length = L at *
  generalize eS3 : ({ S2 with buf := S2.buf ++ icW } : JS) = S3 at *
  have l3 : S3.buf.length = L + 11 := by rw [← eS3, ← eL]; simp [icW]
  have hv2 : OoV [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (18, x 18),
      (19, 3#64)] := by simp [OoV, callerSaved]
  iterate 5 sl_step Hc
  sl_regs y7 hy7
  simp only [y610] at hy7
  have g7 : OoR x y7 [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (18, x 18),
      (19, 3#64)] := by subst hy7; oor g6
  iapply w_oput (i := i) (s := S3) (w := 0x85b683#32) g7 hv2 hsp hpm hj (by subst hy7; simp [updX, g6.r8])
    (by subst hy7; sl_simp) (by subst hy7; simp [updX]; rfl) rfl (by omg) $$ Hc HR HΦ HW
  iintro %y8 %g8 HW
  generalize eS4 : (exec (put 0x85b683#32) i S3).2 = S4 at *
  have l4 : S4.buf.length = L + 12 := by rw [← eS4]; simp [l3]
  iterate 4 sl_step Hc
  sl_regs y9 hy9
  iapply w_oput (i := i) (s := S4) (w := 0x69063#32) (by subst hy9; oor g8) hv2 hsp hpm hj
    (by subst hy9; simp [updX, g8.r8]) (by subst hy9; sl_simp) (by subst hy9; simp [updX]; rfl) rfl (by omg)
    $$ Hc HR HΦ HW
  iintro %y10 %g10 HW
  generalize eS5 : (exec (put 0x69063#32) i S4).2 = S5 at *
  have l5 : S5.buf.length = L + 13 := by rw [← eS5]; simp [l4]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try first | exact g10.r8 | (rw [g10.r8]; done) | (rw [g10.r8]; bv_omega)
  have e19 : y10 19 = 3#64 := g10.vs (19, 3#64) (by simp)
  icases M3 with ⟨%w3, M3⟩
  iterate 5 sl_step Hc
  sl_step Hc with M3
  all_goals try (rw [e19, g10.r2]; bv_omega)
  iterate 3 sl_step Hc
  sl_regs y11 hy11
  case haa => rw [e19, g10.r2]; bv_decide
  ispecialize HW $$ HL
  iapply w_oput (i := i) (s := S5) (w := 0x145e683#32) (by subst hy11; oor g10) hv2 hsp hpm hj
    (by subst hy11; simp [updX, g10.r8]) (by subst hy11; sl_simp) (by subst hy11; simp [updX]; rfl) rfl (by omg)
    $$ Hc HR HΦ HW
  iintro %y12 %g12 HW
  generalize eS6 : (exec (put 0x145e683#32) i S5).2 = S6 at *
  have l6 : S6.buf.length = L + 14 := by rw [← eS6]; simp [l5]
  iterate 4 sl_step Hc
  sl_regs y13 hy13
  iapply w_oput (i := i) (s := S6) (w := 0x102b283#32) (by subst hy13; oor g12) hv2 hsp hpm hj
    (by subst hy13; simp [updX, g12.r8]) (by subst hy13; sl_simp) (by subst hy13; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y14 %g14 HW
  generalize eS7 : (exec (put 0x102b283#32) i S6).2 = S7 at *
  have l7 : S7.buf.length = L + 15 := by rw [← eS7]; simp [l6]
  iterate 4 sl_step Hc
  sl_regs y15 hy15
  iapply w_oput (i := i) (s := S7) (w := 0x369693#32) (by subst hy15; oor g14) hv2 hsp hpm hj
    (by subst hy15; simp [updX, g14.r8]) (by subst hy15; sl_simp) (by subst hy15; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y16 %g16 HW
  generalize eS8 : (exec (put 0x369693#32) i S7).2 = S8 at *
  have l8 : S8.buf.length = L + 16 := by rw [← eS8]; simp [l7]
  iterate 4 sl_step Hc
  sl_regs y17 hy17
  iapply w_oput (i := i) (s := S8) (w := 0xd282b3#32) (by subst hy17; oor g16) hv2 hsp hpm hj
    (by subst hy17; simp [updX, g16.r8]) (by subst hy17; sl_simp) (by subst hy17; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y18 %g18 HW
  generalize eS9 : (exec (put 0xd282b3#32) i S8).2 = S9 at *
  have l9 : S9.buf.length = L + 17 := by rw [← eS9]; simp [l8]
  iterate 4 sl_step Hc
  sl_regs y19 hy19
  iapply w_oput (i := i) (s := S9) (w := 0x2b503#32) (by subst hy19; oor g18) hv2 hsp hpm hj
    (by subst hy19; simp [updX, g18.r8]) (by subst hy19; sl_simp) (by subst hy19; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y20 %g20 HW
  generalize eS10 : (exec (put 0x2b503#32) i S9).2 = S10 at *
  have l10 : S10.buf.length = L + 18 := by rw [← eS10]; simp [l9]
  iterate 3 sl_step Hc
  sl_regs y21 hy21
  iapply w_oput (i := i) (s := S10) (w := 111#32) (by subst hy21; oor g20) hv2 hsp hpm hj
    (by subst hy21; simp [updX, g20.r8]) (by subst hy21; simp [updX, g20.r0]) (by subst hy21; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y22 %g22 HW
  generalize eS11 : (exec (put 111#32) i S10).2 = S11 at *
  have l11 : S11.buf.length = L + 19 := by rw [← eS11]; simp [l10]
  have e19' : y22 19 = 3#64 := g22.vs (19, 3#64) (by simp)
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try first | exact g22.r8 | (rw [g22.r8]; done) | (rw [g22.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  rw [e19', g22.r0, m2_val S11.buf.length (by omg) (by omg), sext_ofNat (by omg), l11]
  simp only [show (3#64).slt 0 = false by decide, Bool.false_eq_true, if_false]
  ihave ⟨⟨%v2, P2⟩, -⟩ := slots_succ.1 $$ S2
  sl_step Hc
  sl_step Hc with M0
  all_goals try first | exact g22.r2 | (rw [g22.r2]; bv_omega)
  sl_step Hc with P2
  all_goals try first | exact g22.r2 | (rw [g22.r2]; bv_omega)
  iterate 4 sl_step Hc
  sl_regs y23 hy23
  rw [g22.r0, g22.r2] at hy23
  have g23 : OoR x y23 [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (19, 3#64), (21, BitVec.ofNat 64 (L + 18)),
      (18, 1#64), (9, x 2 - 80)] := by subst hy23; oor g22
  ispecialize HW $$ HL
  iapply w_opatch (i := i) (s := S11) (at_ := L + 2) (t := L + 19) g23 (by simp [OoV, callerSaved]) hj
    (by subst hy23; simp [updX, g22.r8]) (by subst hy23; simp [updX]; exact sext_ofNat (by omg))
    (by subst hy23; simp [updX]; exact sext_ofNat (by omg)) (by omg) (by omg)
    (by subst hy23; simp [updX]; rfl) rfl $$ Hc HW
  iintro %y24 %g24 HW
  generalize eS12 : (exec (patchTo (L + 2) (L + 19)) i S11).2 = S12 at *
  have l12 : S12.buf.length = L + 19 := by rw [← eS12]; simp [l11]
  sl_step Hc
  sl_step Hc
  rw [g24.vs (19, 3#64) (by simp), g24.vs (18, 1#64) (by simp)]
  simp only [show (3#64).slt 1#64 = false by decide, Bool.false_eq_true, if_false]
  rw [g24.vs (9, x 2 - 80) (by simp)]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with M1
  all_goals try bv_omega
  sl_step Hc with HL
  all_goals try first | exact g24.r8 | (rw [g24.r8]; done) | (rw [g24.r8]; bv_omega)
  iterate 3 sl_step Hc
  sl_regs y25 hy25
  rw [g24.vs (18, 1#64) (by simp)] at hy25
  have g25 : OoR x y25 [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (19, 3#64), (21, BitVec.ofNat 64 (L + 18)),
      (18, 2#64), (9, x 2 - 80 + 4#64)] := by subst hy25; oor g24
  ispecialize HW $$ HL
  iapply w_opatch (i := i) (s := S12) (at_ := L + 7) (t := L + 19) g25 (by simp [OoV, callerSaved]) hj
    (by subst hy25; simp [updX, g24.r8]) (by subst hy25; simp [updX]; exact sext_ofNat (by omg))
    (by subst hy25; simp [updX, l12]; exact sext_ofNat (by omg)) (by omg) (by omg)
    (by subst hy25; simp [updX]; rfl) rfl $$ Hc HW
  iintro %y26 %g26 HW
  generalize eS13 : (exec (patchTo (L + 7) (L + 19)) i S12).2 = S13 at *
  have l13 : S13.buf.length = L + 19 := by rw [← eS13]; simp [l12]
  sl_step Hc
  sl_step Hc
  rw [g26.vs (19, 3#64) (by simp), g26.vs (18, 2#64) (by simp)]
  simp only [show (3#64).slt 2#64 = false by decide, Bool.not_false, if_true]
  rw [g26.vs (9, x 2 - 80 + 4#64) (by simp)]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with M2
  all_goals try bv_omega
  sl_step Hc with HL
  all_goals try first | exact g26.r8 | (rw [g26.r8]; done) | (rw [g26.r8]; bv_omega)
  iterate 3 sl_step Hc
  sl_regs y27 hy27
  rw [g26.vs (18, 2#64) (by simp)] at hy27
  have g27 : OoR x y27 [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (19, 3#64), (21, BitVec.ofNat 64 (L + 18)),
      (18, 3#64), (9, x 2 - 80 + 4#64 + 4#64)] := by subst hy27; oor g26
  ispecialize HW $$ HL
  iapply w_opatch (i := i) (s := S13) (at_ := L + 10) (t := L + 19) g27 (by simp [OoV, callerSaved]) hj
    (by subst hy27; simp [updX, g26.r8]) (by subst hy27; simp [updX]; exact sext_ofNat (by omg))
    (by subst hy27; simp [updX, l13]; exact sext_ofNat (by omg)) (by omg) (by omg)
    (by subst hy27; simp [updX]; rfl) rfl $$ Hc HW
  iintro %y28 %g28 HW
  generalize eS14 : (exec (patchTo (L + 10) (L + 19)) i S13).2 = S14 at *
  have l14 : S14.buf.length = L + 19 := by rw [← eS14]; simp [l13]
  sl_step Hc
  sl_step Hc
  rw [g28.vs (19, 3#64) (by simp), g28.vs (18, 3#64) (by simp)]
  simp only [show (3#64).slt 3#64 = false by decide, Bool.not_false, if_true]
  rw [g28.vs (9, x 2 - 80 + 4#64 + 4#64) (by simp)]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with M3
  all_goals try bv_omega
  sl_step Hc with HL
  all_goals try first | exact g28.r8 | (rw [g28.r8]; done) | (rw [g28.r8]; bv_omega)
  iterate 3 sl_step Hc
  sl_regs y29 hy29
  rw [g28.vs (18, 3#64) (by simp)] at hy29
  have g29 : OoR x y29 [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (19, 3#64), (21, BitVec.ofNat 64 (L + 18)),
      (18, 4#64), (9, x 2 - 80 + 4#64 + 4#64 + 4#64)] := by subst hy29; oor g28
  ispecialize HW $$ HL
  iapply w_opatch (i := i) (s := S14) (at_ := L + 12) (t := L + 19) g29 (by simp [OoV, callerSaved]) hj
    (by subst hy29; simp [updX, g28.r8]) (by subst hy29; simp [updX]; rw [l5, m3_val _ (by omg) (by omg)]; exact congrArg _ (by omg))
    (by subst hy29; simp [updX, l14]; exact sext_ofNat (by omg)) (by omg) (by omg)
    (by subst hy29; simp [updX]; rfl) rfl $$ Hc HW
  iintro %y30 %g30 HW
  generalize eS15 : (exec (patchTo (L + 12) (L + 19)) i S14).2 = S15 at *
  have l15 : S15.buf.length = L + 19 := by rw [← eS15]; simp [l14]
  sl_step Hc
  sl_step Hc
  rw [g30.vs (19, 3#64) (by simp), g30.vs (18, 4#64) (by simp)]
  simp only [show (3#64).slt 4#64 = true by decide, Bool.not_true, Bool.false_eq_true, if_false]
  sl_step Hc with P2
  all_goals try first | exact g30.r2 | (rw [g30.r2]; bv_omega)
  iterate 4 sl_step Hc
  sl_regs y31 hy31
  rw [g22.vs (18, x 18) (by simp)] at hy31
  have hv3 : OoV [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (19, 3#64), (21, BitVec.ofNat 64 (L + 18)),
      (18, x 18)] := by simp [OoV, callerSaved]
  have g31 : OoR x y31 [(20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (19, 3#64), (21, BitVec.ofNat 64 (L + 18)),
      (18, x 18)] := by subst hy31; oor g30
  iapply w_oput (i := i) (s := S15) (w := 0x48b3283#32) g31 hv3 hsp hpm hj
    (by subst hy31; simp [updX, g30.r8]) (by subst hy31; sl_simp) (by subst hy31; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y32 %g32 HW
  generalize eS16 : (exec (put 0x48b3283#32) i S15).2 = S16 at *
  have l16 : S16.buf.length = L + 20 := by rw [← eS16]; simp [l15]
  iterate 4 sl_step Hc
  sl_regs y33 hy33
  iapply w_oput (i := i) (s := S16) (w := 0x280e7#32) (by subst hy33; oor g32) hv3 hsp hpm hj
    (by subst hy33; simp [updX, g32.r8]) (by subst hy33; sl_simp) (by subst hy33; simp [updX]; rfl) rfl
    (by omg) $$ Hc HR HΦ HW
  iintro %y34 %g34 HW
  generalize eS17 : (exec (put 0x280e7#32) i S16).2 = S17 at *
  have l17 : S17.buf.length = L + 21 := by rw [← eS17]; simp [l16]
  ihave ⟨HL, HW⟩ := gbW_len $$ HW
  sl_step Hc with HL
  all_goals try first | exact g34.r8 | (rw [g34.r8]; done) | (rw [g34.r8]; bv_omega)
  iterate 3 sl_step Hc
  sl_regs y35 hy35
  have e21 := g34.vs (21, BitVec.ofNat 64 (L + 18)) (by simp)
  ispecialize HW $$ HL
  iapply w_opatch (i := i) (s := S17) (at_ := L + 18) (t := L + 21) (by subst hy35; oor g34) hv3 hj
    (by subst hy35; simp [updX, g34.r8]) (by subst hy35; simp [updX, e21])
    (by subst hy35; simp [updX, l17]; exact sext_ofNat (by omg)) (by omg) (by omg)
    (by subst hy35; simp [updX]; rfl) rfl $$ Hc HW
  iintro %y36 %g36 HW
  generalize eS18 : (exec (patchTo (L + 18) (L + 21)) i S17).2 = S18 at *
  have l18 : S18.buf.length = L + 21 := by rw [← eS18]; simp [l17]
  have tS : S18.stype = s.stype := by
    simp only [← eS18, ← eS17, ← eS16, ← eS15, ← eS14, ← eS13, ← eS12, ← eS11, ← eS10, ← eS9, ← eS8, ← eS7, ← eS6,
      ← eS5, ← eS4, ← eS3, patchTo_stype, exec_put, t2]
  ihave ⟨Hfn, HWc⟩ := gbW_fn $$ HW
  sl_step Hc with Hfn
  all_goals try first | exact g36.r8 | (rw [g36.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try bv_omega
  iterate 4 sl_step Hc
  sl_regs y37 hy37
  have y13 : y37 13 = BitVec.ofInt 64 (((i.fc.nlocals : Int) + (k : Int)) * 8) := by
    subst hy37; sl_simp
    rw [g36.vs (20, BitVec.ofNat 64 k) (by simp), off_bv hn]
  iapply w_osdx (i := i) (rd := 10) (base := 9) (by subst hy37; oor g36) hv3 hsp hpm hj
    (by subst hy37; simp [updX, g36.r8]) (by subst hy37; simp [updX, g36.r0])
    (by subst hy37; simp [updX, g36.r0]) y13 (by decide) (by decide) (by omg) (by omg)
    (by subst hy37; simp [updX]; rfl) rfl (s := S18) (by omg) $$ Hc HR HΦ [HWc Hfn]
  · iapply HWc $$ Hfn
  iintro %y38 %g38 HW
  rw [exec_SDX (show 10 < 32 by decide) (show 9 < 32 by decide) _ (by omg) (by omg)]
  unfold ooW gbW jCore
  icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (x 10) k 0 (by simpa [tS] using hk)
    (by omg) $$ HT
  have e22 : y38 22 = BitVec.ofNat 64 k := g38.vs (22, BitVec.ofNat 64 k) (by simp)
  sl_step Hc with Hps
  all_goals try first | exact g38.r8 | (rw [g38.r8]; done) | (rw [g38.r8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [e22]; rfl)
  sl_step Hc with Hpq
  all_goals try first | exact g38.r8 | (rw [g38.r8]; done) | (rw [g38.r8]; bv_omega)
  have z2 := g38.r2
  sl_step Hc with F1
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc with F8
  all_goals try (rw [z2]; bv_omega)
  sl_step Hc
  sl_step Hc
  have hsh : y38 22 <<< 2#6 = BitVec.ofNat 64 (4 * k) := by
    rw [e22]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc with Hw4
  all_goals try (rw [hsh])
  sl_step Hc with F9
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
    by_cases a19 : j = 19; · subst a19; simp [updX]
    by_cases a20 : j = 20; · subst a20; simp [updX]
    by_cases a21 : j = 21; · subst a21; simp [updX]
    by_cases a22 : j = 22; · subst a22; simp [updX]
    have a14 : j ≠ 14 := by intro e; subst e; exact hj (by decide)
    have a15 : j ≠ 15 := by intro e; subst e; exact hj (by decide)
    simp only [updX, a1, a2, a8, a9, a19, a20, a21, a22, a14, a15, false_and, if_false]
    by_cases a18 : j = 18; · subst a18; exact g38.vs (18, x 18) (by simp)
    exact g38.ro j hj (by simp [ooSaved]; omega)
  have hw : BitVec.extractLsb' 0 32 (y38 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g38.r0]; decide
  have hb : BitVec.extractLsb' 0 8 (y38 0) = 0#8 := by rw [g38.r0]; rfl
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
      iexists _; iexact M3
    iapply slots_succ.2; isplitl [F22]; · iexists _; iexact F22
    iapply slots_succ.2; isplitl [F21]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F21
    iapply slots_succ.2; isplitl [F20]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F20
    iapply slots_succ.2; isplitl [F19]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F19
    iapply slots_succ.2; isplitl [P2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ P2
    iapply slots_succ.2; isplitl [F9]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F9
    iapply slots_succ.2; isplitl [F8]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F8
    iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
    simp only [slots]; iempintro
  · unfold jCore; simp only [Int.toNat_natCast]; rw [show AT_UNKNOWN = 0 from rfl]; iframe HF HG HT
    rw [show S1 = 9 from rfl]; try rw [show A0 = 10 from rfl]
    iexact HJ

end SafeJIT.Jit
