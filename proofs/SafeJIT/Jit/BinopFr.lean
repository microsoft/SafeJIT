import SafeJIT.Jit.Intf.BinopFr
import SafeJIT.Jit.Intf.GuardIntBin
import SafeJIT.Jit.Intf.JtpBin
import SafeJIT.Jit.Intf.LoadDblBin

set_option linter.unusedSectionVars false

/-! `gen_binop`: the frame shared by its blocks, and wrappers for the emitters it calls. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [Holds SafeJIT.Jit.deopt_bin.Stmt]
variable [Holds SafeJIT.Jit.guard_int_bin.Stmt]
variable [Holds SafeJIT.Jit.li_bin.Stmt]
variable [Holds SafeJIT.Jit.load_double_bin.Stmt]
variable [Holds SafeJIT.Jit.load_stack_bin.Stmt]
variable [Holds SafeJIT.Jit.patch_bin.Stmt]
variable [Holds SafeJIT.Jit.put_bin.Stmt]
variable [Holds SafeJIT.Jit.sdx_bin.Stmt]

set_option maxHeartbeats 8000000 in

spec_holds w_put := by
  iintro #Hc #HR #HΦ HW K
  unfold gbW jCore
  icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨Hs1, Hs2⟩ := (slots_split (a := y 2 - 368) (b := y 2 - 192) 22 24 (by bv_omega)).1 $$ Hs
  iapply put_bin (x := y) (ws := s.buf) hy0 hy3 hsp hpm (by rw [h10]; exact hj) hl
    $$ Hc HR HΦ Hs2 Hos HS He HA [HJ]
  · rw [h10]; iexact HJ
  iintro %y' %hc Hs2 Hos HS He HA HJ
  rw [h1, hP]
  iapply K $$ %y' %hc
  rw [exec_put, h11, h10]
  iframe Hos HS He HA HF HG HT HX Hfn HJ
  iapply (slots_split (a := y 2 - 368) (b := y 2 - 192) 22 24 (by bv_omega)).2
  iframe Hs1 Hs2

set_option maxHeartbeats 8000000 in

spec_holds w_deopt := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 24 (by omega) $$ HW
  iapply deopt_bin (x := y) (ws := s.buf) (fb := s.failed) (gs := s.guards) (tot := s.nguardsTotal)
    hy0 hy3 hsp hpm (by rw [h10]; exact hj) h11 h12 h13 hf3 hr1 hr2 hl $$ Hc HR HΦ [Hs] Hos HS He HA [HJ] [HF] [HG]
  · iexact Hs
  · rw [h10]; iexact HJ
  · rw [h10]; iexact HF
  · rw [h10]; iexact HG
  iintro %y' %hc Hs Hos HS He HA HR3
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 24 (by omega)
  rw [exec_deoptIf', h10]
  unfold deoptRes
  by_cases hg : s.guards.length = 64
  · rw [if_pos hg, if_pos hg]
    icases HR3 with ⟨HJ, HF, HG⟩
    iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1
  · rw [if_neg hg, if_neg hg]
    icases HR3 with ⟨HJ, HF, HG⟩
    iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in

spec_holds w_patch := by
  iintro #Hc HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 0 (by omega) $$ HW
  iapply patch_bin (x := y) (ws := s.buf) (fb := s.failed) hy0 hat ht (by rw [h10]; exact hj) h11 h12
    $$ Hc [HJ] [HF]
  · rw [h10]; iexact HJ
  · rw [h10]; iexact HF
  iintro %y' %hc HJ HF
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 0 (by omega)
  rw [exec_patchTo, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in

spec_holds w_sdx := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 40 (by omega) $$ HW
  iapply sdx_bin y f os Φ pm s.buf rd base off hy0 hy3 hsp hpm (by rw [h10]; exact hj) hrd hb h11 h12 h13
    ho1 ho2 hl $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
  · iexact Hs
  · rw [h10]; iexact HJ
  iintro %y' %L %hc Hs Hos HS He HA HJ
  obtain ⟨hc, hE, -⟩ := hc
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 40 (by omega)
  rw [hE i s, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in

spec_holds w_ldstack := by
  iintro #Hc #HR #HΦ #Hnl HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 40 (by omega) $$ HW
  iapply load_stack_bin y f os Φ pm s.buf rd k i.fc.nlocals fp dq hy0 hy3 hsp hpm (by rw [h10]; exact hj) hfp
    hrd h11 h12 hn hl $$ Hc HR HΦ Hnl [Hfn] [Hs] Hos HS He HA [HJ]
  · rw [h10]; iexact Hfn
  · iexact Hs
  · rw [h10]; iexact HJ
  iintro Hfn %y' %L %hc Hs Hos HS He HA HJ
  obtain ⟨hc, hE, -⟩ := hc
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 40 (by omega)
  rw [loadStack_exec, show (((i.fc.nlocals : Int) + (k : Int)) * 8) = (((i.fc.nlocals + k : Nat) : Int) * 8) by
    push_cast; rfl, hE i s, h10]
  rw [h10] at *
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in

spec_holds w_li := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 30 (by omega) $$ HW
  have hti : (y 12).toInt = (v : Int) := by
    rw [h12, BitVec.toInt_eq_toNat_of_msb (by
      rw [BitVec.msb_eq_decide]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]
    simp; omega
  iapply li_bin 0 (by omega) y f os Φ pm s.buf rd hy0 hy3 hsp hpm (by rw [h10]; exact hj) hrd h11
    (by rw [hti]; simp; omega) (by omega) $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
  · iexact Hs
  · rw [h10]; iexact HJ
  iintro %y' %L %hc Hs Hos HS He HA HJ
  obtain ⟨hc, hE, -⟩ := hc
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 30 (by omega)
  rw [← hti, hE i s, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in

spec_holds w_gint := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 40 (by omega) $$ HW
  iapply guard_int_bin y f os Φ pm i s r k hy0 hy3 hsp hpm (by rw [h10]; exact hj) hr h11 h12 hk hl
    $$ Hc HR HΦ [Hs] Hos HS He HA [HJ HF HG HT]
  · iexact Hs
  · rw [h10]; unfold jCore; iframe HJ HF HG HT
  iintro %y' %hc Hs Hos HS He HA HC
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 40 (by omega)
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  rw [guardInt_fix, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in

spec_holds w_ldbl := by
  iintro #Hc #HR #HΦ #Hnl HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 46 (by omega) $$ HW
  iapply load_double_bin y f os Φ pm i s fr k fp dq hy0 hy3 hsp hpm (by rw [h10]; exact hj) hfp hr h11 h12 hk
    hn hl $$ Hc HR HΦ Hnl [Hfn] [Hs] Hos HS He HA [HJ HF HG HT]
  · rw [h10]; iexact Hfn
  · iexact Hs
  · rw [h10]; unfold jCore; iframe HJ HF HG HT
  iintro Hfn %y' %hc Hs Hos HS He HA HC
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 46 (by omega)
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  rw [loadDouble_fix fr k i s (by omega), h10]
  rw [h10] at *
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

theorem gbFr_close {a : Addr} {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : BitVec 64} : slots (a - 464) 46 ∗
    ptsN (a - 96) (.own 1) rwPerm 8 w0 ∗ ptsN (a - 88) (.own 1) rwPerm 8 w1 ∗ ptsN (a - 80) (.own 1) rwPerm 8 w2 ∗
    ptsN (a - 72) (.own 1) rwPerm 8 w3 ∗ ptsN (a - 64) (.own 1) rwPerm 8 w4 ∗ ptsN (a - 56) (.own 1) rwPerm 8 w5 ∗
    ptsN (a - 48) (.own 1) rwPerm 8 w6 ∗ ptsN (a - 40) (.own 1) rwPerm 8 w7 ∗ ptsN (a - 32) (.own 1) rwPerm 8 w8 ∗
    ptsN (a - 24) (.own 1) rwPerm 8 w9 ∗ ptsN (a - 16) (.own 1) rwPerm 8 w10 ∗ ptsN (a - 8) (.own 1) rwPerm 8 w11 ⊢
    slots (a - BitVec.ofNat 64 (8 * 58)) 58 := by
  iintro ⟨H46, F0, F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11⟩
  iapply (slots_split (a := a - BitVec.ofNat 64 (8 * 58)) (b := a - 96) 46 12 (by bv_omega)).2
  isplitl [H46]; · iapply slots_mv (by bv_omega) $$ H46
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
/-- `40005fb0`: the epilogue. -/
theorem gb_epi {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {s : JS} {fp : Addr} {dq : DFrac}
    {k : Nat} {bop : Int} {tgt : Nat} (h : GbR x y k bop tgt) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ gbW os (x 10) fp dq (y 2) s -∗ gbFr x -∗ gbK x f os fp dq s Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x128#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HW Fr K
  unfold gbW gbFr
  icases HW with ⟨Hs, Hos, HS, He, HA, HC, HX, Hfn⟩
  icases Fr with ⟨F1, F8, F9, F18, F19, F20, F21, F22, F23, F24, F25, ⟨%w, F0⟩⟩
  have y2 := h.r2
  sl_step Hc
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
  all_goals try (rw [y2]; bv_omega)
  sl_step Hc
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
    simp [updX, a1, a2, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25]
    exact h.ro j hj (by simp [gbSaved]; omega)
  have z1 : z 1 = x 1 := ey 1 (by decide)
  unfold gbK
  iapply K $$ Hfn %z %ey [Hs F0 F25 F24 F23 F22 F21 F20 F19 F18 F9 F8 F1] Hos HS He HA HC HX
  · iapply gbFr_close
    rw [y2]
    iframe F0 F25 F24 F23 F22 F21 F20 F19 F18 F9 F8 F1
    iapply slots_mv (by bv_omega) $$ Hs

omit G in
theorem byte_lit {v : BitVec 64} {t : Nat} (h0 : v = 0) (ht : t < 256) :
    BitVec.extractLsb' 0 8 (v + BitVec.ofNat 64 t) = BitVec.ofNat 8 t := by
  subst h0; apply BitVec.eq_of_toNat_eq; simp

set_option maxHeartbeats 8000000 in

spec_holds gb_st := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  unfold gbW
  icases HW with ⟨Hs, Hos, HS, He, HA, HC, HX, Hfn⟩
  have y2 := h.r2; have y8 := h.r8
  rcases hpc with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ | ⟨rfl, ht⟩
  all_goals
    sl_step Hc with Hfn
    all_goals try (rw [y8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hnl
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    have y13 : y1 13 = BitVec.ofInt 64 (((i.fc.nlocals : Int) + (k : Int)) * 8) := by
      subst hy1; sl_simp; rw [h.r22, off_bv hn]
    have e2 : y1 2 = y 2 := by subst hy1; simp [updX]
    iapply w_sdx (i := i) (s := s) (j := x 10) (fp := fp) (dq := dq) (rd := 13) (base := 9)
      g.r0 g.r3 (by rw [e2, y2]; bv_omega) hpm hj (by subst hy1; simp [updX, y8]) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simp [updX, h.r0]) y13 (by decide) (by decide) (by omega) (by omega) (by subst hy1; simp [updX]; rfl) rfl hl
      $$ Hc HR HΦ [Hs Hos HS He HA HC HX Hfn]
    · rw [e2]; unfold gbW; iframe Hs Hos HS He HA HC HX Hfn
    iintro %y3 %hc3 HW
    rw [exec_SDX (show 13 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
    have g3 := g.clob hc3
    unfold gbW jCore
    icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
    ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (x 10) k t (by simpa using hk)
      (by omega) $$ HT
    have z2 : y3 2 = x 2 - 96 := g3.r2
    have z8 : y3 8 = x 10 := g3.r8
    sl_step Hc with Hps
    all_goals try (rw [z8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    try sl_step Hc
    sl_step Hc with Hk
    all_goals try (rw [g3.r21]; done)
    sl_step Hc with Hpq
    all_goals try (rw [z8]; bv_omega)
    sl_step Hc
    sl_step Hc
    have hsh : y3 21 <<< 2#6 = BitVec.ofNat 64 (4 * k) := by
      rw [g3.r21]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    sl_step Hc with Hw4
    all_goals try (rw [hsh])
    sl_step Hc
    sl_regs z hz
    have gz : GbR x z k bop tgt := by subst hz; gbr; exact g3
    have hb := byte_lit (t := t) g3.r0 (by omega)
    have hw : BitVec.extractLsb' 0 32 (y3 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
      rw [g3.r0]; decide
    subst ht
    rw [hb, hw]
    ihave HT := Hcl $$ Hps Hk Hpq Hw4
    have ez : z 2 = y 2 := by rw [gz.r2, y2]
    rw [exec_storeStack (show 13 < 32 by decide) (k : Int) _ (by omega) (by omega)]
    iapply gb_epi gz hsp $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn] Fr K
    rw [ez, e2]; unfold gbW jCore; simp only [Int.toNat_natCast]
    iframe Hs Hos HS He HA HF HG HT HX Hfn
    rw [show S1 = 9 from rfl]; iexact HJ

set_option maxHeartbeats 8000000 in

spec_holds gb_st0 := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  unfold gbW
  icases HW with ⟨Hs, Hos, HS, He, HA, HC, HX, Hfn⟩
  have y2 := h.r2; have y8 := h.r8
  focus
    sl_step Hc
    all_goals try (rw [y8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hnl
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
    have y13 : y1 13 = BitVec.ofInt 64 (((i.fc.nlocals : Int) + (k : Int)) * 8) := by
      subst hy1; sl_simp; rw [h.r22, off_bv hn]
    have e2 : y1 2 = y 2 := by subst hy1; simp [updX]
    iapply w_sdx (i := i) (s := s) (j := x 10) (fp := fp) (dq := dq) (rd := 10) (base := 9)
      g.r0 g.r3 (by rw [e2, y2]; bv_omega) hpm hj (by subst hy1; simp [updX, y8]) (by subst hy1; simp [updX, h.r0])
      (by subst hy1; simp [updX, h.r0]) y13 (by decide) (by decide) (by omega) (by omega) (by subst hy1; simp [updX]; rfl) rfl hl
      $$ Hc HR HΦ [Hs Hos HS He HA HC HX Hfn]
    · rw [e2]; unfold gbW; iframe Hs Hos HS He HA HC HX Hfn
    iintro %y3 %hc3 HW
    rw [exec_SDX (show 10 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
    have g3 := g.clob hc3
    unfold gbW jCore
    icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
    ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (x 10) k t (by simpa using hk)
      (by omega) $$ HT
    have z2 : y3 2 = x 2 - 96 := g3.r2
    have z8 : y3 8 = x 10 := g3.r8
    sl_step Hc
    all_goals try (rw [z8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hk
    all_goals try (rw [g3.r21]; done)
    sl_step Hc
    all_goals try (rw [z8]; bv_omega)
    sl_step Hc
    sl_step Hc
    have hsh : y3 21 <<< 2#6 = BitVec.ofNat 64 (4 * k) := by
      rw [g3.r21]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
    sl_step Hc with Hw4
    all_goals try (rw [hsh])
    sl_regs z hz
    have gz : GbR x z k bop tgt := by subst hz; gbr; exact g3
    have hb : BitVec.extractLsb' 0 8 (y3 9) = BitVec.ofNat 8 t := by
      rw [hc3 9 (by decide)]; subst hy1; simp only [updX]; simp; rw [h9]; apply BitVec.eq_of_toNat_eq; simp
    have hw : BitVec.extractLsb' 0 32 (y3 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
      rw [g3.r0]; decide
    rw [hb, hw]
    ihave HT := Hcl $$ Hps Hk Hpq Hw4
    have ez : z 2 = y 2 := by rw [gz.r2, y2]
    rw [exec_storeStack (show 10 < 32 by decide) (k : Int) _ (by omega) (by omega)]
    iapply gb_epi gz hsp $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn] Fr K
    rw [ez, e2]; unfold gbW jCore; simp only [Int.toNat_natCast]
    iframe Hs Hos HS He HA HF HG HT HX Hfn
    rw [show S1 = 9 from rfl]; iexact HJ

end SafeJIT.Jit
