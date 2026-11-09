import JuicySteak.Jit.GuardBin

/-! The binary spec of `guard_int`. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem encI_sextw {r : Nat} (hr : r < 32) :
    encI 0 r 0 r 0x1b = (BitVec.ofNat 64 r).setWidth 32 <<< 15 ||| (BitVec.ofNat 64 r).setWidth 32 <<< 7 ||| 0x1b#32 := by
  have hv : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have e : BitVec.ofNat 32 r = (BitVec.ofNat 64 r).setWidth 32 := by apply BitVec.eq_of_toNat_eq; simp
  simp only [encI, e]; generalize BitVec.ofNat 64 r = v at hv ⊢; bv_decide

theorem encI_srli {r : Nat} (hr : r < 32) :
    encI 48 r 5 5 0x13 = (BitVec.ofNat 64 r).setWidth 32 <<< 15 ||| 0x3005293#32 := by
  have hv : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have e : BitVec.ofNat 32 r = (BitVec.ofNat 64 r).setWidth 32 := by apply BitVec.eq_of_toNat_eq; simp
  simp only [encI, e]; generalize BitVec.ofNat 64 r = v at hv ⊢; bv_decide

/-- The state after a non-trivial `guardInt r k`. -/
def giRes (r k : Nat) (s : JS) : JS :=
  let s' := refineRes k AT_INT (deoptRes BNE T0 S4 s)
  { s' with buf := s'.buf ++ [encI 0 r 0 r 0x1b] }

theorem exec_guardInt_triv' (r k : Nat) (i : JIn) (s : JS) (h : s.stype.getD k 0 = AT_INT) :
    (exec (guardInt r k) i s).2 = { s with buf := s.buf ++ [encI 0 r 0 r 0x1b] } := by
  rw [guardInt_eq, if_pos (by simpa using h)]; simp [SEXT_W, ADDIW, exec_put]

theorem exec_guardInt' (r k : Nat) (i : JIn) (s : JS) (h : s.stype.getD k 0 ≠ AT_INT) :
    (exec (guardInt r k) i s).2 = giRes r k { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] } := by
  rw [guardInt_eq, if_neg (by simpa using h)]
  simp only [gIntChk, exec_bind, SRLI, exec_put, exec_refine', exec_deoptIf', SEXT_W, ADDIW, giRes]

variable [G : JuicyGS]

theorem fr6_open {a : Addr} : slots (a - 320) 40 ⊢ slots (a - 320) 34 ∗
    (∃ w : BitVec 64, ptsN (a - 48) (.own 1) rwPerm 8 w) ∗ slots (a - 40) 2 ∗
    (∃ w : BitVec 64, ptsN (a - 24) (.own 1) rwPerm 8 w) ∗ (∃ w : BitVec 64, ptsN (a - 16) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec 64, ptsN (a - 8) (.own 1) rwPerm 8 w) := by
  iintro H
  ihave ⟨H34, H6⟩ := (slots_split (a := a - 320) (b := a - 48) 34 6 (by bv_omega)).1 $$ H
  ihave ⟨⟨%w0, F0⟩, H5⟩ := slots_succ.1 $$ H6
  ihave ⟨H2, H3⟩ := (slots_split (a := a - 48 + 8) (b := a - 24) 2 3 (by bv_omega)).1 $$ H5
  ihave ⟨⟨%w1, F1⟩, H3⟩ := slots_succ.1 $$ H3
  ihave ⟨⟨%w2, F2⟩, H3⟩ := slots_succ.1 $$ H3
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ H3
  iframe H34
  isplitl [F0]; · iexists w0; iexact F0
  isplitl [H2]; · iapply slots_mv (by bv_omega) $$ H2
  isplitl [F1]; · iexists w1; iexact F1
  isplitl [F2]; · iexists w2; iapply ptsN_mv (by bv_omega) $$ F2
  iexists w3; iapply ptsN_mv (by bv_omega) $$ F3

theorem fr6_close {a : Addr} {w0 w1 w2 w3 : BitVec 64} : slots (a - 320) 34 ∗
    ptsN (a - 48) (.own 1) rwPerm 8 w0 ∗ slots (a - 40) 2 ∗ ptsN (a - 24) (.own 1) rwPerm 8 w1 ∗
    ptsN (a - 16) (.own 1) rwPerm 8 w2 ∗ ptsN (a - 8) (.own 1) rwPerm 8 w3 ⊢ slots (a - 320) 40 := by
  iintro ⟨H34, F0, H2, F1, F2, F3⟩
  iapply (slots_split (a := a - 320) (b := a - 48) 34 6 (by bv_omega)).2; iframe H34
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply (slots_split (a := a - 48 + 8) (b := a - 24) 2 3 (by bv_omega)).2
  isplitl [H2]; · iapply slots_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F3
  simp only [slots]; iempintro

theorem slots2_close {a : Addr} {w0 w1 : BitVec 64} :
    ptsN (a - 40) (.own 1) rwPerm 8 w0 ∗ ptsN (a - 32) (.own 1) rwPerm 8 w1 ⊢ slots (a - 40) 2 := by
  iintro ⟨S0, S1⟩
  iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
  iapply slots_succ.2; isplitl [S1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S1
  simp only [slots]; iempintro

set_option maxHeartbeats 8000000 in
/-- `guard_int`'s epilogue (`4000586c`): restore the frame and tail-call `put(j, SEXT_W r r)`. -/
theorem gi_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W} {r : Nat}
    (hy2 : y 2 = x 2 - 48) (hy8 : y 8 = x 10) (hy9 : y 9 = BitVec.ofNat 64 r)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 20 → y j = x j)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hr : r < 32) (hl : ws.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 320) 34 -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      slots (x 2 - 40) 2 -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jBuf (x 10) ws -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 320) 40 -∗ osIs os -∗ stdStreams os -∗ errno -∗
        allocInv -∗ jBuf (x 10) (ws ++ [encI 0 r 0 r 0x1b]) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&guard_int+0x30#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ H34 F0 H2 F1 F2 F3 Hos HS He HA HJ K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with F2
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with F3
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with F1
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with F0
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have ey : Clobbers x z callerSaved := by
    intro j hj; subst hz
    by_cases a2 : j = 2; · subst a2; sl_simp; rw [hy2]; bv_omega
    by_cases a1 : j = 1; · subst a1; simp [updX]
    by_cases a8 : j = 8; · subst a8; simp [updX]
    by_cases a9 : j = 9; · subst a9; simp [updX]
    by_cases a20 : j = 20; · subst a20; simp [updX]
    simp [updX, a1, a2, a8, a9, a20, show j ≠ 10 from fun h => hj (by subst h; decide),
      show j ≠ 11 from fun h => hj (by subst h; decide)]
    exact hy j hj a1 a2 a8 a9 a20
  have hv : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have hw : (z 11).setWidth 32 = encI 0 r 0 r 0x1b := by
    subst hz; sl_simp; rw [hy9, encI_sextw hr]; generalize BitVec.ofNat 64 r = v at hv ⊢; bv_decide
  have z1 : z 1 = x 1 := by subst hz; simp [updX]
  have z2 : z 2 = x 2 := ey 2 (by decide)
  have z10 : z 10 = x 10 := by subst hz; simp [updX, hy8]
  ihave Hs := fr6_close $$ [H34 F0 H2 F1 F2 F3]
  · iframe H34 F0 H2 F1 F2 F3
  ihave ⟨Hs16, Hs24⟩ := (slots_split (a := x 2 - 320) (b := x 2 - 192) 16 24 (by bv_omega)).1 $$ Hs
  iapply put_bin (x := z) (ws := ws) (by rw [ey 0 (by decide)]; exact hx0) (by rw [ey 3 (by decide)]; exact hgp)
    (by rw [z2]; exact hsp) hpm (by rw [z10]; exact hj) hl $$ Hc HR HΦ [Hs24] Hos HS He HA [HJ]
  · rw [z2]; iexact Hs24
  · rw [z10]; iexact HJ
  iintro %x' %hc Hsl Hos HS He HA HJ
  rw [z1]
  iapply K $$ %x' %(Clobbers.trans ey hc) [Hs16 Hsl] Hos HS He HA [HJ]
  · iapply (slots_split (a := x 2 - 320) (b := x 2 - 192) 16 24 (by bv_omega)).2; iframe Hs16
    rw [z2]; iexact Hsl
  rw [z10, hw]; iexact HJ

set_option maxHeartbeats 8000000 in
/-- `guard_int`'s inline `refine(j, k, AT_INT)` (`40005908`), followed by the epilogue. -/
theorem gi_refine {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W} {r k : Nat}
    {st : List Nat} {ss : List Int} {lt : List Nat}
    (hy2 : y 2 = x 2 - 48) (hy8 : y 8 = x 10) (hy9 : y 9 = BitVec.ofNat 64 r) (hy18 : y 18 = BitVec.ofNat 64 k)
    (hy20 : y 20 = 1#64)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 19 → j ≠ 20 → y j = x j)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hr : r < 32) (hk : k < st.length) (hl : ws.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 320) 34 -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jBuf (x 10) ws -∗ jTypes (x 10) st ss lt -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 320) 40 -∗ osIs os -∗ stdStreams os -∗ errno -∗
        allocInv -∗ jBuf (x 10) (ws ++ [encI 0 r 0 r 0x1b]) -∗
        jTypes (x 10) (refineTy st ss lt k AT_INT).1 ss (refineTy st ss lt k AT_INT).2 -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&guard_int+0xcc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ H34 F0 G0 G1 F1 F2 F3 Hos HS He HA HJ HT K
  have hy0 : y 0 = 0 := by
    rw [hy 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hx0
  ihave ⟨%hinv, HT⟩ := ty_inv (x 10) $$ HT
  have hkq : k < ss.length := by rw [hinv.1]; exact hk
  have hsr := hinv.2.2.2.2.2.2 (ss.getD k (-1)) (by simp [List.getD_eq_getElem?_getD, hkq])
  have cv : ∀ a : Addr, a ↦ₘ{.own 1} ⟨rwPerm, 1#8⟩ ⊢
      a ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 AT_INT⟩ := fun _ => .rfl
  by_cases hs : 0 ≤ ss.getD k (-1)
  · ihave ⟨%ps, %pq, %pl, %b0, %b1, %⟨hs28, hpq⟩, Hps, Hk, Hpq, Hw, Hpl, Hl, Hcl⟩ :=
      ty_refine_pos (x 10) k AT_INT hk (by decide) hs $$ HT
    sl_step Hc with Hps
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hk
    all_goals try (rw [hy18]; done)
    sl_step Hc with Hpq
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc with Hw
    all_goals try (rw [hy18, shl2]; done)
    all_goals try bv_omega
    rw [sext_ofInt_pos hs (by omega)]
    sl_step Hc
    sl_cases hneg
    · exfalso; rw [slt_ofNat_small (n := (ss.getD k (-1)).toNat) (by omega)] at hneg; exact absurd hneg (by decide)
    sl_step Hc with Hpl
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc with Hl
    sl_step Hc with G1
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc with G0
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    sl_regs u hu
    ihave Hk := cv (ps + BitVec.ofNat 64 k) $$ Hk
    ihave Hl := cv (pl + BitVec.ofNat 64 (ss.getD k (-1)).toNat) $$ Hl
    ihave HT := Hcl $$ Hps Hk Hpq Hw Hpl Hl
    iapply gi_tail (x := x) (y := u) (by subst hu; simp [updX, hy2]) (by subst hu; simp [updX, hy8])
      (by subst hu; simp [updX, hy9])
      (fun j a0 a1 a2 a8 a9 a20 => by
        subst hu
        by_cases a18 : j = 18; · subst a18; simp [updX]
        by_cases a19 : j = 19; · subst a19; simp [updX]
        simp [updX, a18, a19, show j ≠ 13 from fun h => a0 (by subst h; decide),
          show j ≠ 14 from fun h => a0 (by subst h; decide), show j ≠ 15 from fun h => a0 (by subst h; decide)]
        exact hy j a0 a1 a2 a8 a9 a18 a19 a20) hx0 hgp hsp hpm hj hr hl
      $$ Hc HR HΦ H34 F0 [G0 G1] F1 F2 F3 Hos HS He HA HJ
    · iapply slots2_close; iframe G0 G1
    iintro %x' %hc Hs Hos HS He HA HJ
    iapply K $$ %x' %hc Hs Hos HS He HA HJ HT
  · ihave ⟨%ps, %pq, %b0, %hpq, Hps, Hk, Hpq, Hw, Hcl⟩ :=
      ty_refine_neg (x 10) k AT_INT hk (by decide) (by omega) $$ HT
    sl_step Hc with Hps
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hk
    all_goals try (rw [hy18]; done)
    sl_step Hc with Hpq
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc with Hw
    all_goals try (rw [hy18, shl2]; done)
    all_goals try bv_omega
    sl_step Hc
    sl_cases hneg
    · sl_step Hc with G1
      all_goals try (rw [hy2]; bv_omega)
      sl_step Hc with G0
      all_goals try (rw [hy2]; bv_omega)
      sl_step Hc
      sl_regs u hu
      ihave Hk := cv (ps + BitVec.ofNat 64 k) $$ Hk
      ihave HT := Hcl $$ Hps Hk Hpq Hw
      iapply gi_tail (x := x) (y := u) (by subst hu; simp [updX, hy2]) (by subst hu; simp [updX, hy8])
        (by subst hu; simp [updX, hy9])
        (fun j a0 a1 a2 a8 a9 a20 => by
          subst hu
          by_cases a18 : j = 18; · subst a18; simp [updX]
          by_cases a19 : j = 19; · subst a19; simp [updX]
          simp [updX, a18, a19, show j ≠ 13 from fun h => a0 (by subst h; decide),
            show j ≠ 14 from fun h => a0 (by subst h; decide), show j ≠ 15 from fun h => a0 (by subst h; decide)]
          exact hy j a0 a1 a2 a8 a9 a18 a19 a20) hx0 hgp hsp hpm hj hr hl
        $$ Hc HR HΦ H34 F0 [G0 G1] F1 F2 F3 Hos HS He HA HJ
      · iapply slots2_close; iframe G0 G1
      iintro %x' %hc Hs Hos HS He HA HJ
      iapply K $$ %x' %hc Hs Hos HS He HA HJ HT
    · exfalso; exact hneg (sext_ofInt_neg (by omega) (by omega))

set_option maxHeartbeats 8000000 in
/-- `guard_int`'s inline `deopt_if(j, BNE, T0, R_INTTAG)` after the `SRLI` (`400058c0`). -/
theorem gi_deopt {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {s : JS} {r k : Nat}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = x 2 - 48) (hy8 : y 8 = x 10) (hy9 : y 9 = BitVec.ofNat 64 r)
    (hy18 : y 18 = BitVec.ofNat 64 k) (hy20 : y 20 = 1#64)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 20 → y j = x j)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hr : r < 32)
    (hk : k < s.stype.length) (hl : s.buf.length + 2 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 320) 34 -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jCore (x 10) s -∗ jKs x f os 40 (giRes r k s) Φ -∗
      WP (AExpr.run ⟨&guard_int+0x84#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ H34 F0 G0 G1 F1 F2 F3 Hos HS He HA HC K
  have hx0 : x 0 = 0 := by
    rw [← hy 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hy0
  have hgp : x 3 = gpAddr := by
    rw [← hy 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hy3
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  unfold jGuards
  icases HG with ⟨%vs, %hv, Hgs, Hng, Htot⟩
  obtain ⟨hg64, hvs, htk⟩ := hv
  sl_step Hc with Hng
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_step Hc
  rw [sext_ofNat (show s.guards.length < 2 ^ 31 by omega)] at *
  sl_cases hfull
  · have h64 : s.guards.length = 64 := by
      have := congrArg BitVec.toNat hfull; simp at this; omega
    unfold jFailed
    sl_step Hc with HF
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    rw [hy20]
    sl_regs u hu
    iapply gi_refine (x := x) (y := u) (by subst hu; simp [updX, hy2]) (by subst hu; simp [updX, hy8])
      (by subst hu; simp [updX, hy9]) (by subst hu; simp [updX, hy18]) (by subst hu; simp [updX, hy20])
      (fun j a0 a1 a2 a8 a9 a18 a19 a20 => by
        subst hu
        simp [updX, show j ≠ 15 from fun h => a0 (by subst h; decide), a19]
        exact hy j a0 a1 a2 a8 a9 a18 a20) hx0 hgp hsp hpm hj hr hk (by omega)
      $$ Hc HR HΦ H34 F0 G0 G1 F1 F2 F3 Hos HS He HA HJ HT
    iintro %x' %hc Hs Hos HS He HA HJ HT
    iapply K $$ %x' %hc [Hs] Hos HS He HA
    · iapply slots_mv (by bv_omega) $$ Hs
    unfold giRes; rw [deoptRes, if_pos h64]
    unfold refineRes jCore
    dsimp only
    iframe HJ HT
    isplitl [HF]
    · unfold jFailed; simp; iexact HF
    unfold jGuards
    iexists vs
    isplitr; · ipureintro; exact ⟨hg64, hvs, htk⟩
    iframe Hgs; iframe Htot; iexact Hng
  · have hn : s.guards.length < 64 := by
      have : s.guards.length ≠ 64 := fun e => hfull (by rw [e])
      omega
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hng
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have zy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 19 → z j = y j := by
      intro j hj a1 a19; subst hz; simp [updX, a1, a19, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
    have z1 : z 1 = &guard_int+0xa8#64 := by subst hz; simp [updX]
    have z2 : z 2 = x 2 - 48 := by rw [zy 2 (by decide) (by decide) (by decide), hy2]
    have z8 : z 8 = x 10 := by rw [zy 8 (by decide) (by decide) (by decide), hy8]
    have z9 : z 9 = BitVec.ofNat 64 r := by rw [zy 9 (by decide) (by decide) (by decide), hy9]
    have z18 : z 18 = BitVec.ofNat 64 k := by rw [zy 18 (by decide) (by decide) (by decide), hy18]
    have z20 : z 20 = 1#64 := by rw [zy 20 (by decide) (by decide) (by decide), hy20]
    have z19 : z 19 = BitVec.ofNat 64 s.guards.length := by subst hz; simp [updX]
    have z10 : z 10 = x 10 := by subst hz; simp [updX, hy8]
    have hw3 : (z 11).setWidth 32 = encB 0 S4 T0 BNE := by subst hz; sl_simp; decide
    have zx : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 19 → j ≠ 20 → z j = x j := by
      intro j hj a1 a2 a8 a9 a18 a19 a20; rw [zy j hj a1 a19, hy j hj a1 a2 a8 a9 a18 a20]
    ihave ⟨Hsl, Hp⟩ := (slots_split (a := x 2 - 320) (b := x 2 - 240) 10 24 (by bv_omega)).1 $$ H34
    iapply put_bin (x := z) (ws := s.buf)
      (by rw [zy 0 (by decide) (by decide) (by decide)]; exact hy0)
      (by rw [zy 3 (by decide) (by decide) (by decide)]; exact hy3)
      (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) (by omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
    · rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
    · rw [z10]; iexact HJ
    iintro %x3 %hc3 Hp Hos HS He HA HJ
    rw [z1, show (&guard_int+0xa8#64 &&& 18446744073709551614#64) = &guard_int+0xa8#64 from rfl]
    have u8 : x3 8 = x 10 := by rw [hc3 8 (by decide), z8]
    have u19 : x3 19 = BitVec.ofNat 64 s.guards.length := by rw [hc3 19 (by decide), z19]
    rw [z10] at *
    unfold jBuf; icases HJ with ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
    ihave ⟨Hg, Hgk⟩ := code_upd vs [] (x 10 + 56#64) s.guards.length (by omega) $$ [Hgs]
    · rw [List.append_nil]; iexact Hgs
    sl_step Hc with Hlen
    all_goals try (rw [u8]; bv_omega)
    sl_step Hc with Htot
    all_goals try (rw [u8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hg
    all_goals try (rw [u8, u19, show ∀ a : BitVec 64, a <<< 2#6 = a * 4 from fun a => by bv_decide]; bv_omega)
    sl_step Hc
    sl_step Hc with Htot
    all_goals try (rw [u8]; bv_omega)
    sl_regs u hu
    simp only [List.length_append, List.length_singleton] at *
    rw [ex_sext_add, ex_sext_add, ex_ofNat_add1, ofNat_add_m1, ofNat_add_one] at *
    ihave Hgs := Hgk $$ %(BitVec.ofNat 32 s.buf.length) Hg
    iapply gi_refine (x := x) (y := u) (ws := s.buf ++ [encB 0 S4 T0 BNE])
      (by subst hu; simp [updX]; rw [hc3 2 (by decide), z2]; bv_omega)
      (by subst hu; simp [updX]; exact u8) (by subst hu; simp [updX]; rw [hc3 9 (by decide), z9])
      (by subst hu; simp [updX]; rw [hc3 18 (by decide), z18])
      (by subst hu; simp [updX]; rw [hc3 20 (by decide), z20])
      (fun j hj a1 a2 a8 a9 a18 a19 a20 => by
        subst hu
        simp [updX, a19, show j ≠ 14 from fun h => hj (by subst h; decide),
          show j ≠ 15 from fun h => hj (by subst h; decide)]
        rw [hc3 j hj, zx j hj a1 a2 a8 a9 a18 a19 a20]) hx0 hgp hsp hpm hj hr hk (by simp; omega)
      $$ Hc HR HΦ [Hsl Hp] F0 G0 G1 F1 F2 F3 Hos HS He HA [Hbp Hlen Hcap Hold] HT
    · iapply (slots_split (a := x 2 - 320) (b := x 2 - 240) 10 24 (by bv_omega)).2; iframe Hsl; rw [z2]
      iapply slots_mv (by bv_omega) $$ Hp
    · unfold jBuf; iexists b; iexists cap; iexists rest
      rw [hw3] at hinv ⊢
      isplitr; · ipureintro; simpa using hinv
      simp only [List.length_append, List.length_singleton]
      iframe Hbp Hlen Hcap Hold
    iintro %x' %hc Hs Hos HS He HA HJ HT
    iapply K $$ %x' %hc [Hs] Hos HS He HA
    · iapply slots_mv (by bv_omega) $$ Hs
    unfold giRes; rw [deoptRes, if_neg (by omega)]
    unfold refineRes jCore
    dsimp only
    iframe HJ HT HF
    unfold jGuards
    iexists vs.set s.guards.length (BitVec.ofNat 32 s.buf.length)
    isplitr
    · ipureintro
      refine ⟨by simp; omega, by simp [hvs], ?_⟩
      rw [List.length_append, List.length_singleton, take_set_succ _ _ _ (by omega), htk]; simp
    rw [List.append_nil]
    iframe Hgs
    simp only [List.length_append, List.length_singleton]
    iframe Hng; iexact Htot

def GuardIntSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (i : JIn) (s : JS)
  (r k : Nat), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 →
  r < 32 → x 11 = BitVec.ofNat 64 r → x 12 = BitVec.ofNat 64 k → k < s.stype.length → s.buf.length + 3 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 40 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗
    jK x f os 40 (guardInt r k) i s Φ -∗ WP (AExpr.run ⟨&guard_int#64, x, f⟩) {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem guard_int_bin : GuardIntSpec := by
  intro x f os Φ pm i s r k hx0 hgp hsp hpm hj hr h11 h12 hk hl
  iintro #Hc #HR #HΦ Hs Hos HS He HA HC K
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  ihave ⟨%ps, %ht, Hps, Hk, Hcl⟩ := ty_read (x 10) k hk $$ HT
  ihave Hs := (slots_mv (k := 40) (a := x 2 - BitVec.ofNat 64 (8 * 40)) (b := x 2 - 320) (by bv_omega)) $$ Hs
  ihave ⟨H34, ⟨%w0, F0⟩, H2, ⟨%w1, F1⟩, ⟨%w2, F2⟩, ⟨%w3, F3⟩⟩ := fr6_open $$ Hs
  sl_step Hc with Hps
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with F2
  all_goals try bv_omega
  sl_step Hc with F1
  all_goals try bv_omega
  sl_step Hc with F0
  all_goals try bv_omega
  sl_step Hc with F3
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [h12]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have ht1 : s.stype.getD k 0 = AT_INT ↔ BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD k 0)) = 1#64 := by
    constructor
    · intro e; rw [e]; rfl
    · intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; simp only [AT_INT]; omega
  sl_cases hne
  · have hnb : s.stype.getD k 0 ≠ AT_INT := fun e => hne (ht1.1 e)
    ihave HT := Hcl $$ Hps Hk
    ihave ⟨⟨%v0, G0⟩, H1⟩ := slots_succ.1 $$ H2
    ihave ⟨⟨%v1, G1⟩, -⟩ := slots_succ.1 $$ H1
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with G1
    all_goals try bv_omega
    sl_step Hc with G0
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have ey : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 20 → y j = x j := by
      intro j hj a1 a2 a8 a9 a18 a20; subst hy; simp [updX, a1, a2, a8, a9, a18, a20,
        show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
    have y1 : y 1 = &guard_int+0x84#64 := by subst hy; simp [updX]
    have y2 : y 2 = x 2 - 48 := by subst hy; sl_simp <;> bv_omega
    have y8 : y 8 = x 10 := by subst hy; simp [updX]
    have y9 : y 9 = BitVec.ofNat 64 r := by subst hy; simp [updX, h11]
    have y10 : y 10 = x 10 := by subst hy; simp [updX]
    have y18 : y 18 = BitVec.ofNat 64 k := by subst hy; simp [updX, h12]
    have y20 : y 20 = 1#64 := by subst hy; simp [updX]
    have hv : BitVec.ofNat 64 r < 32#64 := by apply BitVec.lt_def.2; simp; omega
    have hw1 : (y 11).setWidth 32 = encI 48 r 5 T0 0x13 := by
      subst hy; sl_simp; rw [h11, show T0 = 5 from rfl, encI_srli hr]
      generalize BitVec.ofNat 64 r = v at hv ⊢; bv_decide
    have cv : jK x f os 40 (guardInt r k) i s Φ ⊢
        jKs x f os 40 (giRes r k { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }) Φ := by
      simp only [jK, exec_guardInt' r k i s hnb]; exact .rfl
    ihave K := cv $$ K
    ihave ⟨Hsl, Hp⟩ := (slots_split (a := x 2 - 320) (b := x 2 - 240) 10 24 (by bv_omega)).1 $$ H34
    iapply put_bin (x := y) (ws := s.buf)
      (by rw [ey 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
      (by rw [ey 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [y2]; bv_omega) hpm (by rw [y10]; exact hj) (by omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
    · rw [y2]; iapply slots_mv (by bv_omega) $$ Hp
    · rw [y10]; iexact HJ
    iintro %x3 %hc3 Hp Hos HS He HA HJ
    rw [y1, show (&guard_int+0x84#64 &&& 18446744073709551614#64) = &guard_int+0x84#64 from rfl]
    have ux : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 20 → x3 j = x j :=
      fun j hj a1 a2 a8 a9 a18 a20 => by rw [hc3 j hj, ey j hj a1 a2 a8 a9 a18 a20]
    ihave G1 := ptsN_mv (show x 2 - 40 + 8 = x 2 - 32 by bv_omega) $$ G1
    iapply gi_deopt (x := x) (y := x3) (s := { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] }) (r := r) (k := k)
      (by rw [ux 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
      (by rw [ux 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [hc3 2 (by decide), y2]) (by rw [hc3 8 (by decide), y8]) (by rw [hc3 9 (by decide), y9])
      (by rw [hc3 18 (by decide), y18]) (by rw [hc3 20 (by decide), y20]) ux hsp hpm hj hr hk (by simp; omega)
      $$ Hc HR HΦ [Hsl Hp] F0 G0 G1 F1 F2 F3 Hos HS He HA [HJ HF HG HT] K
    · iapply (slots_split (a := x 2 - 320) (b := x 2 - 240) 10 24 (by bv_omega)).2; iframe Hsl; rw [y2]
      iapply slots_mv (by bv_omega) $$ Hp
    · unfold jCore; rw [y10, hw1]; iframe HJ HF HG HT
  · have heq : s.stype.getD k 0 = AT_INT := ht1.2 (Classical.not_not.1 hne)
    ihave HT := Hcl $$ Hps Hk
    sl_regs y hy
    have ey : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 20 → y j = x j := by
      intro j hj a1 a2 a8 a9 a20; subst hy; simp [updX, a2, a8, a9, a20,
        show j ≠ 15 from fun h => hj (by subst h; decide)]
    iapply gi_tail (x := x) (y := y) (ws := s.buf) (r := r) (by subst hy; sl_simp <;> bv_omega)
      (by subst hy; simp [updX]) (by subst hy; simp [updX, h11]) ey hx0 hgp hsp hpm hj hr (by omega)
      $$ Hc HR HΦ H34 F0 H2 F1 F2 F3 Hos HS He HA HJ
    iintro %x' %hc Hs Hos HS He HA HJ
    iapply K $$ %x' %hc [Hs] Hos HS He HA
    · iapply slots_mv (by bv_omega) $$ Hs
    rw [exec_guardInt_triv' r k i s heq]
    unfold jCore; iframe HJ HF HG HT
