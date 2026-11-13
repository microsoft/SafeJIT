import SafeJIT.Jit.JState

/-! The binary spec of `guard_bool`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option maxHeartbeats 8000000 in
/-- `guard_bool` from `400057e4`: refine `k` to bool, restore the frame, and return. -/
theorem gb_tail {x y f : Nat → BitVec 64} {Φ : Byte → IP} {st : List Nat} {ss : List Int} {lt : List Nat} {k : Nat}
    (hy2 : y 2 = x 2 - 32) (hy8 : y 8 = x 10) (hy9 : y 9 = BitVec.ofNat 64 k)
    (hy : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → y k = x k)
    (hk : k < st.length) (hsp : (x 2).toNat % 16 = 0) (hx0 : x 0 = 0) (hj : (x 10).toNat % 8 = 0) :
    ⊢ textCode -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      jTypes (x 10) st ss lt -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 32) 4 -∗
        jTypes (x 10) (refineTy st ss lt k AT_BOOL).1 ss (refineTy st ss lt k AT_BOOL).2 -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&guard_bool+0x94#64, y, f⟩) {{ Φ }} := by
  iintro #Hc S0 S1 S2 S3 HT K
  have hy0 : y 0 = 0 := by rw [hy 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
  ihave ⟨%hinv, HT⟩ := ty_inv (x 10) $$ HT
  have hkq : k < ss.length := by rw [hinv.1]; exact hk
  have hsr := hinv.2.2.2.2.2.2 (ss.getD k (-1)) (by simp [List.getD_eq_getElem?_getD, hkq])
  by_cases hs : 0 ≤ ss.getD k (-1)
  · ihave ⟨%ps, %pq, %pl, %b0, %b1, %⟨hs28, hpq⟩, Hps, Hk, Hpq, Hw, Hpl, Hl, Hcl⟩ :=
      ty_refine_pos (x 10) k AT_BOOL hk (by decide) hs $$ HT
    sl_step Hc
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hk
    all_goals try (rw [hy9]; done)
    sl_step Hc
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc with Hw
    all_goals try (rw [hy9, shl2]; done)
    all_goals try bv_omega
    rw [sext_ofInt_pos hs (by omega)]
    sl_step Hc
    sl_cases hneg
    · exfalso; rw [slt_ofNat_small (n := (ss.getD k (-1)).toNat) (by omega)] at hneg; exact absurd hneg (by decide)
    sl_step Hc
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc with Hl
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have cv : ∀ a : Addr, a ↦ₘ{.own 1} ⟨rwPerm, 3#8⟩ ⊢
        a ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 AT_BOOL⟩ := fun _ => .rfl
    ihave Hk := cv (ps + BitVec.ofNat 64 k) $$ Hk
    ihave Hl := cv (pl + BitVec.ofNat 64 (ss.getD k (-1)).toNat) $$ Hl
    ihave HT := Hcl $$ Hps Hk Hpq Hw Hpl Hl
    have hcl : Clobbers x z callerSaved := by
      intro j hj; subst hz
      by_cases a2 : j = 2; · subst a2; sl_simp; rw [hy2]; bv_omega
      by_cases a1 : j = 1; · subst a1; simp [updX]
      by_cases a8 : j = 8; · subst a8; simp [updX]
      by_cases a9 : j = 9; · subst a9; simp [updX]
      by_cases a18 : j = 18; · subst a18; simp [updX]
      simp [updX, a1, a2, a8, a9, a18, show j ≠ 13 from fun h => hj (by subst h; decide),
        show j ≠ 14 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
      exact hy j hj a1 a2 a8 a9 a18
    iapply K $$ %z %hcl [S0 S1 S2 S3] HT
    iapply slots4_close; iframe S0 S1 S2 S3
  · ihave ⟨%ps, %pq, %b0, %hpq, Hps, Hk, Hpq, Hw, Hcl⟩ :=
      ty_refine_neg (x 10) k AT_BOOL hk (by decide) (by omega) $$ HT
    sl_step Hc
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hk
    all_goals try (rw [hy9]; done)
    sl_step Hc
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc with Hw
    all_goals try (rw [hy9, shl2]; done)
    all_goals try bv_omega
    sl_step Hc
    sl_cases hneg
    · sl_step Hc
      all_goals try (rw [hy2]; bv_omega)
      sl_step Hc
      all_goals try (rw [hy2]; bv_omega)
      sl_step Hc
      all_goals try (rw [hy2]; bv_omega)
      sl_step Hc
      all_goals try (rw [hy2]; bv_omega)
      sl_step Hc
      sl_step Hc
      sl_regs z hz
      have cv : ∀ a : Addr, a ↦ₘ{.own 1} ⟨rwPerm, 3#8⟩ ⊢
          a ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 AT_BOOL⟩ := fun _ => .rfl
      ihave Hk := cv (ps + BitVec.ofNat 64 k) $$ Hk
      ihave HT := Hcl $$ Hps Hk Hpq Hw
      have hcl : Clobbers x z callerSaved := by
        intro j hj; subst hz
        by_cases a2 : j = 2; · subst a2; sl_simp; rw [hy2]; bv_omega
        by_cases a1 : j = 1; · subst a1; simp [updX]
        by_cases a8 : j = 8; · subst a8; simp [updX]
        by_cases a9 : j = 9; · subst a9; simp [updX]
        by_cases a18 : j = 18; · subst a18; simp [updX]
        simp [updX, a1, a2, a8, a9, a18, show j ≠ 13 from fun h => hj (by subst h; decide),
          show j ≠ 14 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
        exact hy j hj a1 a2 a8 a9 a18
      iapply K $$ %z %hcl [S0 S1 S2 S3] HT
      iapply slots4_close; iframe S0 S1 S2 S3
    · exfalso; exact hneg (sext_ofInt_neg (by omega) (by omega))


theorem gb_deopt {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {s : JS} {k : Nat}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = x 2 - 32) (hy8 : y 8 = x 10) (hy9 : y 9 = BitVec.ofNat 64 k)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → y j = x j)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hk : k < s.stype.length)
    (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 36 -∗
      ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗
      jKs x f os 40 (refineRes k AT_BOOL (deoptRes BEQ T0 ZERO s)) Φ -∗
      WP (AExpr.run ⟨&guard_bool+0x4c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs F0 F1 F2 F3 Hos HS He HA HC K
  have hx0 : x 0 = 0 := by rw [← hy 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hy0
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  unfold jGuards
  icases HG with ⟨%vs, %hv, Hgs, Hng, Htot⟩
  obtain ⟨hg64, hvs, htk⟩ := hv
  sl_step Hc
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_step Hc
  rw [sext_ofNat (show s.guards.length < 2 ^ 31 by omega)] at *
  sl_cases hfull
  · have h64 : s.guards.length = 64 := by
      have := congrArg BitVec.toNat hfull; simp at this; omega
    unfold jFailed
    sl_step Hc
    sl_step Hc
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_regs u hu
    iapply gb_tail (x := x) (y := u) (by subst hu; simp [updX, hy2]) (by subst hu; simp [updX, hy8])
      (by subst hu; simp [updX, hy9])
      (fun j a0 a1 a2 a8 a9 a18 => by
        subst hu
        simp [updX, show j ≠ 15 from fun h => a0 (by subst h; decide), show j ≠ 18 from a18]
        exact hy j a0 a1 a2 a8 a9 a18) hk hsp hx0 hj $$ Hc F0 F1 F2 F3 HT
    iintro %x' %hc S4 HT
    iapply K $$ %x' %hc [Hs S4] Hos HS He HA
    · iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 40)) (b := x 2 - 32) 36 4 (by bv_omega)).2
      iframe Hs S4
    rw [deoptRes, if_pos h64]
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
    sl_step Hc
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have zy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 18 → z j = y j := by
      intro j hj a1 a18; subst hz; simp [updX, a1, a18, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
    have z1 : z 1 = &guard_bool+0x70#64 := by subst hz; simp [updX]
    have z2 : z 2 = x 2 - 32 := by rw [zy 2 (by decide) (by decide) (by decide), hy2]
    have z8 : z 8 = x 10 := by rw [zy 8 (by decide) (by decide) (by decide), hy8]
    have z9 : z 9 = BitVec.ofNat 64 k := by rw [zy 9 (by decide) (by decide) (by decide), hy9]
    have z18 : z 18 = BitVec.ofNat 64 s.guards.length := by subst hz; simp [updX]
    have z10 : z 10 = x 10 := by subst hz; simp [updX, hy8]
    have hw3 : (z 11).setWidth 32 = encB 0 ZERO T0 BEQ := by subst hz; sl_simp; decide
    have zx : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → z j = x j := by
      intro j hj a1 a2 a8 a9 a18; rw [zy j hj a1 a18, hy j hj a1 a2 a8 a9 a18]
    ihave ⟨Hsl, Hp⟩ := (slots_split (b := x 2 - 224) 12 24 (by bv_omega)).1 $$ Hs
    iapply put_bin (x := z) (ws := s.buf)
      (by rw [zx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
      (by rw [zy 3 (by decide) (by decide) (by decide)]; exact hy3)
      (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) (by omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
    · rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
    · rw [z10]; iexact HJ
    iintro %x3 %hc3 Hp Hos HS He HA HJ
    rw [z1, show (&guard_bool+0x70#64 &&& 18446744073709551614#64) = &guard_bool+0x70#64 from rfl]
    have u8 : x3 8 = x 10 := by rw [hc3 8 (by decide), z8]
    have u18 : x3 18 = BitVec.ofNat 64 s.guards.length := by rw [hc3 18 (by decide), z18]
    rw [z10] at *
    unfold jBuf; icases HJ with ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
    ihave ⟨Hg, Hgk⟩ := code_upd vs [] (x 10 + 56#64) s.guards.length (by omega) $$ [Hgs]
    · rw [List.append_nil]; iexact Hgs
    sl_step Hc
    all_goals try (rw [u8]; bv_omega)
    sl_step Hc
    all_goals try (rw [u8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hg
    all_goals try (rw [u8, u18, show ∀ a : BitVec 64, a <<< 2#6 = a * 4 from fun a => by bv_decide]; bv_omega)
    sl_step Hc
    sl_step Hc
    all_goals try (rw [u8]; bv_omega)
    sl_regs u hu
    simp only [List.length_append, List.length_singleton] at *
    rw [ex_sext_add, ex_sext_add, ex_ofNat_add1, ofNat_add_m1, ofNat_add_one] at *
    have ux : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → u j = x j := by
      intro j hj a1 a2 a8 a9 a18; subst hu
      simp [updX, a18, show j ≠ 14 from fun h => hj (by subst h; decide),
        show j ≠ 15 from fun h => hj (by subst h; decide)]
      rw [hc3 j hj, zx j hj a1 a2 a8 a9 a18]
    iapply gb_tail (x := x) (y := u) (by subst hu; simp [updX]; rw [hc3 2 (by decide), z2]; bv_omega)
      (by subst hu; simp [updX]; exact u8) (by subst hu; simp [updX]; rw [hc3 9 (by decide), z9]) ux hk hsp hx0 hj
      $$ Hc F0 F1 F2 F3 HT
    iintro %x' %hc S4 HT
    ihave Hgs := Hgk $$ %(BitVec.ofNat 32 s.buf.length) Hg
    iapply K $$ %x' %hc [Hsl Hp S4] Hos HS He HA
    · iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 40)) (b := x 2 - 32) 36 4 (by bv_omega)).2
      iframe S4
      iapply (slots_split (b := x 2 - 224) 12 24 (by bv_omega)).2; iframe Hsl; rw [z2]
      iapply slots_mv (by bv_omega) $$ Hp
    rw [deoptRes, if_neg (by omega)]
    unfold refineRes jCore
    dsimp only
    iframe HT HF
    isplitl [Hbp Hlen Hcap Hold]
    · unfold jBuf; iexists b; iexists cap; iexists rest
      rw [hw3] at hinv ⊢
      isplitr; · ipureintro; simpa using hinv
      simp only [List.length_append, List.length_singleton]
      iframe Hbp Hlen Hcap Hold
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

def GuardBoolSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (i : JIn) (s : JS)
  (k : Nat), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 →
  x 11 = BitVec.ofNat 64 k → k < s.stype.length → s.buf.length + 3 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 40 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗
    jK x f os 40 (guardBool A0 k) i s Φ -∗ WP (AExpr.run ⟨&guard_bool#64, x, f⟩) {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem guard_bool_bin : GuardBoolSpec := by
  intro x f os Φ pm i s k hx0 hgp hsp hpm hj h11 hk hl
  iintro #Hc #HR #HΦ Hs Hos HS He HA HC K
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  ihave ⟨%ps, %ht, Hps, Hk, Hcl⟩ := ty_read (x 10) k hk $$ HT
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [h11]; done)
  sl_step Hc
  sl_step Hc
  have ht3 : s.stype.getD k 0 = AT_BOOL ↔ BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD k 0)) = 3#64 := by
    constructor
    · intro e; rw [e]; rfl
    · intro e; have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; simp only [AT_BOOL]; omega
  sl_cases heq
  · sl_step Hc
    sl_regs y hy
    ihave HT := Hcl $$ Hps Hk
    have hcl : Clobbers x y callerSaved := by
      intro j hj; subst hy
      simp [updX, show j ≠ 14 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
    iapply K $$ %y %hcl Hs Hos HS He HA
    rw [exec_guardBool_triv (by simpa using ht3.2 heq)]
    unfold jCore; iframe HJ HF HG HT
  · have hnb : s.stype.getD k 0 ≠ AT_BOOL := fun e => heq (ht3.1 e)
    ihave HT := Hcl $$ Hps Hk
    ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 40)) (b := x 2 - 32) 36 4
      (by bv_omega)).1 $$ Hs
    ihave ⟨⟨%w0, F0⟩, H4⟩ := slots_succ.1 $$ H4
    ihave ⟨⟨%w1, F1⟩, H4⟩ := slots_succ.1 $$ H4
    ihave ⟨⟨%w2, F2⟩, H4⟩ := slots_succ.1 $$ H4
    ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ H4
    sl_step Hc
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have ey : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → y j = x j := by
      intro j hj a1 a2 a8 a9 a18; subst hy; simp [updX, a1, a2, a8, a9, a18,
        show j ≠ 10 from fun h => hj (by subst h; decide), show j ≠ 11 from fun h => hj (by subst h; decide),
        show j ≠ 14 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
    have y1 : y 1 = &guard_bool+0x3c#64 := by subst hy; simp [updX]
    have y2 : y 2 = x 2 - 32 := by subst hy; sl_simp <;> bv_omega
    have y8 : y 8 = x 10 := by subst hy; simp [updX]
    have y9 : y 9 = BitVec.ofNat 64 k := by subst hy; simp [updX, h11]
    have y10 : y 10 = x 10 := by subst hy; simp [updX]
    have hw1 : (y 11).setWidth 32 = encR 0 S3 A0 4 T0 0x33 := by subst hy; sl_simp; decide
    ihave ⟨Hsl, Hp⟩ := (slots_split (b := x 2 - 224) 12 24 (by bv_omega)).1 $$ Hs
    iapply put_bin (x := y) (ws := s.buf)
      (by rw [ey 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
      (by rw [ey 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [y2]; bv_omega) hpm (by rw [y10]; exact hj) (by omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
    · rw [y2]; iapply slots_mv (by bv_omega) $$ Hp
    · rw [y10]; iexact HJ
    iintro %x1 %hc1 Hp Hos HS He HA HJ
    rw [y1, show (&guard_bool+0x3c#64 &&& 18446744073709551614#64) = &guard_bool+0x3c#64 from rfl]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have ez : ∀ j, j ∉ callerSaved → j ≠ 1 → z j = x1 j := by
      intro j hj a1; subst hz; simp [updX, a1, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide)]
    have zx : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → z j = x j := by
      intro j hj a1 a2 a8 a9 a18; rw [ez j hj a1, hc1 j hj, ey j hj a1 a2 a8 a9 a18]
    have z1 : z 1 = &guard_bool+0x4c#64 := by subst hz; simp [updX]
    have z2 : z 2 = x 2 - 32 := by rw [ez 2 (by decide) (by decide), hc1 2 (by decide), y2]
    have z8 : z 8 = x 10 := by rw [ez 8 (by decide) (by decide), hc1 8 (by decide), y8]
    have z9 : z 9 = BitVec.ofNat 64 k := by rw [ez 9 (by decide) (by decide), hc1 9 (by decide), y9]
    have z10 : z 10 = x 10 := by subst hz; simp [updX]; rw [hc1 8 (by decide), y8]
    have hw2 : (z 11).setWidth 32 = encI 2 T0 3 T0 0x13 := by subst hz; sl_simp; decide
    iapply put_bin (x := z) (ws := s.buf ++ [(y 11).setWidth 32])
      (by rw [zx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
      (by rw [zx 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) (by simp; omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
    · rw [z2, y2]; iexact Hp
    · rw [z10, y10]; iexact HJ
    iintro %x2 %hc2 Hp Hos HS He HA HJ
    rw [z1, show (&guard_bool+0x4c#64 &&& 18446744073709551614#64) = &guard_bool+0x4c#64 from rfl]
    have xz : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → x2 j = x j := by
      intro j hj a1 a2 a8 a9 a18; rw [hc2 j hj, zx j hj a1 a2 a8 a9 a18]
    iapply gb_deopt (x := x) (y := x2) (s := { s with buf := s.buf ++ [encR 0 S3 A0 4 T0 0x33] ++ [encI 2 T0 3 T0 0x13] })
      (by rw [xz 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
      (by rw [xz 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [hc2 2 (by decide), z2]) (by rw [hc2 8 (by decide), z8]) (by rw [hc2 9 (by decide), z9]) xz
      hsp hpm hj hk (by simp; omega) $$ Hc HR HΦ [Hsl Hp] F0 [F1] [F2] [F3] Hos HS He HA [HJ HF HG HT]
    · iapply (slots_split (b := x 2 - 224) 12 24 (by bv_omega)).2; iframe Hsl; rw [z2]
      iapply slots_mv (by bv_omega) $$ Hp
    · iapply ptsN_mv (by bv_omega) $$ F1
    · iapply ptsN_mv (by bv_omega) $$ F2
    · iapply ptsN_mv (by bv_omega) $$ F3
    · unfold jCore; rw [z10, hw1, hw2]; iframe HJ HF HG HT
    have cv : jK x f os 40 (guardBool A0 k) i s Φ ⊢
        jKs x f os 40 (refineRes k AT_BOOL (deoptRes BEQ T0 ZERO
          { s with buf := s.buf ++ [encR 0 S3 A0 4 T0 0x33] ++ [encI 2 T0 3 T0 0x13] })) Φ := by
      simp only [jK, exec_guardBool' k i s hnb]; exact .rfl
    ihave K := cv $$ K
    iexact K

end SafeJIT.Jit
