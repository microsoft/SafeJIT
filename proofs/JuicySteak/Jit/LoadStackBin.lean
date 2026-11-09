import JuicySteak.Jit.LdxBin

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem ex32 (m : Nat) : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m := by
  apply BitVec.eq_of_toNat_eq; simp
theorem ls_e1 {a b : Nat} (h : a + b < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (@BitVec.signExtend (8 * 4) 64 (BitVec.ofNat 32 a)) +
      BitVec.extractLsb' 0 32 (BitVec.ofNat 64 b)) = BitVec.ofNat 64 (a + b) := by
  rw [show @BitVec.signExtend (8 * 4) 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a from sext_ofNat (by omega),
    ex32, ex32, ← BitVec.ofNat_add]; exact sext_ofNat h

theorem ls_e2 {n : Nat} (h : 8 * n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) <<< 3#5) = BitVec.ofNat 64 (8 * n) := by
  rw [ex32, show BitVec.ofNat 32 n <<< 3#5 = BitVec.ofNat 32 (8 * n) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega]
  exact sext_ofNat h
theorem ls_e3 {m : Nat} (h : m + 2048 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m) + 2048#32) = BitVec.ofNat 64 (m + 2048) := by
  rw [ex32, show (2048#32) = BitVec.ofNat 32 2048 from rfl, ← BitVec.ofNat_add]; exact sext_ofNat h

theorem ls_word (n rd : Nat) (hn : n < 256) (hrd : rd < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) <<< 23#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5) ||| 307203#64))) =
      encI ((n : Int) * 8) S1 3 rd 3 := by
  have e : BitVec.ofInt 12 ((n : Int) * 8) = (BitVec.ofNat 64 n * 8#64).setWidth 12 := by
    rw [show ((n : Int) * 8) = ((8 * n : Nat) : Int) by omega, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
  unfold encI
  rw [e, ofNat32_of_lt hrd, show S1 = 9 from rfl]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have : BitVec.ofNat 64 n < 256#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at *
  generalize BitVec.ofNat 64 n = N at *
  bv_decide

variable [G : JuicyGS]

/-- `load_stack(j, rd, k)` (`400056ac`): `LDX(j, rd, S1, (fn->nlocals + k) * 8)`. -/
def LoadStackSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (ws : List W)
  (rd k nl : Nat) (fp : Addr) (dq : DFrac), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true →
  (x 10).toNat % 8 = 0 → fp.toNat % 8 = 0 → rd < 32 → x 11 = BitVec.ofNat 64 rd → x 12 = BitVec.ofNat 64 k →
  nl + k < 2 ^ 20 → ws.length + 7 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 nl) -∗
    ptsN (x 10) dq rwPerm 8 fp -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 40 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) ws -∗
    (ptsN (x 10) dq rwPerm 8 fp -∗ emK x f os 40 7 ws (LDX rd S1 (((nl + k : Nat) : Int) * 8)) Φ) -∗
    WP (AExpr.run ⟨&load_stack#64, x, f⟩) {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem load_stack_bin : LoadStackSpec := by
  intro x f os Φ pm ws rd k nl fp dq hx0 hgp hsp hpm hj hfp hrd h11 h12 hn hl
  iintro #Hc #HR #HΦ #Hnl Hfn Hs Hos HS He HA HJ K
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 40)) (b := x 2 - 32) 36 4
    (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, F0⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w1, F1⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w2, F2⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ H4
  sl_step Hc with Hfn
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with F1
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with F3
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [h12] at *
  rw [ls_e1 (show nl + k < 2 ^ 31 by omega), ls_e2 (show 8 * (nl + k) < 2 ^ 31 by omega),
    ls_e3 (show 8 * (nl + k) + 2048 < 2 ^ 31 by omega)]
  have hoff : ((((nl + k : Nat) : Int) * 8) : Int) = ((8 * (nl + k) : Nat) : Int) := by omega
  sl_cases hsm
  · have hbig : ¬(-2048 ≤ (((nl + k : Nat) : Int) * 8) ∧ (((nl + k : Nat) : Int) * 8) < 2048) := by
      intro ⟨_, h⟩; apply hsm; apply BitVec.lt_def.2; simp; omega
    sl_step Hc
    sl_step Hc with F2
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have ey : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → y j = x j := by
      intro j hj a1 a2 a8 a9; subst hy; simp [updX, a1, a2, a8, a9,
        show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 12 from fun h => hj (by subst h; decide),
        show j ≠ 13 from fun h => hj (by subst h; decide), show j ≠ 14 from fun h => hj (by subst h; decide),
        show j ≠ 15 from fun h => hj (by subst h; decide)]
    have y1 : y 1 = &load_stack+0x6c#64 := by subst hy; simp [updX]
    have y2 : y 2 = x 2 - 32 := by subst hy; sl_simp <;> bv_omega
    have y8 : y 8 = x 10 := by subst hy; simp [updX]
    have y9 : y 9 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) <<< 7#5) := by subst hy; simp [updX]
    have y10 : y 10 = x 10 := by subst hy; simp [updX]
    have y12 : y 12 = BitVec.ofNat 64 (8 * (nl + k)) := by subst hy; simp [updX]
    have y0 : y 0 = 0 := by rw [ey 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
    have y3 : y 3 = gpAddr := by
      rw [ey 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp
    have yt : (y 12).toInt = (((nl + k : Nat) : Int) * 8) := by
      rw [y12, hoff, ← BitVec.ofInt_natCast, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    iapply li_bin 1 (by omega) y f os Φ pm ws 31 y0 y3 (by rw [y2]; bv_omega) hpm (by rw [y10]; exact hj)
      (by omega) (by subst hy; simp [updX]) (by rw [yt]; omega) (by omega)
      $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
    · iapply slots_mvk (by simp only [liN]; rw [y2]; bv_omega) (by simp [liN]) $$ Hs
    · rw [y10]; iexact HJ
    iintro %x1 %L1 %⟨hc1, hE1, hL1⟩ Hsl Hos HS He HA HJ
    rw [y1, show (&load_stack+0x6c#64 &&& 18446744073709551614#64) = &load_stack+0x6c#64 from rfl]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have x18 : x1 8 = x 10 := by rw [hc1 8 (by decide), y8]
    have hw1 : (z 11).setWidth 32 = encR 0 S1 T6 0 T6 0x33 := by
      subst hz; sl_simp; exact add_word 9 (by decide)
    have ez : ∀ j, j ∉ callerSaved → j ≠ 1 → z j = x1 j := by
      intro j hj a1; subst hz; simp [updX, a1, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide)]
    have z1 : z 1 = &load_stack+0x7c#64 := by subst hz; simp [updX]
    have zx : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → z j = x j := by
      intro j hj a1 a2 a8 a9; rw [ez j hj a1, hc1 j hj, ey j hj a1 a2 a8 a9]
    have z2 : z 2 = x 2 - 32 := by rw [ez 2 (by decide) (by decide), hc1 2 (by decide), y2]
    have z8 : z 8 = x 10 := by rw [ez 8 (by decide) (by decide), x18]
    have z9 : z 9 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) <<< 7#5) := by
      rw [ez 9 (by decide) (by decide), hc1 9 (by decide), y9]
    have z10 : z 10 = x 10 := by subst hz; simp [updX]; exact x18
    ihave Hsl := slots_mvk (b := x 2 - BitVec.ofNat 64 (8 * 40)) (k' := 12 + 24)
      (by simp only [liN]; rw [y2]; bv_omega) (by simp [liN]) $$ Hsl
    ihave ⟨Hsl, Hp⟩ := (slots_split (b := x 2 - 224) 12 24 (by bv_omega)).1 $$ Hsl
    iapply put_bin (x := z) (ws := ws ++ L1)
      (by rw [zx 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
      (by rw [zx 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) (by simp; omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
    · rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
    · rw [z10, y10]; iexact HJ
    iintro %x2 %hc2 Hp Hos HS He HA HJ
    rw [z1, show (&load_stack+0x7c#64 &&& 18446744073709551614#64) = &load_stack+0x7c#64 from rfl]
    have x28 : x2 8 = x 10 := by rw [hc2 8 (by decide), z8]
    have x29 : x2 9 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) <<< 7#5) := by
      rw [hc2 9 (by decide), z9]
    have x22 : x2 2 = x 2 - 32 := by rw [hc2 2 (by decide), z2]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with F2
    all_goals try bv_omega
    sl_step Hc with F3
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc with F1
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have hw2 : (u 11).setWidth 32 = encI 0 T6 3 rd 3 := by
      subst hu; sl_simp; rw [x29, h11]; exact ld0_word rd hrd
    have ux : ∀ j, j ∉ callerSaved → u j = x j := by
      intro j hj; subst hu
      by_cases a2 : j = 2; · subst a2; sl_simp; rw [x22]; bv_omega
      by_cases a1 : j = 1; · subst a1; simp [updX]
      by_cases a8 : j = 8; · subst a8; simp [updX]
      by_cases a9 : j = 9; · subst a9; simp [updX]
      simp [updX, a1, a2, a8, a9, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide)]
      rw [hc2 j hj, zx j hj a1 a2 a8 a9]
    have u10 : u 10 = x 10 := by subst hu; simp [updX]; exact x28
    have u1 := ux 1 (by decide); have u2 := ux 2 (by decide)
    ihave ⟨Hs16, Hs24⟩ := ldx_close (x 2) $$ [Hsl Hp F0 F1 F2 F3]
    · isplitl [Hsl Hp]
      · iapply (slots_split (b := x 2 - 224) 12 24 (by bv_omega)).2; iframe Hsl; rw [z2]
        iapply slots_mv (by bv_omega) $$ Hp
      isplitl [F0]; · iexact F0
      isplitl [F1]; · iexact F1
      isplitl [F2]; · iexact F2
      iexact F3
    iapply put_bin (x := u) (ws := (ws ++ L1) ++ [(z 11).setWidth 32]) (by rw [ux 0 (by decide)]; exact hx0)
      (by rw [ux 3 (by decide)]; exact hgp) (by rw [u2]; exact hsp) hpm (by rw [u10]; exact hj) (by simp; omega)
      $$ Hc HR HΦ [Hs24] Hos HS He HA [HJ]
    · rw [u2]; iexact Hs24
    · rw [u10, z10]; iexact HJ
    iintro %x3 %hc3 Hp Hos HS He HA HJ
    rw [u1]
    have hE1' : Emits (LI T6 (((nl + k : Nat) : Int) * 8)) L1 := by rw [yt] at hE1; exact hE1
    have hem : Emits (LDX rd S1 (((nl + k : Nat) : Int) * 8))
        (L1 ++ [encR 0 S1 T6 0 T6 0x33, encI 0 T6 3 rd 3]) := by
      intro i s; rw [LDX, if_neg hbig]; simp only [exec_bind, hE1' i s]; simp [ADD, LD, put]
    have hK : Clobbers x x3 callerSaved ∧ Emits (LDX rd S1 (((nl + k : Nat) : Int) * 8))
        (L1 ++ [encR 0 S1 T6 0 T6 0x33, encI 0 T6 3 rd 3]) ∧
        (L1 ++ [encR 0 S1 T6 0 T6 0x33, encI 0 T6 3 rd 3]).length ≤ 7 :=
      ⟨Clobbers.trans ux hc3, hem, by simp; omega⟩
    iapply K $$ [Hfn] %x3 %(L1 ++ [encR 0 S1 T6 0 T6 0x33, encI 0 T6 3 rd 3]) %hK [Hs16 Hp] Hos HS He HA [HJ]
    · iexact Hfn
    · rw [u2]; iapply (ldx_open (x 2)).2; iframe Hs16; iexact Hp
    rw [u10, hw2, hw1]; simp only [List.append_assoc, List.singleton_append]; iexact HJ
  · have hsm2 : 8 * (nl + k) < 2048 := by
      have := Classical.not_not.1 hsm; have := BitVec.lt_def.1 this; simp at this; omega
    have hsm' : -2048 ≤ (((nl + k : Nat) : Int) * 8) ∧ (((nl + k : Nat) : Int) * 8) < 2048 := by omega
    sl_step Hc
    sl_step Hc
    sl_step Hc with F3
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc with F1
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have ey : ∀ j, j ∉ callerSaved → y j = x j := by
      intro j hj; subst hy; by_cases a2 : j = 2
      · subst a2; sl_simp; bv_omega
      by_cases a1 : j = 1; · subst a1; simp [updX]
      by_cases a9 : j = 9; · subst a9; simp [updX]
      simp [updX, a2, a1, a9, show j ≠ 11 from fun h => hj (by subst h; decide),
        show j ≠ 12 from fun h => hj (by subst h; decide), show j ≠ 13 from fun h => hj (by subst h; decide),
        show j ≠ 14 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
    have hw : (y 11).setWidth 32 = encI (((nl + k : Nat) : Int) * 8) S1 3 rd 3 := by
      subst hy; sl_simp; rw [h11]; exact ls_word _ _ (by omega) hrd
    have e1 := ey 1 (by decide); have e2 := ey 2 (by decide); have e10 : y 10 = x 10 := by subst hy; simp [updX]
    ihave ⟨Hs16, Hs24⟩ := ldx_close (x 2) $$ [Hs F0 F1 F2 F3]
    · isplitl [Hs]; · iexact Hs
      isplitl [F0]; · iexact F0
      isplitl [F1]; · iexact F1
      isplitl [F2]; · iexact F2
      iexact F3
    iapply put_bin (x := y) (ws := ws) (by rw [ey 0 (by decide)]; exact hx0) (by rw [ey 3 (by decide)]; exact hgp)
      (by rw [e2]; exact hsp) hpm (by rw [e10]; exact hj) (by omega) $$ Hc HR HΦ [Hs24] Hos HS He HA [HJ]
    · rw [e2]; iexact Hs24
    · rw [e10]; iexact HJ
    iintro %x' %hc Hsl Hos HS He HA HJ
    rw [e1]
    have hem : Emits (LDX rd S1 (((nl + k : Nat) : Int) * 8)) [encI (((nl + k : Nat) : Int) * 8) S1 3 rd 3] := by
      intro i s; rw [LDX, if_pos hsm']; rfl
    have hK : Clobbers x x' callerSaved ∧ Emits (LDX rd S1 (((nl + k : Nat) : Int) * 8))
      [encI (((nl + k : Nat) : Int) * 8) S1 3 rd 3] ∧ [encI (((nl + k : Nat) : Int) * 8) S1 3 rd 3].length ≤ 7 :=
      ⟨Clobbers.trans ey hc, hem, by simp⟩
    iapply K $$ [Hfn] %x' %([encI (((nl + k : Nat) : Int) * 8) S1 3 rd 3] : List W) %hK [Hs16 Hsl] Hos HS He HA [HJ]
    · iexact Hfn
    · rw [e2]; iapply (ldx_open (x 2)).2; iframe Hs16; iexact Hsl
    rw [e10, ← hw]; iexact HJ

end JuicySteak.Jit
