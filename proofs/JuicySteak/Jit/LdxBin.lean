import JuicySteak.Jit.LiBin

/-! Binary specs of the `LDX`/`SDX` emitters: loads and stores with arbitrary 32-bit offsets. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem Emits_bind {m1 m2 : JM Unit} {L1 L2 : List W} (h1 : Emits m1 L1) (h2 : Emits m2 L2) :
    Emits (m1 >>= fun _ => m2) (L1 ++ L2) := by
  intro i s; simp only [exec_bind, h1 i s, h2 i, List.append_assoc]

theorem ldx_small_iff (V : BitVec 64) (h : -2 ^ 31 ≤ V.toInt ∧ V.toInt < 2 ^ 31) :
    BitVec.signExtend 64 (2048#32 + BitVec.extractLsb' 0 32 V) < 4096#64 ↔ (-2048 ≤ V.toInt ∧ V.toInt < 2048) := by
  rw [← li_small_iff]; have := (li_32_iff V).2 h
  constructor <;> intro h' <;> bv_decide

theorem ldx_word (V : BitVec 64) (rd base : Nat) (hrd : rd < 32) (hb : base < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 V)) <<< 20#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 base) <<< 15#5) ||| 12291#64))) =
      encI V.toInt base 3 rd 3 := by
  unfold encI
  rw [show BitVec.ofInt 12 V.toInt = V.signExtend 12 from rfl, ofNat32_of_lt hrd, ofNat32_of_lt hb]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have : BitVec.ofNat 64 base < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at *
  generalize BitVec.ofNat 64 base = B at *
  bv_decide

theorem add_word (base : Nat) (hb : base < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 base) <<< 20#5) ||| 1019827#64))) =
      encR 0 base T6 0 T6 51 := by
  unfold encR
  rw [ofNat32_of_lt hb, show T6 = 31 from rfl]
  have : BitVec.ofNat 64 base < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 base = B at *
  bv_decide

theorem ld0_word (rd : Nat) (hrd : rd < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (1028099#64 ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 7#5)))) =
      encI 0 T6 3 rd 3 := by
  unfold encI
  rw [ofNat32_of_lt hrd, show T6 = 31 from rfl]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at *
  bv_decide

theorem sdx_word (V : BitVec 64) (rd base : Nat) (hrd : rd < 32) (hb : base < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 V)) <<< 7#5) &&&
          3968#64 |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 20#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 base) <<< 15#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32
          (BitVec.signExtend 64 ((BitVec.extractLsb' 0 32 V).sshiftRight 5)) <<< 25#5) ||| 12323#64))) =
      encS V.toInt rd base 3 35 := by
  unfold encS
  rw [show BitVec.ofInt 12 V.toInt = V.signExtend 12 from rfl, ofNat32_of_lt hrd, ofNat32_of_lt hb]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have : BitVec.ofNat 64 base < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at *
  generalize BitVec.ofNat 64 base = B at *
  bv_decide

theorem sd0_word (rd : Nat) (hrd : rd < 32) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (1028131#64 ||| BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rd) <<< 20#5)))) =
      encS 0 rd T6 3 35 := by
  unfold encS
  rw [ofNat32_of_lt hrd, show T6 = 31 from rfl]
  have : BitVec.ofNat 64 rd < 32#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rd = R at *
  bv_decide

variable [G : JuicyGS]

theorem ldx_open (a : Addr) : slots (a - BitVec.ofNat 64 (8 * 40)) 40 ⊣⊢
    slots (a - BitVec.ofNat 64 (8 * 40)) 16 ∗ slots (a - 192) 24 :=
  slots_split 16 24 (by bv_omega)

theorem ldx_close (a : Addr) {w0 w1 w2 w3 : BitVec 64} :
    slots (a - BitVec.ofNat 64 (8 * 40)) 36 ∗ ptsN (a - 32) (.own 1) rwPerm 8 w0 ∗
      ptsN (a - 32 + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a - 32 + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a - 32 + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ⊢
    slots (a - BitVec.ofNat 64 (8 * 40)) 16 ∗ slots (a - 192) 24 := by
  refine .trans ?_ (ldx_open a).1
  iintro ⟨Hs, F0, F1, F2, F3⟩
  iapply (slots_split (b := a - 32) 36 4 (by bv_omega)).2
  iframe Hs
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  simp only [slots]; iempintro

def LDXSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (ws : List W)
  (rd base : Nat) (off : Int), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 →
  rd < 32 → base < 32 → x 11 = BitVec.ofNat 64 rd → x 12 = BitVec.ofNat 64 base → x 13 = BitVec.ofInt 64 off →
  -2 ^ 31 ≤ off → off < 2 ^ 31 → ws.length + 7 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 40 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) ws -∗
    emK x f os 40 7 ws (LDX rd base off) Φ -∗ WP (AExpr.run ⟨0x4000535c#64, x, f⟩) {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem ldx_bin : LDXSpec := by
  intro x f os Φ pm ws rd base off hx0 hgp hsp hpm hj hrd hbase h11 h12 h13 ho1 ho2 hl
  iintro #Hc #HR #HΦ Hs Hos HS He HA HJ K
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 40)) (b := x 2 - 32) 36 4
    (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, F0⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w1, F1⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w2, F2⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ H4
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with F2
  all_goals try bv_omega
  sl_step Hc with F0
  all_goals try bv_omega
  sl_step Hc with F3
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have h13' : (x 13).toInt = off := by rw [h13, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have hsmi := ldx_small_iff (x 13) (by rw [h13']; omega)
  rw [h13'] at hsmi
  sl_cases hsm
  · have hsm' : ¬(-2048 ≤ off ∧ off < 2048) := fun h => hsm (hsmi.2 h)
    sl_step Hc
    sl_step Hc
    sl_step Hc with F1
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have ey : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → y j = x j := by
      intro j hj a1 a2 a8 a9 a18; subst hy; simp [updX, a1, a2, a8, a9, a18,
        show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 12 from fun h => hj (by subst h; decide),
        show j ≠ 15 from fun h => hj (by subst h; decide), show j ≠ 16 from fun h => hj (by subst h; decide)]
    have y1 : y 1 = 0x400053d4#64 := by subst hy; simp [updX]
    have y2 : y 2 = x 2 - 32 := by subst hy; sl_simp <;> bv_omega
    have y8 : y 8 = x 12 := by subst hy; simp [updX]
    have y9 : y 9 = x 10 := by subst hy; simp [updX]
    have y10 : y 10 = x 10 := by subst hy; simp [updX]
    have y12 : y 12 = x 13 := by subst hy; simp [updX]
    have y18 : y 18 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) <<< 7#5) := by subst hy; simp [updX]
    have y0 : y 0 = 0 := by rw [ey 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
    have y3 : y 3 = gpAddr := by
      rw [ey 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp
    have yt : (y 12).toInt = off := by rw [y12, h13']
    iapply li_bin 1 (by omega) y f os Φ pm ws 31 y0 y3 (by rw [y2]; bv_omega) hpm (by rw [y10]; exact hj)
      (by omega) (by subst hy; simp [updX]) (by rw [yt]; omega) (by rw [yt]; omega) (by omega)
      $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
    · iapply slots_mvk (by simp only [liN]; rw [y2]; bv_omega) (by simp [liN]) $$ Hs
    · rw [y10]; iexact HJ
    iintro %x1 %L1 %⟨hc1, hE1, hL1⟩ Hsl Hos HS He HA HJ
    rw [y1, show (0x400053d4#64 &&& 18446744073709551614#64) = 0x400053d4#64 from rfl]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have x18 : x1 8 = BitVec.ofNat 64 base := by rw [hc1 8 (by decide), y8, h12]
    have hw1 : (z 11).setWidth 32 = encR 0 base T6 0 T6 0x33 := by
      subst hz; sl_simp; rw [x18]; exact add_word base hbase
    have ez : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 8 → z j = x1 j := by
      intro j hj a1 a8; subst hz; simp [updX, a1, a8, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
    have z1 : z 1 = 0x400053f0#64 := by subst hz; simp [updX]
    have zx : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → z j = x j := by
      intro j hj a1 a2 a8 a9 a18; rw [ez j hj a1 a8, hc1 j hj, ey j hj a1 a2 a8 a9 a18]
    have z2 : z 2 = x 2 - 32 := by rw [ez 2 (by decide) (by decide) (by decide), hc1 2 (by decide), y2]
    have z9 : z 9 = x 10 := by rw [ez 9 (by decide) (by decide) (by decide), hc1 9 (by decide), y9]
    have z18 : z 18 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) <<< 7#5) := by
      rw [ez 18 (by decide) (by decide) (by decide), hc1 18 (by decide), y18]
    have z10 : z 10 = x 10 := by subst hz; simp [updX]; rw [hc1 9 (by decide), y9]
    ihave Hsl := slots_mvk (b := x 2 - BitVec.ofNat 64 (8 * 40)) (k' := 12 + 24)
      (by simp only [liN]; rw [y2]; bv_omega) (by simp [liN]) $$ Hsl
    ihave ⟨Hsl, Hp⟩ := (slots_split (b := x 2 - 224) 12 24 (by bv_omega)).1 $$ Hsl
    iapply put_bin (x := z) (ws := ws ++ L1)
      (by rw [zx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
      (by rw [zx 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) (by simp; omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
    · rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
    · rw [z10, y10]; iexact HJ
    iintro %x2 %hc2 Hp Hos HS He HA HJ
    rw [z1, show (0x400053f0#64 &&& 18446744073709551614#64) = 0x400053f0#64 from rfl]
    have x29 : x2 9 = x 10 := by rw [hc2 9 (by decide), z9]
    have x218 : x2 18 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) <<< 7#5) := by
      rw [hc2 18 (by decide), z18]
    have x22 : x2 2 = x 2 - 32 := by rw [hc2 2 (by decide), z2]
    sl_step Hc
    sl_step Hc with F2
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc with F3
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc with F0
    all_goals try bv_omega
    sl_step Hc with F1
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have hw2 : (u 11).setWidth 32 = encI 0 T6 3 rd 3 := by
      subst hu; sl_simp; rw [x218, h11]; exact ld0_word rd hrd
    have ux : ∀ j, j ∉ callerSaved → u j = x j := by
      intro j hj; subst hu
      by_cases a2 : j = 2; · subst a2; sl_simp; rw [x22]; bv_omega
      by_cases a1 : j = 1; · subst a1; simp [updX]
      by_cases a8 : j = 8; · subst a8; simp [updX]
      by_cases a9 : j = 9; · subst a9; simp [updX]
      by_cases a18 : j = 18; · subst a18; simp [updX]
      simp [updX, a1, a2, a8, a9, a18, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide)]
      rw [hc2 j hj, zx j hj a1 a2 a8 a9 a18]
    have u10 : u 10 = x 10 := by subst hu; simp [updX]; exact x29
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
    have hE1' : Emits (LI T6 off) L1 := by rw [yt] at hE1; exact hE1
    have hem : Emits (LDX rd base off) (L1 ++ [encR 0 base T6 0 T6 0x33, encI 0 T6 3 rd 3]) := by
      intro i s; rw [LDX, if_neg hsm']; simp only [exec_bind, hE1' i s]; simp [ADD, LD, put]
    have hK : Clobbers x x3 callerSaved ∧
        Emits (LDX rd base off) (L1 ++ [encR 0 base T6 0 T6 0x33, encI 0 T6 3 rd 3]) ∧
        (L1 ++ [encR 0 base T6 0 T6 0x33, encI 0 T6 3 rd 3]).length ≤ 7 :=
      ⟨Clobbers.trans ux hc3, hem, by simp; omega⟩
    iapply K $$ %x3 %(L1 ++ [encR 0 base T6 0 T6 0x33, encI 0 T6 3 rd 3]) %hK [Hs16 Hp] Hos HS He HA [HJ]
    · rw [u2]; iapply (ldx_open (x 2)).2; iframe Hs16; iexact Hp
    rw [u10, hw2, hw1]; simp only [List.append_assoc, List.singleton_append]; iexact HJ
  · have hsm' : -2048 ≤ off ∧ off < 2048 := hsmi.1 (Classical.not_not.1 hsm)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with F2
    all_goals try bv_omega
    sl_step Hc with F3
    all_goals try bv_omega
    sl_step Hc with F0
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have ey : ∀ j, j ∉ callerSaved → y j = x j := by
      intro j hj; subst hy; by_cases a2 : j = 2
      · subst a2; sl_simp; bv_omega
      by_cases a18 : j = 18; · subst a18; simp [updX]
      by_cases a1 : j = 1; · subst a1; simp [updX]
      by_cases a8 : j = 8; · subst a8; simp [updX]
      simp [updX, a2, a18, a1, a8, show j ≠ 11 from fun h => hj (by subst h; decide),
        show j ≠ 14 from fun h => hj (by subst h; decide),
        show j ≠ 15 from fun h => hj (by subst h; decide), show j ≠ 16 from fun h => hj (by subst h; decide)]
    have hw : (y 11).setWidth 32 = encI off base 3 rd 3 := by
      subst hy; sl_simp; rw [h11, h12, ← h13']; exact ldx_word _ _ _ hrd hbase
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
    have hem : Emits (LDX rd base off) [encI off base 3 rd 3] := by
      intro i s; rw [LDX, if_pos hsm']; rfl
    have hK : Clobbers x x' callerSaved ∧ Emits (LDX rd base off) [encI off base 3 rd 3] ∧
      [encI off base 3 rd 3].length ≤ 7 := ⟨Clobbers.trans ey hc, hem, by simp⟩
    iapply K $$ %x' %([encI off base 3 rd 3] : List W) %hK [Hs16 Hsl] Hos HS He HA [HJ]
    · rw [e2]; iapply (ldx_open (x 2)).2; iframe Hs16; iexact Hsl
    rw [e10, ← hw]; iexact HJ

def SDXSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (ws : List W)
  (rd base : Nat) (off : Int), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 →
  rd < 32 → base < 32 → x 11 = BitVec.ofNat 64 rd → x 12 = BitVec.ofNat 64 base → x 13 = BitVec.ofInt 64 off →
  -2 ^ 31 ≤ off → off < 2 ^ 31 → ws.length + 7 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 40 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jBuf (x 10) ws -∗
    emK x f os 40 7 ws (SDX rd base off) Φ -∗ WP (AExpr.run ⟨0x400055d4#64, x, f⟩) {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem sdx_bin : SDXSpec := by
  intro x f os Φ pm ws rd base off hx0 hgp hsp hpm hj hrd hbase h11 h12 h13 ho1 ho2 hl
  iintro #Hc #HR #HΦ Hs Hos HS He HA HJ K
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 40)) (b := x 2 - 32) 36 4
    (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, F0⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w1, F1⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w2, F2⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w3, F3⟩, -⟩ := slots_succ.1 $$ H4
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with F2
  all_goals try bv_omega
  sl_step Hc with F0
  all_goals try bv_omega
  sl_step Hc with F3
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have h13' : (x 13).toInt = off := by rw [h13, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
  have hsmi := ldx_small_iff (x 13) (by rw [h13']; omega)
  rw [h13'] at hsmi
  sl_cases hsm
  · have hsm' : ¬(-2048 ≤ off ∧ off < 2048) := fun h => hsm (hsmi.2 h)
    sl_step Hc
    sl_step Hc
    sl_step Hc with F1
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have ey : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → y j = x j := by
      intro j hj a1 a2 a8 a9 a18; subst hy; simp [updX, a1, a2, a8, a9, a18,
        show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 12 from fun h => hj (by subst h; decide), show j ≠ 14 from fun h => hj (by subst h; decide),
        show j ≠ 15 from fun h => hj (by subst h; decide), show j ≠ 16 from fun h => hj (by subst h; decide)]
    have y1 : y 1 = 0x40005664#64 := by subst hy; simp [updX]
    have y2 : y 2 = x 2 - 32 := by subst hy; sl_simp <;> bv_omega
    have y8 : y 8 = x 12 := by subst hy; simp [updX]
    have y9 : y 9 = x 10 := by subst hy; simp [updX]
    have y10 : y 10 = x 10 := by subst hy; simp [updX]
    have y12 : y 12 = x 13 := by subst hy; simp [updX]
    have y18 : y 18 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) <<< 20#5) := by subst hy; simp [updX]
    have y0 : y 0 = 0 := by rw [ey 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
    have y3 : y 3 = gpAddr := by
      rw [ey 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp
    have yt : (y 12).toInt = off := by rw [y12, h13']
    iapply li_bin 1 (by omega) y f os Φ pm ws 31 y0 y3 (by rw [y2]; bv_omega) hpm (by rw [y10]; exact hj)
      (by omega) (by subst hy; simp [updX]) (by rw [yt]; omega) (by rw [yt]; omega) (by omega)
      $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
    · iapply slots_mvk (by simp only [liN]; rw [y2]; bv_omega) (by simp [liN]) $$ Hs
    · rw [y10]; iexact HJ
    iintro %x1 %L1 %⟨hc1, hE1, hL1⟩ Hsl Hos HS He HA HJ
    rw [y1, show (0x40005664#64 &&& 18446744073709551614#64) = 0x40005664#64 from rfl]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have x18 : x1 8 = BitVec.ofNat 64 base := by rw [hc1 8 (by decide), y8, h12]
    have hw1 : (z 11).setWidth 32 = encR 0 base T6 0 T6 0x33 := by
      subst hz; sl_simp; rw [x18]; exact add_word base hbase
    have ez : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 8 → z j = x1 j := by
      intro j hj a1 a8; subst hz; simp [updX, a1, a8, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
    have z1 : z 1 = 0x40005680#64 := by subst hz; simp [updX]
    have zx : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → z j = x j := by
      intro j hj a1 a2 a8 a9 a18; rw [ez j hj a1 a8, hc1 j hj, ey j hj a1 a2 a8 a9 a18]
    have z2 : z 2 = x 2 - 32 := by rw [ez 2 (by decide) (by decide) (by decide), hc1 2 (by decide), y2]
    have z9 : z 9 = x 10 := by rw [ez 9 (by decide) (by decide) (by decide), hc1 9 (by decide), y9]
    have z18 : z 18 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) <<< 20#5) := by
      rw [ez 18 (by decide) (by decide) (by decide), hc1 18 (by decide), y18]
    have z10 : z 10 = x 10 := by subst hz; simp [updX]; rw [hc1 9 (by decide), y9]
    ihave Hsl := slots_mvk (b := x 2 - BitVec.ofNat 64 (8 * 40)) (k' := 12 + 24)
      (by simp only [liN]; rw [y2]; bv_omega) (by simp [liN]) $$ Hsl
    ihave ⟨Hsl, Hp⟩ := (slots_split (b := x 2 - 224) 12 24 (by bv_omega)).1 $$ Hsl
    iapply put_bin (x := z) (ws := ws ++ L1)
      (by rw [zx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
      (by rw [zx 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
      (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) (by simp; omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
    · rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
    · rw [z10, y10]; iexact HJ
    iintro %x2 %hc2 Hp Hos HS He HA HJ
    rw [z1, show (0x40005680#64 &&& 18446744073709551614#64) = 0x40005680#64 from rfl]
    have x29 : x2 9 = x 10 := by rw [hc2 9 (by decide), z9]
    have x218 : x2 18 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 11) <<< 20#5) := by
      rw [hc2 18 (by decide), z18]
    have x22 : x2 2 = x 2 - 32 := by rw [hc2 2 (by decide), z2]
    sl_step Hc
    sl_step Hc with F2
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc with F3
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc with F0
    all_goals try bv_omega
    sl_step Hc with F1
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have hw2 : (u 11).setWidth 32 = encS 0 rd T6 3 0x23 := by
      subst hu; sl_simp; rw [x218, h11]; exact sd0_word rd hrd
    have ux : ∀ j, j ∉ callerSaved → u j = x j := by
      intro j hj; subst hu
      by_cases a2 : j = 2; · subst a2; sl_simp; rw [x22]; bv_omega
      by_cases a1 : j = 1; · subst a1; simp [updX]
      by_cases a8 : j = 8; · subst a8; simp [updX]
      by_cases a9 : j = 9; · subst a9; simp [updX]
      by_cases a18 : j = 18; · subst a18; simp [updX]
      simp [updX, a1, a2, a8, a9, a18, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide)]
      rw [hc2 j hj, zx j hj a1 a2 a8 a9 a18]
    have u10 : u 10 = x 10 := by subst hu; simp [updX]; exact x29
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
    have hE1' : Emits (LI T6 off) L1 := by rw [yt] at hE1; exact hE1
    have hem : Emits (SDX rd base off) (L1 ++ [encR 0 base T6 0 T6 0x33, encS 0 rd T6 3 0x23]) := by
      intro i s; rw [SDX, if_neg hsm']; simp only [exec_bind, hE1' i s]; simp [ADD, SD, put]
    have hK : Clobbers x x3 callerSaved ∧
        Emits (SDX rd base off) (L1 ++ [encR 0 base T6 0 T6 0x33, encS 0 rd T6 3 0x23]) ∧
        (L1 ++ [encR 0 base T6 0 T6 0x33, encS 0 rd T6 3 0x23]).length ≤ 7 :=
      ⟨Clobbers.trans ux hc3, hem, by simp; omega⟩
    iapply K $$ %x3 %(L1 ++ [encR 0 base T6 0 T6 0x33, encS 0 rd T6 3 0x23]) %hK [Hs16 Hp] Hos HS He HA [HJ]
    · rw [u2]; iapply (ldx_open (x 2)).2; iframe Hs16; iexact Hp
    rw [u10, hw2, hw1]; simp only [List.append_assoc, List.singleton_append]; iexact HJ
  · have hsm' : -2048 ≤ off ∧ off < 2048 := hsmi.1 (Classical.not_not.1 hsm)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with F2
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc with F3
    all_goals try bv_omega
    sl_step Hc with F0
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have ey : ∀ j, j ∉ callerSaved → y j = x j := by
      intro j hj; subst hy; by_cases a2 : j = 2
      · subst a2; sl_simp; bv_omega
      by_cases a18 : j = 18; · subst a18; simp [updX]
      by_cases a1 : j = 1; · subst a1; simp [updX]
      by_cases a8 : j = 8; · subst a8; simp [updX]
      simp [updX, a2, a18, a1, a8, show j ≠ 11 from fun h => hj (by subst h; decide),
        show j ≠ 14 from fun h => hj (by subst h; decide), show j ≠ 13 from fun h => hj (by subst h; decide),
        show j ≠ 15 from fun h => hj (by subst h; decide), show j ≠ 16 from fun h => hj (by subst h; decide)]
    have hw : (y 11).setWidth 32 = encS off rd base 3 0x23 := by
      subst hy; sl_simp; rw [h11, h12, ← h13']; exact sdx_word _ _ _ hrd hbase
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
    have hem : Emits (SDX rd base off) [encS off rd base 3 0x23] := by
      intro i s; rw [SDX, if_pos hsm']; rfl
    have hK : Clobbers x x' callerSaved ∧ Emits (SDX rd base off) [encS off rd base 3 0x23] ∧
      [encS off rd base 3 0x23].length ≤ 7 := ⟨Clobbers.trans ey hc, hem, by simp⟩
    iapply K $$ %x' %([encS off rd base 3 0x23] : List W) %hK [Hs16 Hsl] Hos HS He HA [HJ]
    · rw [e2]; iapply (ldx_open (x 2)).2; iframe Hs16; iexact Hsl
    rw [e10, ← hw]; iexact HJ

end JuicySteak.Jit
