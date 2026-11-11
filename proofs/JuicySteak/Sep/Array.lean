import JuicySteak.Sep.Heap

/-! Arrays in separation logic: `array_new` (`400080dc`) and `rt_new_array` (`40009f48`). -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

def undefV : BitVec 64 := 0xFFFA000000000003#64

omit G in
theorem wordsBytes_replicate_succ (k : Nat) (v : BitVec 64) :
    wordsBytes (List.replicate (k + 1) v) = bytesOf 8 v ++ wordsBytes (List.replicate k v) := by
  simp [wordsBytes, List.replicate_succ]

theorem zeros_succ8 {a : Addr} (k : Nat) :
    bytesAt a rwPerm (List.replicate (8 * (k + 1)) 0) ⊢
      ptsN a (.own 1) rwPerm 8 0 ∗ bytesAt (a + 8#64) rwPerm (List.replicate (8 * k) 0) := by
  rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← List.replicate_append_replicate]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; exact .rfl
  · simp only [List.length_replicate]; exact .rfl

theorem words_step {a : Addr} {v : BitVec 64} (k : Nat) :
    ptsN a (.own 1) rwPerm 8 v ∗ bytesAt (a + 8#64) rwPerm (wordsBytes (List.replicate k v)) ⊢
      bytesAt a rwPerm (wordsBytes (List.replicate (k + 1) v)) := by
  rw [wordsBytes_replicate_succ, ptsN_eq_bytes]
  refine .trans ?_ (bytesQ_append _ _ _).2
  simp only [bytesOf_length]; exact .rfl

set_option maxHeartbeats 2000000 in
/-- The `undefined`-fill loop of `array_new` (`40008144`). -/
theorem fill_loop (f : Nat → BitVec 64) (Φ : Byte → IP) :
    ∀ (k : Nat) (x : Nat → BitVec 64), 0 < k → 8 * k < 2 ^ 64 → x 0 = 0 → (x 15).toNat % 8 = 0 →
    x 13 = x 15 + BitVec.ofNat 64 (8 * k) → x 14 = undefV →
    ⊢ textCode -∗ bytesAt (x 15) rwPerm (List.replicate (8 * k) 0) -∗
      (bytesAt (x 15) rwPerm (wordsBytes (List.replicate k undefV)) -∗
        WP (AExpr.run ⟨&array_new+0x74#64, updX x 15 (x 13), f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&array_new+0x68#64, x, f⟩) {{ Φ }}
  | 0, _, hk, _, _, _, _, _ => absurd hk (by decide)
  | 1, x, _, hlen, hx0, hal, h13, h14 => by
    iintro #Hc Hb K
    ihave ⟨H0, Hb⟩ := zeros_succ8 0 $$ Hb
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [h14]
    rw [if_neg (by simp only [Decidable.not_not, h13])]
    have : (updX x 15 (x 15 + 8#64)) = updX x 15 (x 13) := by rw [h13]
    rw [this]
    iapply K
    iapply words_step 0 $$ [H0 Hb]
    simp only [wordsBytes, List.replicate, List.flatMap_nil]
    iframe
  | k + 2, x, _, hlen, hx0, hal, h13, h14 => by
    iintro #Hc Hb K
    ihave ⟨H0, Hb⟩ := zeros_succ8 (k + 1) $$ Hb
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [h14]
    rw [if_pos (by rw [h13]; bv_omega)]
    have IH := fill_loop f Φ (k + 1) (updX x 15 (x 15 + 8#64)) (by omega) (by omega)
      (by simpa using hx0) (by simp; bv_omega) (by simp [h13]; bv_omega) (by simpa using h14)
    simp (disch := decide) only [updX_same, updX_ne] at IH
    iapply IH $$ Hc Hb
    iintro Hb
    rw [show updX (updX x 15 (x 15 + 8#64)) 15 (x 13) = updX x 15 (x 13) by
      funext j; simp only [updX]; split <;> rfl]
    iapply K
    iapply words_step (k + 1) $$ [H0 Hb]
    iframe

theorem arr_blk {p : Addr} :
    bytesAt p rwPerm (List.replicate 24 0) ⊢
      ptsN p (.own 1) rwPerm 4 0 ∗ ptsN (p + 4#64) (.own 1) rwPerm 4 0 ∗
      ptsN (p + 8#64) (.own 1) rwPerm 4 0 ∗ anyBytes (p + 12#64) 4 ∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 0 := by
  have hr : List.replicate 24 (0 : Byte) =
      bytesOf 4 0 ++ (bytesOf 4 0 ++ (bytesOf 4 0 ++ (List.replicate 4 0 ++ bytesOf 8 0))) := rfl
  rw [hr]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp [bytesOf_length]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp [bytesOf_length]; rw [show p + 4#64 + 4#64 = p + 8#64 by bv_omega]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · simp only [bytesOf_length, BitVec.ofNat_eq_ofNat]
    rw [show p + 4#64 + 4#64 + 4#64 = p + 12#64 by bv_omega]
    unfold anyBytes; iintro H; iexists _; iframe; ipureintro; rfl
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length, List.length_replicate]
    rw [show p + 4#64 + 4#64 + 4#64 + BitVec.ofNat 64 4 = p + 16#64 by bv_omega]

theorem ptsN_cast {a b : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w w' : BitVec (8 * n)}
    (ha : a = b) (hw : w = w') : ptsN a dq p n w ⊢ ptsN b dq p n w' := ha ▸ hw ▸ .rfl

theorem arr_frame (a : Addr) (w0 w1 w2 w3 : BitVec (8 * 8)) (_h : 160 ≤ a.toNat) :
    slots (a - 160) 10 ∗ slots (a - 80) 6 ∗ ptsN (a - 32) (.own 1) rwPerm 8 w0 ∗
      ptsN (a - 32 + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a - 32 + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a - 32 + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ⊢ slots (a - 160) 20 := by
  iintro ⟨Hs, H6, H0, H1, H2, H3⟩
  iapply (slots_split (a := a - 160) (b := a - 32) 16 4 (by bv_omega)).2
  isplitl [Hs H6]
  · iapply (slots_split (a := a - 160) (b := a - 80) 10 6 (by bv_omega)).2; iframe
  iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iexact H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iexact H3
  simp only [slots]; iempintro

omit G in
theorem wordsBytes_length : ∀ vs : List (BitVec 64), (wordsBytes vs).length = 8 * vs.length
  | [] => rfl
  | v :: vs => by
    have := wordsBytes_length vs
    simp only [wordsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at *
    rw [this]; simp; omega

omit G in
theorem shl32_shr29 (x : BitVec 64) (h : x.toNat ≤ 100000000) :
    x <<< 32#6 >>> 29#6 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp
  omega

section heap
variable [HG : HeapGS]

/-- The continuation of `array_new`: the new array's raw parts, not yet in the heap. -/
abbrev arrNK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
    ⌜(x' 10).toNat % 16 = 0 ∧ 16 ≤ (x' 10).toNat ∧ (x' 10).toNat < 2 ^ 38⌝ -∗
    ptsN (x' 10) (.own 1) rwPerm 4 1#32 -∗
    arrRaw (x' 10) (List.replicate (x 10).toNat undefV) -∗ newBlk (x' 10) .arr -∗ slots (x 2 - 160) 20 -∗
    rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxHeartbeats 4000000 in
/-- `array_new(len)` (`400080dc`): a fresh array of `len` `undefined`s. -/
theorem array_new_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 160 ≤ (x 2).toNat)
    (hlen : (x 10).toNat ≤ 100000000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 160) 20 -∗ rtWorld -∗ arrNK x f Φ -∗
      WP (AExpr.run ⟨&array_new#64, x, f⟩) {{ Φ }} := by
  unfold rtCtx rtWorld
  iintro #⟨%hpm, Hc, HF, HR, -, HI⟩ #HΦ Hs ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ K
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 160) (b := x 2 - 32) 16 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hf
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 160) (b := x 2 - 80) 10 6 (by bv_omega)).1 $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply malloc_spec _ f os (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
    (by sl_simp; bv_omega) $$ Hc Hos He HA [H6]
  · sl_simp; iapply slots_mv (by bv_omega) $$ H6
  iintro %x' %hc Hm HA H6 Hos He
  have h2 : x' 2 = x 2 - 32 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
  have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; try exact hgp
  have h18 : x' 18 = x 10 := by rw [hc 18 (by decide)]; sl_simp
  have h9 : x' 9 = x 9 := by rw [hc 9 (by decide)]; sl_simp
  have h8 : x' 8 = x 8 := by rw [hc 8 (by decide)]; sl_simp
  sl_simp
  sl_step Hc
  sl_cases hz
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave Hs := (slots_split (a := x 2 - 160) (b := x 2 - 80) 10 6 (by bv_omega)).2 $$ [Hs H6]
    · iframe Hs; iapply slots_mv (by bv_omega) $$ H6
    iapply oom_exit (Φ := Φ) _ (by sl_simp; try exact h0) (by sl_simp; try exact h3)
      (by sl_simp; rw [h2]; bv_omega) hpm (.inr (.inr (.inr (.inl rfl)))) $$ Hc HR [Hs] Hos HS HΦ
    sl_simp; iapply slots_mv (by bv_omega) $$ Hs
  icases Hm with (%hm | Hm)
  · exact absurd hm hz
  ihave Hm := mblock_eq.1 $$ Hm
  icases Hm with ⟨%hmb, HbS, HbP, Hm⟩
  ihave ⟨Ht, Hl, Hcap, Hpad, Hdp⟩ := arr_blk $$ Hm
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hn
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    iapply malloc_spec _ f os (by sl_simp; try exact h0) (by sl_simp; try exact h3)
      (by sl_simp; rw [h2]; bv_omega) $$ Hc Hos He HA [H6]
    · sl_simp; iapply slots_mv (by rw [h2]; bv_omega) $$ H6
    iintro %y %hc2 Hm2 HA H6 Hos He
    have g2 : y 2 = x 2 - 32 := by rw [hc2 2 (by decide)]; sl_simp; exact h2
    have g0 : y 0 = 0 := by rw [hc2 0 (by decide)]; sl_simp; try exact h0
    have g3 : y 3 = gpAddr := by rw [hc2 3 (by decide)]; sl_simp; try exact h3
    have g9 : y 9 = x' 10 := by rw [hc2 9 (by decide)]; sl_simp
    have g18 : y 18 = x' 18 := by rw [hc2 18 (by decide)]; sl_simp
    have g8 : y 8 = x' 8 := by rw [hc2 8 (by decide)]; sl_simp
    sl_simp
    sl_step Hc
    sl_cases hy
    · icases Hm2 with (%hm | Hm2)
      · exact absurd hm hy
      sl_step Hc
      ihave Hdp := ptsN_mv (b := y 9 + 16#64) (by rw [g9]) $$ Hdp
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs z hz'
      have hcz : Clobbers x z callerSaved := by
        intro j hj
        by_cases h2j : j = 2
        · subst h2j hz'; simp [updX, g2]; bv_omega
        have e2 := hc2 j hj; have e1 := hc j hj
        subst hz'
        unfold callerSaved at hj
        simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
        by_cases a1 : j = 18 <;> by_cases a2 : j = 9 <;> by_cases a3 : j = 1 <;>
          simp [updX, *] at e1 e2 ⊢
      have hz10 : z 10 = x' 10 := by subst hz'; sl_simp; exact g9
      have hx10 : x 10 = 0 := by rw [← h18]; exact hn
      iapply wp_ptsN_user (n := 3) $$ Ht
      iintro %hu Ht
      iapply K $$ %z %hcz [] [Ht] [Hl Hcap Hpad Hdp Hm2] [HbS HbP] [Hs H6 H0 H1 H2 H3] [Hos HS He HA HH Hbn Hd Hsd]
      · ipureintro; rw [hz10]; exact ⟨hmb.1, hmb.2.1, by simpa [UserAddr, Sys.userTop] using hu.1⟩
      · rw [hz10]; iexact Ht
      · rw [hz10, hx10]
        unfold arrRaw
        iexists 4, y 10, List.replicate 32 0
        isplitr; · ipureintro; decide
        isplitl [Hl]; · iapply ptsN_cast rfl (by rw [hn]; rfl) $$ Hl
        isplitl [Hcap]; · iexact Hcap
        isplitl [Hpad]; · iexact Hpad
        isplitl [Hdp]; · iapply ptsN_cast (by rw [g9]) rfl $$ Hdp
        iapply (show mblock (y 10) 32 (List.replicate 32 0) ⊢ mblock (y 10) (8 * 4)
          (wordsBytes (List.replicate (BitVec.toNat (0 : BitVec 64)) undefV) ++ List.replicate 32 0)
          from .rfl) $$ Hm2
      · rw [hz10]; simp only [newBlk, Kind.bsz]; iframe
      · iapply arr_frame (x 2) _ _ _ _ hsl
        iframe Hs H0 H1 H2 H3
        iapply slots_mv (by rw [h2]; bv_omega) $$ H6
      · unfold rtWorld; iexists os; iframe
    sl_step Hc
    ihave Hs := (slots_split (a := x 2 - 160) (b := x 2 - 80) 10 6 (by bv_omega)).2 $$ [Hs H6]
    · iframe Hs; iapply slots_mv (by rw [h2]; bv_omega) $$ H6
    iapply oom_exit (Φ := Φ) _ (by sl_simp; try exact g0) (by sl_simp; try exact g3)
      (by sl_simp; rw [g2]; bv_omega) hpm (.inr (.inr (.inr (.inl rfl)))) $$ Hc HR [Hs] Hos HS HΦ
    sl_simp; iapply slots_mv (by rw [g2]; bv_omega) $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [h18, shl32_shr29 _ hlen]
  iapply malloc_spec _ f os (by sl_simp; try exact h0) (by sl_simp; try exact h3)
    (by sl_simp; rw [h2]; bv_omega) $$ Hc Hos He HA [H6]
  · sl_simp; iapply slots_mv (by rw [h2]; bv_omega) $$ H6
  iintro %y %hc2 Hm2 HA H6 Hos He
  have g2 : y 2 = x 2 - 32 := by rw [hc2 2 (by decide)]; sl_simp; exact h2
  have g0 : y 0 = 0 := by rw [hc2 0 (by decide)]; sl_simp; try exact h0
  have g3 : y 3 = gpAddr := by rw [hc2 3 (by decide)]; sl_simp; try exact h3
  have g9 : y 9 = x' 10 := by rw [hc2 9 (by decide)]; sl_simp
  have g18 : y 18 = x 10 := by rw [hc2 18 (by decide)]; sl_simp; exact h18
  have g8 : y 8 = BitVec.ofNat 64 (8 * (x 10).toNat) := by rw [hc2 8 (by decide)]; sl_simp
  sl_simp
  sl_step Hc
  sl_cases hy
  · ihave Hs := (slots_split (a := x 2 - 160) (b := x 2 - 80) 10 6 (by bv_omega)).2 $$ [Hs H6]
    · iframe Hs; iapply slots_mv (by rw [h2]; bv_omega) $$ H6
    iapply oom_exit (Φ := Φ) _ (by sl_simp; try exact g0) (by sl_simp; try exact g3)
      (by sl_simp; rw [g2]; bv_omega) hpm (.inr (.inr (.inr (.inl rfl)))) $$ Hc HR [Hs] Hos HS HΦ
    sl_simp; iapply slots_mv (by rw [g2]; bv_omega) $$ Hs
  icases Hm2 with (%hm | Hm2)
  · exact absurd hm hy
  rw [Nat.mod_eq_of_lt (by omega)]
  ihave Hm2 := mblock_eq.1 $$ Hm2
  icases Hm2 with ⟨%hb, Hh, Ha, Hm2⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave Hdp := ptsN_mv (b := y 9 + 16#64) (by rw [g9]) $$ Hdp
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have hn0 : 0 < (x 10).toNat := by
    have : x 10 ≠ 0 := by rw [← h18]; exact hn
    bv_omega
  sl_regs X hX
  have L := fill_loop f Φ (x 10).toNat X hn0 (by omega) (by subst hX; sl_simp; try exact g0)
    (by subst hX; sl_simp; omega) (by subst hX; sl_simp; rw [g8])
    (by subst hX; sl_simp; rfl)
  subst hX
  simp (disch := decide) only [updX_same, updX_ne] at L
  iapply L $$ Hc Hm2
  iintro Hm2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz'
  have hcz : Clobbers x z callerSaved := by
    intro j hj
    by_cases h2j : j = 2
    · subst h2j hz'; simp [updX, g2]; bv_omega
    have e2 := hc2 j hj; have e1 := hc j hj
    subst hz'
    unfold callerSaved at hj
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    by_cases a1 : j = 18 <;> by_cases a2 : j = 9 <;> by_cases a3 : j = 1 <;> by_cases a4 : j = 8 <;>
      simp [updX, *] at e1 e2 ⊢
  have hz10 : z 10 = x' 10 := by subst hz'; sl_simp; exact g9
  iapply wp_ptsN_user (n := 3) $$ Ht
  iintro %hu Ht
  iapply K $$ %z %hcz [] [Ht] [Hl Hcap Hpad Hdp Hm2 Hh Ha] [HbS HbP] [Hs H6 H0 H1 H2 H3] [Hos HS He HA HH Hbn Hd Hsd]
  · ipureintro; rw [hz10]; exact ⟨hmb.1, hmb.2.1, by simpa [UserAddr, Sys.userTop] using hu.1⟩
  · rw [hz10]; iexact Ht
  · rw [hz10]
    unfold arrRaw
    iexists (x 10).toNat, y 10, []
    isplitr; · ipureintro; simp; omega
    isplitl [Hl]; · iapply ptsN_cast rfl (by simp; apply BitVec.eq_of_toNat_eq; simp) $$ Hl
    isplitl [Hcap]; · iapply ptsN_cast rfl (by apply BitVec.eq_of_toNat_eq; simp) $$ Hcap
    isplitl [Hpad]; · iexact Hpad
    isplitl [Hdp]; · iapply ptsN_cast (by rw [g9]) rfl $$ Hdp
    iapply mblock_eq.2
    rw [List.append_nil]
    iframe
    ipureintro
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
    rw [wordsBytes_length]; simp
  · rw [hz10]; simp only [newBlk, Kind.bsz]; iframe
  · iapply arr_frame (x 2) _ _ _ _ hsl
    iframe Hs H0 H1 H2 H3
    iapply slots_mv (by rw [h2]; bv_omega) $$ H6
  · unfold rtWorld; iexists os; iframe

theorem rtCtx_text {pm : Perm} : rtCtx pm ⊢ textCode := by
  unfold rtCtx; iintro ⟨_, H, -⟩; iexact H

theorem rtCtx_pm {pm : Perm} : rtCtx pm ⊢ ⌜pm.r = true⌝ := by
  unfold rtCtx; iintro ⟨H, -⟩; iexact H

/-- The continuation of `rt_new_array`. -/
abbrev newArrK (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (vs : List (BitVec 64)) (Φ : Byte → IP) : IP :=
  iprop(∀ x' p, ⌜Clobbers x x' callerSaved⌝ -∗ ⌜x' 10 = objTag ||| p⌝ -∗ objAt p .arr -∗
    bytesQ (x 10) dq ps (wordsBytes vs) -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxHeartbeats 4000000 in
/-- `rt_new_array(elems, n)` (`40009f48`): a new array holding the `n` valid values at `elems`. -/
theorem rt_new_array_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac}
    {vs : List (BitVec 64)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 192 ≤ (x 2).toNat)
    (hps : ps.r = true) (hN : vs.length ≤ 100000000) (hn : x 11 = BitVec.ofNat 64 vs.length) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗
      bytesQ (x 10) dq ps (wordsBytes vs) -∗ newArrK x f dq ps vs Φ -∗
      WP (AExpr.run ⟨&rt_new_array#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hv Hs HW Hb K
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hf
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply array_new_spec (pm := pm) (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
    (by sl_simp; bv_omega) (by sl_simp; bv_omega) (by sl_simp; rw [hn]; simp; omega) $$ HC HΦ [Hs] HW
  · sl_simp; iapply slots_mv (by bv_omega) $$ Hs
  iintro %x' %hc %hp Ht Ha HN Hs HW
  simp (disch := decide) only [updX_same, updX_ne] at hc ⊢
  have hNx : (x 11).toNat = vs.length := by rw [hn]; simp; omega
  rw [hNx]
  have h2 : x' 2 = x 2 - 32 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
  have h18 : x' 18 = x 10 := by rw [hc 18 (by decide)]; sl_simp
  have h9 : x' 9 = x 11 := by rw [hc 9 (by decide)]; sl_simp
  unfold arrRaw
  icases Ha with ⟨%cap, %d, %rest, %hcap, Hl, Hcap, Hpad, Hdp, Hm⟩
  ihave Hm := mblock_eq.1 $$ Hm
  icases Hm with ⟨%hb, Hh, Hha, Hm⟩
  ihave ⟨Hm, Hr⟩ := (bytesQ_append _ _ _).1 $$ Hm
  simp only [BitVec.reduceAnd]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have M := memcpy_spec y f dq ps rwPerm hps rfl rfl (wordsBytes vs)
    (wordsBytes (List.replicate vs.length undefV)) (by simp [wordsBytes_length])
    (by rw [wordsBytes_length]; omega)
    (by subst hy; sl_simp; rw [h9, hn, wordsBytes_length]; apply BitVec.eq_of_toNat_eq; simp; omega)
    (by subst hy; sl_simp <;> exact h0) Φ
  subst hy
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
  ihave Hb := (show bytesQ (x 10) dq ps (wordsBytes vs) ⊢ bytesQ (x' 18) dq ps (wordsBytes vs)
    from h18 ▸ .rfl) $$ Hb
  iapply M $$ Hc Hb Hm
  iintro Hb Hm %x'' %hcl'
  rw [clobbers_eq hcl' (by decide)]
  simp only [List.foldl]
  sl_simp
  ihave Hl := (show ptsN (x' 10 + 4#64) (.own 1) rwPerm 4
      (BitVec.ofNat 32 (List.replicate vs.length undefV).length) ⊢
    ptsN (x' 10 + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) by
      rw [List.length_replicate]) $$ Hl
  ihave Hr := (show bytesQ (d + BitVec.ofNat 64 (wordsBytes (List.replicate vs.length undefV)).length)
      (.own 1) rwPerm rest ⊢ bytesQ (d + BitVec.ofNat 64 (wordsBytes vs).length) (.own 1) rwPerm rest by
      rw [wordsBytes_length, wordsBytes_length, List.length_replicate]) $$ Hr
  ihave Hm := (bytesQ_append (wordsBytes vs) rest d).2 $$ [Hm Hr]
  · iframe
  ihave Hm := (mblock_eq (bs := wordsBytes vs ++ rest)).2 $$ [Hh Hha Hm]
  · isplitr
    · ipureintro
      refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_⟩
      have := hb.2.2.2
      simp only [List.length_append, wordsBytes_length, List.length_replicate] at this ⊢
      exact this
    iframe
  ihave HB : arrBody (x' 10) $$ [Hl Hcap Hpad Hdp Hm]
  · unfold arrBody arrRaw
    iexists vs
    isplitl
    · iexists cap, d, rest
      isplitr
      · ipureintro; simp only [List.length_replicate] at hcap; exact hcap
      iframe
    · iexact Hv
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave Ht := (show ptsN (x' 10) (.own 1) rwPerm 4 1#32 ⊢
    ptsN (x' 10) (.own 1) rwPerm 4 Kind.arr.code from .rfl) $$ Ht
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have GA := gc_add_spec (LS := []) (x := w) (f := f) (Φ := Φ) (k := .arr) trivial
    (by subst hw; sl_simp <;> exact h0) (by subst hw; sl_simp; rw [hc 3 (by decide)]; sl_simp; try exact hgp)
    (by subst hw; sl_simp <;> exact hp)
  subst hw
  try simp (disch := decide) only [updX_same, updX_ne] at GA
  iapply GA $$ Hc HH Ht [] [HB] HN
  · simp only [objRest]; iempintro
  · simp only [objBody]; iexact HB
  iintro %y %hcy HH #Ho
  rw [clobbers_eq hcy (by decide)]
  simp only [callerSaved, List.foldl]
  sl_simp
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hcz : Clobbers x z callerSaved := by
    intro j hj
    by_cases h2j : j = 2
    · subst h2j hz; simp [updX, h2]; try bv_omega
    have hj' := hc j hj
    subst hz
    unfold callerSaved at hj
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    simp only [updX] at hj' ⊢
    by_cases a1 : j = 18 <;> by_cases a2 : j = 9 <;> by_cases a3 : j = 8 <;>
      by_cases a4 : j = 1 <;> simp [*] at hj' ⊢ <;> omega
  have hz10 : z 10 = objTag ||| x' 10 := by subst hz; sl_simp; simp only [objTag]; bv_decide
  ihave Hb := (show bytesQ (x' 18) dq ps (wordsBytes vs) ⊢ bytesQ (x 10) dq ps (wordsBytes vs)
    from h18 ▸ .rfl) $$ Hb
  iapply K $$ %z %(x' 10) %hcz %hz10 Ho Hb [Hs H0 H1 H2 H3] [Hos HS He HA HH Hbn Hd Hsd]
  · iapply (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).2
    isplitl [Hs]; · iapply slots_mv (by bv_omega) $$ Hs
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
    iapply slots_succ.2; isplitl [H2]; · iexists _; iexact H2
    iapply slots_succ.2; isplitl [H3]; · iexists _; iexact H3
    simp only [slots]; iempintro
  · unfold rtWorld; iexists os; iframe

end heap

end JuicySteak.Sep
