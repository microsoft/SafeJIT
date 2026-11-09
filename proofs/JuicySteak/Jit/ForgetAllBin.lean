import JuicySteak.Sep.Memset
import JuicySteak.Jit.GuardBin

/-! The binary spec of `forget_all`. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem slt_ofNat64 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  have h1 : (BitVec.ofNat 64 a).toInt = a := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  have h2 : (BitVec.ofNat 64 b).toInt = b := by
    rw [BitVec.toInt_eq_toNat_of_lt] <;> simp <;> omega
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, h1, h2]; simp

theorem codeBytes_rep_succ (n : Nat) (w : W) :
    codeBytes (List.replicate (n + 1) w) = bytesOf 4 w ++ codeBytes (List.replicate n w) := by
  rw [List.replicate_succ, show ∀ l : List W, w :: l = [w] ++ l from fun _ => rfl, codeBytes_append]
  simp [codeBytes]

variable [G : JuicyGS]

set_option maxHeartbeats 4000000 in
/-- The `ssrc` loop of `forget_all` (`40005338`): store `-1` into the remaining `n` words at `a4`. -/
theorem fa_loop {f : Nat → BitVec 64} {Φ : Byte → IP} {fp : Addr} {M : Nat} (hM : M < 2 ^ 28) (hfp : fp.toNat % 8 = 0) :
    ∀ (n : Nat) (x : Nat → BitVec 64) (bs : List Byte) (k : Nat), k + n = M → 0 < n → bs.length = 4 * n →
    x 0 = 0 → x 11 = 18446744073709551615#64 → x 12 = fp → x 15 = BitVec.ofNat 64 k → (x 14).toNat % 4 = 0 →
    ⊢ textCode -∗ □ ptsN (fp + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 M) -∗ bytesAt (x 14) rwPerm bs -∗
      (∀ y, ⌜∀ j, j ≠ 13 → j ≠ 14 → j ≠ 15 → y j = x j⌝ -∗
        bytesAt (x 14) rwPerm (codeBytes (List.replicate n (BitVec.ofInt 32 (-1)))) -∗
        WP (AExpr.run ⟨&forget_all+0x6c#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&forget_all+0x58#64, x, f⟩) {{ Φ }}
  | 0, _, _, _, _, hn, _, _, _, _, _, _ => absurd hn (by omega)
  | n + 1, x, bs, k, hk, _, hb, hx0, h11, h12, h15, h14 => by
    iintro #Hc #HM Hb K
    obtain ⟨v, hv⟩ := bytesOf_surj (n := 4) (bs := bs.take 4) (by simp; omega)
    have e : bs = bytesOf 4 v ++ bs.drop 4 := by rw [hv, List.take_append_drop]
    rw [e]
    ihave ⟨Hv, Hr⟩ := (bytesQ_append _ _ _).1 $$ Hb
    rw [← ptsN_eq_bytes]
    sl_step Hc with Hv
    sl_step Hc with HM
    all_goals try (rw [h12]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    have ek : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x 15 + 1#64)) = BitVec.ofNat 64 (k + 1) := by
      rw [h15, show BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) by
          apply BitVec.eq_of_toNat_eq; simp,
        show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (k + 1)) = BitVec.ofNat 32 (k + 1) by
          apply BitVec.eq_of_toNat_eq; simp]
      exact sext_ofNat (by omega)
    have eM : BitVec.signExtend 64 (BitVec.ofNat 32 M) = BitVec.ofNat 64 M := sext_ofNat (by omega)
    have ev : BitVec.extractLsb' 0 32 (x 11) = BitVec.ofInt 32 (-1) := by rw [h11]; decide
    rw [ek, eM, slt_ofNat64 (by omega) (by omega), ev]
    simp only [bytesOf_length]
    rcases n with _ | n
    · rw [if_neg (by simp; omega), show List.drop 4 bs = [] by simp; omega]
      iapply K
      · ipureintro; intro j a b c; simp [updX, a, b, c]
      rw [codeBytes_rep_succ, List.replicate_zero]
      iapply (bytesQ_append _ _ _).2
      rw [← ptsN_eq_bytes]; iframe Hv; simp [codeBytes, bytesQ]; iexact Hr
    · rw [if_pos (by simp; omega)]
      have IH := fa_loop (f := f) (Φ := Φ) hM hfp (n + 1)
        (updX (updX (updX x 13 (BitVec.ofNat 64 M)) 15 (BitVec.ofNat 64 (k + 1))) 14 (x 14 + 4#64))
        (bs.drop 4) (k + 1) (by omega) (by omega) (by simp; omega) (by simp [updX, hx0])
        (by simp [updX, h11]) (by simp [updX, h12]) (by simp [updX]) (by simp [updX]; bv_omega)
      iapply IH $$ Hc [] [Hr]
      · imodintro; iexact HM
      · simp [updX]; iexact Hr
      iintro %y %hy Hb
      iapply K $$ %y
      · ipureintro; intro j a b c; rw [hy j a b c]; simp [updX, a, b, c]
      rw [codeBytes_rep_succ (n + 1)]
      iapply (bytesQ_append _ _ _).2
      rw [← ptsN_eq_bytes]; iframe Hv; simp only [bytesOf_length]
      simp [updX]; iexact Hb

set_option maxHeartbeats 4000000 in
/-- `forget_all`'s epilogue (`4000534c`). -/
theorem fa_epi {x z f : Nat → BitVec 64} {Φ : Byte → IP}
    (hz2 : z 2 = x 2 - 16) (hz : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → z j = x j)
    (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 16) 2 -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&forget_all+0x6c#64, z, f⟩) {{ Φ }} := by
  iintro #Hc F0 F1 K
  sl_step Hc with F1
  all_goals try (rw [hz2]; bv_omega)
  sl_step Hc with F0
  all_goals try (rw [hz2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have ew : Clobbers x w callerSaved := by
    intro j hj; subst hw
    by_cases a2 : j = 2; · subst a2; sl_simp; rw [hz2]; bv_omega
    by_cases a1 : j = 1; · subst a1; simp [updX]
    by_cases a8 : j = 8; · subst a8; simp [updX]
    simp [updX, a1, a2, a8]
    exact hz j hj a1 a2 a8
  have w1 : w 1 = x 1 := ew 1 (by decide)
  rw [show (z 2 + 16#64 = x 2) by rw [hz2]; bv_omega] at *
  iapply K $$ %w %ew
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
  simp only [slots]; iempintro

set_option maxHeartbeats 8000000 in
/-- `forget_all` from `40005318`: `memset(ltype, 0, n)`, then the `ssrc` loop and the epilogue. -/
theorem fa_rest {x y f : Nat → BitVec 64} {Φ : Byte → IP} {fp pq pl : Addr} {dq : DFrac} {M n : Nat}
    {bq bl : List Byte}
    (hy2 : y 2 = x 2 - 16) (hy8 : y 8 = x 10) (hy10 : y 10 = pl) (hy12 : y 12 = BitVec.ofNat 64 n)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → y j = x j)
    (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (hpq : pq.toNat % 16 = 0) (hM : M < 2 ^ 28) (hn : n < 2 ^ 32) (hbq : bq.length = 4 * M) (hbl : bl.length = n) :
    ⊢ textCode -∗ □ ptsN (fp + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 M) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      ptsN (x 10) dq rwPerm 8 fp -∗ ptsN (x 10 + 328#64) (.own 1) rwPerm 8 pq -∗
      bytesAt pq rwPerm bq -∗ bytesAt pl rwPerm bl -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 16) 2 -∗ ptsN (x 10) dq rwPerm 8 fp -∗
        ptsN (x 10 + 328#64) (.own 1) rwPerm 8 pq -∗
        bytesAt pq rwPerm (codeBytes (List.replicate M (BitVec.ofInt 32 (-1)))) -∗
        bytesAt pl rwPerm (List.replicate n 0#8) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&forget_all+0x38#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HM F0 F1 Hfn Hpq Mq Ml K
  have hy0 : y 0 = 0 := by rw [hy 0 (by decide) (by decide) (by decide) (by decide)]; exact hx0
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  iapply JuicySteak.Sep.memset_spec y1 f rwPerm rfl rfl bl (by subst hy1; simp [updX, hy12, hbl]; omega)
    (by subst hy1; simp [updX, hy0]) Φ $$ Hc [Ml]
  · subst hy1; simp [updX, hy10]; iexact Ml
  iintro Ml %x' %hc
  have e1 : y1 1 = &forget_all+0x40#64 := by subst hy1; simp [updX]
  have e8 : x' 8 = x 10 := by rw [hc 8 (by decide)]; subst hy1; simp [updX, hy8]
  have e2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide)]; subst hy1; simp [updX, hy2]
  have e0 : x' 0 = 0 := by rw [hc 0 (by decide)]; subst hy1; simp [updX, hy0]
  have ex : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → x' j = x j := by
    intro j hj a1 a2 a8
    rw [hc j (fun h => hj (by simp [callerSaved] at h ⊢; omega))]; subst hy1
    simp [updX, a1, show j ≠ 11 from fun h => hj (by subst h; decide)]; exact hy j hj a1 a2 a8
  have el : (List.replicate bl.length (BitVec.extractLsb' 0 8 (y1 11))) = List.replicate n 0#8 := by
    subst hy1; simp [updX, hbl]
  rw [e1, show (&forget_all+0x40#64 &&& ~~~1#64) = &forget_all+0x40#64 from rfl, el]
  sl_step Hc with Hfn
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with HM
  all_goals try bv_omega
  sl_step Hc
  rw [sext_ofNat (by omega)]
  have e10 : y1 10 = pl := by subst hy1; simp [updX, hy10]
  rw [e10]
  have nc : ∀ j r, j ∉ callerSaved → r ∈ callerSaved → j ≠ r := fun j r hj hr h => hj (h ▸ hr)
  by_cases hM0 : M = 0
  · subst hM0
    rw [if_pos (by decide), List.eq_nil_of_length_eq_zero (l := bq) (by simpa using hbq)]
    sl_regs z hz
    iapply fa_epi (x := x) (z := z) (by subst hz; simp [updX, e2])
      (fun j hj a1 a2 a8 => by
        subst hz; simp [updX, nc j 12 hj (by decide), nc j 15 hj (by decide)]; exact ex j hj a1 a2 a8)
      hsp $$ Hc F0 F1
    iintro %x'' %hc' Hs
    iapply K $$ %x'' %hc' Hs Hfn Hpq [Mq] Ml
    simp [codeBytes]; iexact Mq
  · rw [if_neg (by rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, slt_ofNat64 (by omega) (by omega)]; simp; omega)]
    sl_step Hc with Hpq
    all_goals try (rw [e8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have z14 : z 14 = pq := by subst hz; simp [updX]
    iapply fa_loop (f := f) (Φ := Φ) hM hfp M z bq 0 (by omega) (by omega) hbq
      (by subst hz; simp [updX, e0]) (by subst hz; simp [updX, e0]) (by subst hz; simp [updX])
      (by subst hz; simp [updX, e0]) (by rw [z14]; omega) $$ Hc [] [Mq]
    · imodintro; iexact HM
    · rw [z14]; iexact Mq
    iintro %y' %hy' Mq
    iapply fa_epi (x := x) (z := y')
      (by rw [hy' 2 (by decide) (by decide) (by decide)]; subst hz; simp [updX, e2])
      (fun j hj a1 a2 a8 => by
        rw [hy' j (nc j 13 hj (by decide)) (nc j 14 hj (by decide)) (nc j 15 hj (by decide))]
        subst hz; simp [updX, nc j 11 hj (by decide), nc j 12 hj (by decide), nc j 13 hj (by decide),
          nc j 14 hj (by decide), nc j 15 hj (by decide)]; exact ex j hj a1 a2 a8)
      hsp $$ Hc F0 F1
    iintro %x'' %hc' Hs
    iapply K $$ %x'' %hc' Hs Hfn Hpq [Mq] Ml
    rw [z14]; iexact Mq

/-- `forget_all(j)` (`400052e0`): reset the type arrays. It calls only `memset`, a leaf, so it needs just its
own 2 slots. -/
def ForgetAllSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (i : JIn) (s : JS)
  (fp : Addr) (dq : DFrac), x 0 = 0 → (x 2).toNat % 16 = 0 → (x 10).toNat % 8 = 0 → fp.toNat % 8 = 0 →
  s.stype.length = i.fc.maxStack → s.ltype.length = max i.fc.nlocals 1 →
  ⊢ textCode -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
    □ ptsN (fp + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.maxStack) -∗
    ptsN (x 10) dq rwPerm 8 fp -∗ slots (x 2 - BitVec.ofNat 64 (8 * 2)) 2 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗
    (ptsN (x 10) dq rwPerm 8 fp -∗ jK x f os 2 forgetAll i s Φ) -∗
    WP (AExpr.run ⟨&forget_all#64, x, f⟩) {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem forget_all_bin : ForgetAllSpec := by
  intro x f os Φ i s fp dq hx0 hsp hj hfp hst hlt
  iintro #Hc #Hnl #HM Hfn Hs Hos HS He HA HC K
  unfold jCore jTypes; icases HC with ⟨HJ, HF, HG, ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩⟩
  have hss : s.ssrc.length = i.fc.maxStack := by rw [hinv.1, hst]
  have hM : i.fc.maxStack < 2 ^ 28 := hst ▸ hinv.2.1
  have hnl : i.fc.nlocals < 2 ^ 28 := by have := hinv.2.2.2.1; omega
  unfold mblock
  icases Ms with ⟨%hms, Ms1, Ms2, Msb⟩
  icases Mq with ⟨%hmq, Mq1, Mq2, Mqb⟩
  icases Ml with ⟨%hml, Ml1, Ml2, Mlb⟩
  ihave Hs := (slots_mv (k := 2) (a := x 2 - BitVec.ofNat 64 (8 * 2)) (b := x 2 - 16) (by bv_omega)) $$ Hs
  ihave ⟨⟨%w0, F0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, F1⟩, -⟩ := slots_succ.1 $$ Hs
  sl_step Hc with Hfn
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with F0
  all_goals try bv_omega
  sl_step Hc with HM
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with Hps
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with F1
  all_goals try bv_omega
  sl_step Hc
  sl_regs y hy
  rw [sext_ofNat (by omega)] at hy
  iapply JuicySteak.Sep.memset_spec y f rwPerm rfl rfl (s.stype.map (BitVec.ofNat 8))
    (by subst hy; simp [updX, hst]; omega) (by subst hy; simp [updX, hx0]) Φ $$ Hc [Msb]
  · subst hy; simp [updX]; iexact Msb
  iintro Msb %x1 %hc1
  have e1 : y 1 = &forget_all+0x24#64 := by subst hy; simp [updX]
  have e8 : x1 8 = x 10 := by rw [hc1 8 (by decide)]; subst hy; simp [updX]
  have e2 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; subst hy; simp [updX]; bv_omega
  have e0 : x1 0 = 0 := by rw [hc1 0 (by decide)]; subst hy; simp [updX, hx0]
  have ex : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → x1 j = x j := by
    intro j hj a1 a2 a8
    rw [hc1 j (fun h => hj (by simp [callerSaved] at h ⊢; omega))]; subst hy
    simp [updX, a1, a2, a8, show j ≠ 10 from fun h => hj (by subst h; decide),
      show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 12 from fun h => hj (by subst h; decide),
      show j ≠ 15 from fun h => hj (by subst h; decide)]
  rw [e1, show (&forget_all+0x24#64 &&& ~~~1#64) = &forget_all+0x24#64 from rfl]
  sl_step Hc with Hfn
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with Hpl
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with Hnl
  all_goals try bv_omega
  rw [sext_ofNat (by omega)]
  rw [hst] at hms ⊢; rw [hss] at hmq ⊢; rw [hlt] at hml ⊢
  have hfin : ∀ (n : Nat), n = max i.fc.nlocals 1 → n < 2 ^ 32 → ∀ (y : Nat → BitVec 64),
      y 2 = x 2 - 16 → y 8 = x 10 → y 10 = pl → y 12 = BitVec.ofNat 64 n →
      (∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → y j = x j) →
      ⊢ textCode -∗ □ ptsN (fp + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.maxStack) -∗
        ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 16 + 8) (.own 1) rwPerm 8 (x 1) -∗
        ptsN (x 10) dq rwPerm 8 fp -∗ ptsN (x 10 + 328#64) (.own 1) rwPerm 8 pq -∗
        bytesAt pq rwPerm (codeBytes (List.map (BitVec.ofInt 32) s.ssrc)) -∗
        bytesAt pl rwPerm (List.map (BitVec.ofNat 8) s.ltype) -∗
        (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 16) 2 -∗ ptsN (x 10) dq rwPerm 8 fp -∗
          ptsN (x 10 + 328#64) (.own 1) rwPerm 8 pq -∗
          bytesAt pq rwPerm (codeBytes (List.replicate i.fc.maxStack (BitVec.ofInt 32 (-1)))) -∗
          bytesAt pl rwPerm (List.replicate (max i.fc.nlocals 1) 0#8) -∗
          WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
        WP (AExpr.run ⟨&forget_all+0x38#64, y, f⟩) {{ Φ }} := by
    intro n hn hn32 y y2 y8 y10 y12 hyx
    subst hn
    iintro #Hc #HM F0 F1 Hfn Hpq Mq Ml K
    iapply fa_rest y2 y8 y10 y12 hyx hx0 hsp hj hfp hmq.1 hM hn32 (by simp [codeBytes_length, hss])
      (by simp [hlt]) $$ Hc [] F0 [F1] Hfn Hpq Mq Ml K
    · imodintro; iexact HM
    · iapply ptsN_mv (by bv_omega) $$ F1
  ihave KK : (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 16) 2 -∗ ptsN (x 10) dq rwPerm 8 fp -∗
      ptsN (x 10 + 328#64) (.own 1) rwPerm 8 pq -∗
      bytesAt pq rwPerm (codeBytes (List.replicate i.fc.maxStack (BitVec.ofInt 32 (-1)))) -∗
      bytesAt pl rwPerm (List.replicate (max i.fc.nlocals 1) 0#8) -∗
      WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
    $$ [K Hos HS He HA HJ HF HG Hps Hpl Ms1 Ms2 Msb Mq1 Mq2 Ml1 Ml2]
  · iintro %x' %hc Hs Hfn Hpq Mqb Mlb
    iapply K $$ Hfn %x' %hc [Hs] Hos HS He HA
    · iapply slots_mv (by bv_omega) $$ Hs
    have e10 : y 10 = ps := by subst hy; simp [updX]
    have em : List.replicate (List.map (BitVec.ofNat 8) s.stype).length (BitVec.extractLsb' 0 8 (y 11)) =
        List.map (BitVec.ofNat 8) (List.replicate i.fc.maxStack AT_UNKNOWN) := by
      subst hy; simp [updX, hst, AT_UNKNOWN]
    have hti : tyInv (List.replicate i.fc.maxStack AT_UNKNOWN) (List.replicate i.fc.maxStack (-1))
        (List.replicate (max i.fc.nlocals 1) AT_UNKNOWN) := by
      refine ⟨by simp, by simp; omega, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
      · intro t ht; rw [List.eq_of_mem_replicate ht]; decide
      · intro t ht; rw [List.eq_of_mem_replicate ht]; decide
      · intro t ht; rw [List.eq_of_mem_replicate ht]; simp; omega
    rw [e10, em, exec_forgetAll]
    unfold jCore jTypes faState mblock; dsimp only
    iframe HJ HF HG
    iexists ps; iexists pq; iexists pl
    isplitr
    · ipureintro; exact hti
    iframe Hps Hpq Hpl
    simp only [List.length_replicate, List.map_replicate, codeBytes_length]
    rw [show BitVec.ofNat 8 AT_UNKNOWN = 0#8 from rfl]
    isplitl [Ms1 Ms2 Msb]
    · isplitr
      · ipureintro; exact ⟨hms.1, hms.2.1, hms.2.2.1, by simp⟩
      iframe Ms1 Ms2 Msb
    isplitl [Mq1 Mq2 Mqb]
    · isplitr
      · ipureintro; exact ⟨hmq.1, hmq.2.1, hmq.2.2.1, by simp [codeBytes_length]⟩
      iframe Mq1 Mq2 Mqb
    isplitr
    · ipureintro; exact ⟨hml.1, hml.2.1, hml.2.2.1, by simp⟩
    iframe Ml1 Ml2 Mlb
  sl_step Hc
  sl_cases hb
  · have hn0 : i.fc.nlocals ≠ 0 := by rintro h; rw [h] at hb; exact hb rfl
    iapply hfin i.fc.nlocals (by omega) (by omega) _ (by simp [updX, e2]) (by simp [updX, e8]) (by simp [updX])
      (by simp [updX])
      (fun j hj a1 a2 a8 => by
        simp [updX, show j ≠ 10 from fun h => hj (by subst h; decide),
          show j ≠ 12 from fun h => hj (by subst h; decide),
          show j ≠ 15 from fun h => hj (by subst h; decide)]; exact ex j hj a1 a2 a8)
      $$ Hc [] F0 F1 Hfn Hpq Mqb Mlb KK
    imodintro; iexact HM
  · have hn0 : i.fc.nlocals = 0 := by
      rcases Nat.eq_zero_or_pos i.fc.nlocals with h | h
      · exact h
      · exfalso; apply hb; intro e; have := congrArg BitVec.toNat e; simp at this; omega
    sl_step Hc
    iapply hfin 1 (by omega) (by omega) _ (by simp [updX, e2]) (by simp [updX, e8]) (by simp [updX])
      (by simp [updX])
      (fun j hj a1 a2 a8 => by
        simp [updX, show j ≠ 10 from fun h => hj (by subst h; decide),
          show j ≠ 12 from fun h => hj (by subst h; decide),
          show j ≠ 15 from fun h => hj (by subst h; decide)]; exact ex j hj a1 a2 a8)
      $$ Hc [] F0 F1 Hfn Hpq Mqb Mlb KK
    imodintro; iexact HM

end JuicySteak.Jit
