import JuicySteak.Jit.Put

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The `fix` array as a list of words. -/
def fixWords (F : List (Nat × Nat)) : List W := F.flatMap fun e => [BitVec.ofNat 32 e.1, BitVec.ofNat 32 e.2]

theorem fixWords_length (F : List (Nat × Nat)) : (fixWords F).length = 2 * F.length := by
  induction F with
  | nil => rfl
  | cons e F ih => simp [fixWords] at *; omega

theorem fixWords_append (F : List (Nat × Nat)) (a t : Nat) :
    fixWords (F ++ [(a, t)]) = fixWords F ++ [BitVec.ofNat 32 a] ++ [BitVec.ofNat 32 t] := by
  simp [fixWords]

variable [G : JuicyGS]

/-- `fix`/`nfix`/`cap_fix` of the `struct J` at `j`. -/
def jFix (j : Addr) (F : List (Nat × Nat)) : IP := iprop(∃ (p : Addr) (cap : Nat) (rest : List Byte),
  ⌜F.length ≤ cap ∧ cap ≤ max 64 (2 * F.length) ∧ F.length < 2 ^ 28 ∧
    (codeBytes (fixWords F) ++ rest).length = 8 * cap⌝ ∗
  ptsN (j + 32#64) (.own 1) rwPerm 8 p ∗ ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) ∗
  ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ oldBlk p (codeBytes (fixWords F) ++ rest))

/-- The continuation of an inlined `put(j, w)`. -/
abbrev pK (x f : Nat → BitVec 64) (os : OS) (ws : List W) (w : W) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗
    errno -∗ allocInv -∗ jBuf (x 10) (ws ++ [w]) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxHeartbeats 8000000 in
/-- `jump_to_pc` from `40005d14`: store `j 0` and return. -/
theorem jtp_tail {x y f : Nat → BitVec 64} {Φ : Byte → IP} {j b : Addr} {ws : List W} {rest : List Byte}
    {lw : BitVec 32} {w0 : BitVec 64}
    (hy0 : y 0 = 0) (hy2 : y 2 = x 2 - 32) (hy8 : y 8 = j) (hy10 : y 10 = b)
    (hy15 : y 15 = BitVec.ofNat 64 ws.length)
    (hy : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → y k = x k)
    (hr : 4 ≤ rest.length) (hj : j.toNat % 8 = 0) (hb : b.toNat % 4 = 0)
    (_hl : ws.length < 2 ^ 28) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 w0 -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 lw -∗ bytesAt b rwPerm (codeBytes ws ++ rest) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 32) 4 -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 1)) -∗
        bytesAt b rwPerm (codeBytes (ws ++ [encJ 0 ZERO]) ++ rest.drop 4) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jump_to_pc+0x50#64, y, f⟩) {{ Φ }} := by
  iintro #Hc S0 S1 S2 S3 Hlen Hb K
  ihave ⟨⟨%v, Hv⟩, Hb⟩ := code_ext ws rest b hr $$ Hb
  sl_step Hc
  sl_step Hc with Hlen
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc with S3
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with S2
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hv
  all_goals try (rw [hy10, hy15, shl2]; done)
  sl_step Hc with S1
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hcz : Clobbers x z callerSaved := by
    intro k hk
    rw [← hz]
    by_cases a1 : k = 1
    · subst a1; sl_simp
    by_cases a2 : k = 2
    · subst a2; sl_simp; rw [hy2]; bv_omega
    by_cases a8 : k = 8
    · subst a8; sl_simp
    by_cases a9 : k = 9
    · subst a9; sl_simp
    have : k ≠ 10 ∧ k ≠ 14 ∧ k ≠ 15 := by refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    simp only [updX, a1, a2, a8, a9, this, _root_.false_and, if_false]
    exact hy k hk a1 a2 a8 a9
  iapply K $$ %z %hcz [S0 S1 S2 S3] [Hlen] [Hb Hv]
  · iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
    iapply slots_succ.2; isplitl [S1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S1
    iapply slots_succ.2; isplitl [S2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S2
    iapply slots_succ.2; isplitl [S3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S3
    iempintro
  · rw [show BitVec.ofNat 32 (ws.length + 1) =
      BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 15 + 1#64))) by
        have e : ∀ v : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by
          intro v; bv_decide
        rw [e, hy15]; apply BitVec.eq_of_toNat_eq
        simp]
    iexact Hlen
  · ihave H := Hb $$ Hv
    rw [show encJ 0 ZERO = 111#32 from rfl]
    iexact H

set_option maxHeartbeats 8000000 in
/-- `jump_to_pc`'s buffer grow path from `40005d6c`. -/
theorem jtp_bgrow {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    {rest : List Byte} {b : Addr} {lc : BitVec 32} {nc : Nat} {w0 : BitVec 64}
    (hy0 : y 0 = 0) (hy2 : y 2 = x 2 - 32) (hy3 : y 3 = gpAddr) (hy8 : y 8 = x 10)
    (hy10 : y 10 = b) (hy11 : y 11 = BitVec.ofNat 64 (4 * nc)) (hy15 : y 15 = BitVec.ofNat 64 nc)
    (hy : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → y k = x k)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0)
    (hl : ws.length + 1 < 2 ^ 28) (hn1 : ws.length < nc) (hn2 : nc ≤ max 1024 (2 * (ws.length + 1)))
    (hfull : (codeBytes ws ++ rest).length = 4 * ws.length) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 20 -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 w0 -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      ptsN (x 10 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (x 10 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) -∗
      ptsN (x 10 + 20#64) (.own 1) rwPerm 4 lc -∗ oldBlk b (codeBytes ws ++ rest) -∗
      pK x f os ws (encJ 0 ZERO) Φ -∗ WP (AExpr.run ⟨&jump_to_pc+0xa8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs S0 S1 S2 S3 Hos HS He HA Hbp Hlen Hcap Hold K
  sl_step Hc with Hcap
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_regs v hv
  iapply xrealloc_spec (x := v) (f := f) (os := os) (Φ := Φ) (pm := pm)
    (by subst hv; sl_simp; try exact hy0) (by subst hv; sl_simp; exact hy3)
    (by subst hv; sl_simp; rw [hy2]; bv_omega) hpm $$ Hc HR HΦ [Hs] Hos HS He HA [Hold]
  · subst hv; sl_simp; rw [hy2, show x 2 - 32 - 160 = x 2 - 192 by bv_omega]; iexact Hs
  · subst hv; sl_simp; rw [hy10]; iexact Hold
  iintro %y' %hcy - Hm HA Hs Hos HS He
  have ey : ∀ k, k ∉ callerSaved → y' k = v k := hcy
  have hra : v 1 &&& 18446744073709551614#64 = &jump_to_pc+0xb0#64 := by subst hv; sl_simp
  have hsz : xmSize (v 11) = 4 * nc := by
    subst hv; sl_simp; rw [hy11]; simp only [xmSize]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; try omega
  have hR : xmSize (v 11) - (codeBytes ws ++ rest).length = 4 * nc - 4 * ws.length := by rw [hsz, hfull]
  rw [hra]
  icases Hm with (%hm | Hm)
  · exfalso; rw [hsz, hfull] at hm; omega
  unfold mblock
  icases Hm with ⟨%hm, Hm1, Hm2, Hb⟩
  have e8 : y' 8 = x 10 := by rw [ey 8 (by decide)]; subst hv; sl_simp; exact hy8
  have e2 : y' 2 = x 2 - 32 := by rw [ey 2 (by decide)]; subst hv; sl_simp; exact hy2
  sl_step Hc with Hlen
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with Hbp
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  sl_regs z hz
  have ez : ∀ k, k ≠ 15 → z k = y' k := by intro k hk; subst hz; simp [updX, hk]
  have ex : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → z k = x k := by
    intro k hk a1 a2 a8 a9
    rw [ez k (by rintro rfl; exact hk (by decide)), ey k hk]; subst hv
    simp only [updX, a1, _root_.false_and, if_false]; exact hy k hk a1 a2 a8 a9
  have hlr : rest.length = 0 := by rw [List.length_append, codeBytes_length] at hfull; omega
  iapply jtp_tail (x := x) (y := z) (j := x 10) (b := y' 10) (ws := ws)
      (rest := rest ++ List.replicate (4 * nc - 4 * ws.length) 0)
      (by rw [ez 0 (by decide), ey 0 (by decide)]; subst hv; sl_simp; try exact hy0)
      (by rw [ez 2 (by decide)]; exact e2) (by rw [ez 8 (by decide)]; exact e8)
      (by rw [ez 10 (by decide)])
      (by subst hz; sl_simp; exact sext_ofNat (by omega)) ex
      (by simp; omega) hj (by have := hm.1; omega) (by omega) hsp $$ Hc S0 S1 S2 S3 Hlen [Hb]
  · rw [← List.append_assoc, ← hR]; iexact Hb
  iintro %x' %hc2 Hsl Hlen Hb
  iapply K $$ %x' %hc2 [Hs Hsl] Hos HS He HA [Hcap Hbp Hm1 Hm2 Hlen Hb]
  · iapply (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).2
    have hv2 : x 2 - 192 = v 2 - 160 := by subst hv; sl_simp; rw [hy2]; bv_omega
    rw [hv2]; iframe Hs; iexact Hsl
  have hL2 : (codeBytes (ws ++ [encJ 0 ZERO]) ++
      (rest ++ List.replicate (4 * nc - 4 * ws.length) 0).drop 4).length = 4 * nc := by
    simp only [List.length_append, codeBytes_length, List.length_drop, List.length_replicate,
      List.length_cons, List.length_nil]; omega
  have hm' := hm
  rw [hsz] at hm'
  iapply jBuf_close (b := y' 10) (cap := nc) _ (by omega) (by omega) (by omega) hL2
    ⟨hm'.1, hm'.2.1, hm'.2.2.1⟩
  iframe Hlen; iframe Hb
  isplitl [Hbp]
  · iexact Hbp
  isplitl [Hcap]
  · rw [show BitVec.ofNat 32 nc = BitVec.extractLsb' 0 32 (y 15) by
      rw [hy15]; apply BitVec.eq_of_toNat_eq; simp]
    iexact Hcap
  rw [← hsz]; iframe Hm1; iexact Hm2

/-- Open the two free words after `ws` in a buffer. -/
theorem code_ext2 (ws : List W) (rest : List Byte) (b : Addr) (hr : 8 ≤ rest.length) :
    bytesAt b rwPerm (codeBytes ws ++ rest) ⊢
      (∃ v : BitVec (8 * 4), ptsN (b + BitVec.ofNat 64 (4 * ws.length)) (.own 1) rwPerm 4 v) ∗
      (∃ v : BitVec (8 * 4), ptsN (b + BitVec.ofNat 64 (4 * ws.length) + 4#64) (.own 1) rwPerm 4 v) ∗
      (∀ w1 : W, ∀ w2 : W, ptsN (b + BitVec.ofNat 64 (4 * ws.length)) (.own 1) rwPerm 4 w1 -∗
        ptsN (b + BitVec.ofNat 64 (4 * ws.length) + 4#64) (.own 1) rwPerm 4 w2 -∗
        bytesAt b rwPerm (codeBytes (ws ++ [w1, w2]) ++ rest.drop 8)) := by
  obtain ⟨v1, hv1⟩ := bytesOf_surj (n := 4) (bs := rest.take 4) (by simp; omega)
  obtain ⟨v2, hv2⟩ := bytesOf_surj (n := 4) (bs := (rest.drop 4).take 4) (by simp; omega)
  have e : rest = bytesOf 4 v1 ++ (bytesOf 4 v2 ++ rest.drop 8) := by
    rw [hv1, hv2, show rest.drop 8 = (rest.drop 4).drop 4 by simp [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  have e2 : ∀ w1 w2 : W, codeBytes (ws ++ [w1, w2]) ++ rest.drop 8 =
      codeBytes ws ++ (bytesOf 4 w1 ++ (bytesOf 4 w2 ++ rest.drop 8)) := by
    intro w1 w2; simp [codeBytes, List.append_assoc]
  iintro H
  have conv : ∀ a, bytesAt a rwPerm rest ⊢
      bytesAt a rwPerm (bytesOf 4 v1 ++ (bytesOf 4 v2 ++ rest.drop 8)) := fun a => by
    (rw [← e]) <;> exact .rfl
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ b).1 $$ H
  ihave H2 := conv _ $$ H2
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  ihave ⟨H3, H4⟩ := (bytesQ_append _ _ _).1 $$ H3
  rw [← ptsN_eq_bytes, ← ptsN_eq_bytes, codeBytes_length]
  isplitl [H2]; · iexists v1; iexact H2
  isplitl [H3]; · iexists v2; iapply ptsN_mv (by simp) $$ H3
  iintro %w1 %w2 Hw1 Hw2
  rw [e2 w1 w2]
  iapply (bytesQ_append _ _ b).2
  iframe H1
  iapply (bytesQ_append _ _ _).2
  rw [codeBytes_length, ← ptsN_eq_bytes]
  iframe Hw1
  iapply (bytesQ_append _ _ _).2
  rw [← ptsN_eq_bytes]
  isplitl [Hw2]; · iapply ptsN_mv (by simp) $$ Hw2
  have bmv : ∀ a a' : Addr, a = a' → bytesAt a rwPerm (rest.drop 8) ⊢ bytesAt a' rwPerm (rest.drop 8) :=
    fun _ _ h => h ▸ .rfl
  iapply bmv _ _ (by simp) $$ H4

/-- Open the `fix` block at the free entry `F.length`. -/
theorem fix_open {j p : Addr} {F : List (Nat × Nat)} {rest : List Byte} {cap : Nat}
    (hlt : F.length < cap) (hc : cap ≤ max 64 (2 * (F.length + 1))) (hF : F.length + 1 < 2 ^ 28)
    (hL : (codeBytes (fixWords F) ++ rest).length = 8 * cap) :
    ptsN (j + 44#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ ptsN (j + 32#64) (.own 1) rwPerm 8 p ∗
      mblock p (8 * cap) (codeBytes (fixWords F) ++ rest) ⊢
    ⌜p.toNat % 16 = 0⌝ ∗
      (∃ v, ptsN (p + BitVec.ofNat 64 (8 * F.length)) (.own 1) rwPerm 4 v) ∗
      (∃ v, ptsN (p + BitVec.ofNat 64 (8 * F.length) + 4#64) (.own 1) rwPerm 4 v) ∗
      (∀ a : Nat, ∀ t : Nat, ptsN (j + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (F.length + 1)) -∗
        ptsN (p + BitVec.ofNat 64 (8 * F.length)) (.own 1) rwPerm 4 (BitVec.ofNat 32 a) -∗
        ptsN (p + BitVec.ofNat 64 (8 * F.length) + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) -∗
        jFix j (F ++ [(a, t)])) := by
  have hr : 8 ≤ rest.length := by
    rw [List.length_append, codeBytes_length, fixWords_length] at hL; omega
  have h4 : 4 * (fixWords F).length = 8 * F.length := by rw [fixWords_length]; omega
  iintro ⟨Hcap, Hp, Hm⟩
  unfold mblock
  icases Hm with ⟨%hm, Hm1, Hm2, Hb⟩
  ihave ⟨Ha, Hb2, Hk⟩ := code_ext2 (fixWords F) rest p hr $$ Hb
  rw [h4]
  isplitr; · ipureintro; exact hm.1
  iframe Ha; iframe Hb2
  iintro %a %t Hn Ha Hb2
  unfold jFix
  iexists p; iexists cap; iexists rest.drop 8
  have hL2 : (codeBytes (fixWords (F ++ [(a, t)])) ++ rest.drop 8).length = 8 * cap := by
    simp only [List.length_append, codeBytes_length, fixWords_length, List.length_drop,
      List.length_singleton] at hL ⊢; omega
  isplitr
  · ipureintro; refine ⟨by simp; omega, by simp; omega, by simp; omega, hL2⟩
  iframe Hp
  rw [show (F ++ [(a, t)]).length = F.length + 1 by simp]
  iframe Hn; iframe Hcap
  unfold oldBlk mblock
  iright
  rw [hL2]
  isplitr; · ipureintro; exact ⟨hm.1, hm.2.1, hm.2.2.1, rfl⟩
  iframe Hm1; iframe Hm2
  rw [fixWords_append, List.append_assoc, List.singleton_append]
  iapply Hk $$ Ha Hb2

/-- The continuation of `jump_to_pc(j, t)`. -/
abbrev jtpK (x f : Nat → BitVec 64) (os : OS) (ws : List W) (F : List (Nat × Nat)) (t : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗
    errno -∗ allocInv -∗ jBuf (x 10) (ws ++ [encJ 0 ZERO]) -∗ jFix (x 10) (F ++ [(ws.length, t)]) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxHeartbeats 8000000 in
/-- `jump_to_pc` from `40005cec`: store the fixup entry, then `put(j, j 0)`. -/
theorem jtp_mid {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    {F : List (Nat × Nat)} {t : Nat} {p : Addr} {w0 : BitVec 64}
    (hy00 : y 0 = 0) (hy2 : y 2 = x 2 - 32) (hy3 : y 3 = gpAddr) (hy8 : y 8 = x 10)
    (hy9 : y 9 = BitVec.ofNat 64 t) (hy10 : y 10 = p) (hy14 : y 14 = BitVec.ofNat 64 F.length)
    (hy0 : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → y k = x k)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0)
    (hl : ws.length + 1 < 2 ^ 28) (hF : F.length < 2 ^ 28) (ht : t < 2 ^ 31) (hp : p.toNat % 8 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 20 -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 w0 -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jBuf (x 10) ws -∗ ptsN (x 10 + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      (∃ v, ptsN (p + BitVec.ofNat 64 (8 * F.length)) (.own 1) rwPerm 4 v) -∗
      (∃ v, ptsN (p + BitVec.ofNat 64 (8 * F.length) + 4#64) (.own 1) rwPerm 4 v) -∗
      (ptsN (x 10 + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (F.length + 1)) -∗
        ptsN (p + BitVec.ofNat 64 (8 * F.length)) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) -∗
        ptsN (p + BitVec.ofNat 64 (8 * F.length) + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t) -∗
        jFix (x 10) (F ++ [(ws.length, t)])) -∗
      jtpK x f os ws F t Φ -∗ WP (AExpr.run ⟨&jump_to_pc+0x28#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs S0 S1 S2 S3 Hos HS He HA HJ Hnf ⟨%va, Hfa⟩ ⟨%vb, Hfb⟩ Fk K
  unfold jBuf; icases HJ with ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
  sl_step Hc with Hlen
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hfa
  all_goals try (rw [hy10, hy14, show ∀ a : BitVec 64, a <<< 3#6 = a * 8 from fun a => by bv_decide]; bv_omega)
  all_goals try bv_omega
  sl_step Hc with Hcap
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_step Hc with Hnf
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc with Hfb
  all_goals try (rw [hy10, hy14, show ∀ a : BitVec 64, a <<< 3#6 = a * 8 from fun a => by bv_decide]; bv_omega)
  all_goals try bv_omega
  sl_step Hc with Hbp
  all_goals try (rw [hy8]; bv_omega)
  ihave HFx := Fk $$ [Hnf] [Hfa] [Hfb]
  · rw [show BitVec.ofNat 32 (F.length + 1) = BitVec.extractLsb' 0 32 (BitVec.signExtend 64
        (BitVec.extractLsb' 0 32 (y 14 + 1#64))) by
        rw [hy14, show BitVec.ofNat 32 (F.length + 1) = (BitVec.ofNat 64 F.length + 1#64).setWidth 32 by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
        generalize BitVec.ofNat 64 F.length = L; bv_decide]
    iexact Hnf
  · rw [show ∀ v : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v from fun v => by bv_decide]
    iexact Hfa
  · rw [show BitVec.ofNat 32 t = BitVec.extractLsb' 0 32 (y 9) by
        rw [hy9]; apply BitVec.eq_of_toNat_eq; simp]
    iexact Hfb
  sl_step Hc
  sl_cases hc
  · have hc' := sext_ofNat_inj (by omega) (by omega) hc
    have hfull : (codeBytes ws ++ rest).length = 4 * ws.length := by rw [hc']; exact hinv.2.2.2
    sl_step Hc
    sl_cases hz
    · sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs z hq
      iapply jtp_bgrow (y := z) (nc := 2 * ws.length) (ws := ws) (rest := rest)
        (by subst hq; sl_simp; try exact hy00) (by subst hq; sl_simp; exact hy2)
        (by subst hq; sl_simp; exact hy3) (by subst hq; sl_simp; exact hy8)
        (by subst hq; sl_simp) (by subst hq; sl_simp; try rw [slliw_ofNat (by omega), shl2])
        (by subst hq; sl_simp; try exact slliw_ofNat (by omega))
        (fun k a0 a1 a2 a3 a4 => by
          subst hq
          have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
          simp [updX, a2, a3, a4, this]; exact hy0 k a0 a1 a2 a3 a4)
        hsp hpm hj hl (by have := sext_ofNat_ne (by omega) hz; omega) (by omega) hfull $$ Hc HR HΦ Hs S0 S1 S2 S3 Hos HS He HA Hbp Hlen Hcap Hold [K HFx]
      · iintro %x' %hc Hs Hos HS He HA HJ
        iapply K $$ %x' %hc Hs Hos HS He HA HJ HFx
    · sl_step Hc
      sl_step Hc
      sl_regs z hq
      iapply jtp_bgrow (y := z) (nc := 1024) (ws := ws) (rest := rest)
        (by subst hq; sl_simp; try exact hy00) (by subst hq; sl_simp; exact hy2)
        (by subst hq; sl_simp; exact hy3) (by subst hq; sl_simp; exact hy8)
        (by subst hq; sl_simp) (by subst hq; sl_simp; try rw [slliw_ofNat (by omega), shl2])
        (by subst hq; sl_simp; try exact slliw_ofNat (by omega))
        (fun k a0 a1 a2 a3 a4 => by
          subst hq
          have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
          simp [updX, a2, a3, a4, this]; exact hy0 k a0 a1 a2 a3 a4)
        hsp hpm hj hl (by have : ws.length = 0 := sext_ofNat_inj (b := 0) (by omega) (by omega) (by simpa using hz); omega) (by omega) hfull $$ Hc HR HΦ Hs S0 S1 S2 S3 Hos HS He HA Hbp Hlen Hcap Hold [K HFx]
      · iintro %x' %hc Hs Hos HS He HA HJ
        iapply K $$ %x' %hc Hs Hos HS He HA HJ HFx
  · have hc' : ws.length ≠ cap := fun e => hc (by rw [e])
    have hlr : rest.length = 4 * cap - 4 * ws.length := by
      have := hinv.2.2.2; rw [List.length_append, codeBytes_length] at this; omega
    sl_regs z hq
    unfold oldBlk
    icases Hold with (%hz | Hm)
    · exfalso; obtain ⟨-, h⟩ := hz; have := congrArg List.length h
      simp only [List.length_append, codeBytes_length, List.length_nil] at this; omega
    unfold mblock
    icases Hm with ⟨%hm, Hm1, Hm2, Hb⟩
    iapply jtp_tail (x := x) (y := z) (j := x 10) (b := b) (ws := ws) (rest := rest)
      (by subst hq; sl_simp; try exact hy00) (by subst hq; sl_simp; exact hy2) (by subst hq; sl_simp; exact hy8)
      (by subst hq; sl_simp) (by subst hq; sl_simp; exact sext_ofNat (by omega))
      (fun k a0 a1 a2 a3 a4 => by
            subst hq
            have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
            simp [updX, a2, a3, a4, this]; exact hy0 k a0 a1 a2 a3 a4)
      (by omega) hj (by omega) (by omega) hsp $$ Hc S0 S1 S2 S3 Hlen Hb
    iintro %x' %hc2 Hsl Hlen Hb
    iapply K $$ %x' %hc2 [Hs Hsl] Hos HS He HA [Hcap Hbp Hm1 Hm2 Hlen Hb] HFx
    · iapply (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).2
      iframe Hs; iexact Hsl
    have hL1 : (codeBytes ws ++ rest).length = 4 * cap := hinv.2.2.2
    have hL2 : (codeBytes (ws ++ [encJ 0 ZERO]) ++ rest.drop 4).length = 4 * cap := by
      simp only [List.length_append, codeBytes_length, List.length_drop, List.length_singleton]; omega
    iapply jBuf_close _ (by omega) (by omega) (by omega) hL2 ⟨hm.1, hm.2.1, by omega⟩
    iframe Hbp; iframe Hlen; iframe Hcap; iframe Hb
    rw [hL1]; iframe Hm1; iexact Hm2

set_option maxHeartbeats 8000000 in
/-- `jump_to_pc`'s fixup-table grow path from `40005d4c`. -/
theorem jtp_fgrow {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    {F : List (Nat × Nat)} {t : Nat} {rest : List Byte} {p : Addr} {lc : BitVec 32} {nc : Nat}
    {w0 : BitVec 64}
    (hy00 : y 0 = 0) (hy2 : y 2 = x 2 - 32) (hy3 : y 3 = gpAddr) (hy8 : y 8 = x 10)
    (hy9 : y 9 = BitVec.ofNat 64 t) (hy10 : y 10 = p) (hy11 : y 11 = BitVec.ofNat 64 (8 * nc))
    (hy14 : y 14 = BitVec.ofNat 64 nc)
    (hy0 : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → y k = x k)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0)
    (hl : ws.length + 1 < 2 ^ 28) (hF : F.length + 1 < 2 ^ 28) (ht : t < 2 ^ 31)
    (hn1 : F.length < nc) (hn2 : nc ≤ max 64 (2 * (F.length + 1)))
    (hfull : (codeBytes (fixWords F) ++ rest).length = 8 * F.length) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 20 -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 w0 -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jBuf (x 10) ws -∗ ptsN (x 10 + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 F.length) -∗
      ptsN (x 10 + 44#64) (.own 1) rwPerm 4 lc -∗ ptsN (x 10 + 32#64) (.own 1) rwPerm 8 p -∗
      oldBlk p (codeBytes (fixWords F) ++ rest) -∗
      jtpK x f os ws F t Φ -∗ WP (AExpr.run ⟨&jump_to_pc+0x88#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs S0 S1 S2 S3 Hos HS He HA HJ Hnf Hcap Hfp Hold K
  sl_step Hc with Hcap
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_regs v hv
  iapply xrealloc_spec (x := v) (f := f) (os := os) (Φ := Φ) (pm := pm)
    (by subst hv; sl_simp; try exact hy00) (by subst hv; sl_simp; exact hy3)
    (by subst hv; sl_simp; rw [hy2]; bv_omega) hpm $$ Hc HR HΦ [Hs] Hos HS He HA [Hold]
  · subst hv; sl_simp; rw [hy2, show x 2 - 32 - 160 = x 2 - 192 by bv_omega]; iexact Hs
  · subst hv; sl_simp; rw [hy10]; iexact Hold
  iintro %y' %hcy - Hm HA Hs Hos HS He
  have ey : ∀ k, k ∉ callerSaved → y' k = v k := hcy
  have hra : v 1 &&& 18446744073709551614#64 = &jump_to_pc+0x90#64 := by subst hv; sl_simp
  have hsz : xmSize (v 11) = 8 * nc := by
    subst hv; sl_simp; rw [hy11]; simp only [xmSize]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; try omega
  have hR : xmSize (v 11) - (codeBytes (fixWords F) ++ rest).length = 8 * nc - 8 * F.length := by
    rw [hsz, hfull]
  rw [hra]
  icases Hm with (%hm | Hm)
  · exfalso; rw [hsz, hfull] at hm; omega
  have e8 : y' 8 = x 10 := by rw [ey 8 (by decide)]; subst hv; sl_simp; exact hy8
  have e2 : y' 2 = x 2 - 32 := by rw [ey 2 (by decide)]; subst hv; sl_simp; exact hy2
  sl_step Hc with Hnf
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc with Hfp
  all_goals try (rw [e8]; bv_omega)
  sl_step Hc
  sl_regs z hz
  have ez : ∀ k, k ≠ 14 → z k = y' k := by intro k hk; subst hz; simp [updX, hk]
  have ex : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → z k = x k := by
    intro k hk a1 a2 a8 a9
    rw [ez k (by rintro rfl; exact hk (by decide)), ey k hk]; subst hv
    simp only [updX, a1, _root_.false_and, if_false]; exact hy0 k hk a1 a2 a8 a9
  have hL : (codeBytes (fixWords F) ++ (rest ++ List.replicate (8 * nc - 8 * F.length) 0)).length
      = 8 * nc := by
    simp only [List.length_append, List.length_replicate] at hfull ⊢; omega
  have cv : mblock (y' 10) (xmSize (v 11)) ((codeBytes (fixWords F) ++ rest) ++
      List.replicate (xmSize (v 11) - (codeBytes (fixWords F) ++ rest).length) 0) ⊢
      mblock (y' 10) (8 * nc) (codeBytes (fixWords F) ++ (rest ++ List.replicate (8 * nc - 8 * F.length) 0)) := by
    (rw [hR, hsz, List.append_assoc]) <;> exact .rfl
  ihave Hm := cv $$ Hm
  ihave ⟨%hp, Ha, Hb2, Hk⟩ := fix_open (j := x 10) (p := y' 10) (cap := nc) hn1 hn2 hF hL $$ [Hcap Hfp Hm]
  · isplitl [Hcap]
    · rw [show BitVec.ofNat 32 nc = BitVec.extractLsb' 0 32 (y 14) by
        rw [hy14]; apply BitVec.eq_of_toNat_eq; simp]
      iexact Hcap
    isplitl [Hfp]
    · iexact Hfp
    iexact Hm
  ispecialize Hk $$ %ws.length %t
  iapply jtp_mid (x := x) (y := z) (ws := ws) (F := F) (t := t) (p := y' 10) (w0 := w0)
    (by rw [ez 0 (by decide), ey 0 (by decide)]; subst hv; sl_simp; try exact hy00)
    (by rw [ez 2 (by decide)]; exact e2)
    (by rw [ez 3 (by decide), ey 3 (by decide)]; subst hv; sl_simp; exact hy3)
    (by rw [ez 8 (by decide)]; exact e8)
    (by rw [ez 9 (by decide), ey 9 (by decide)]; subst hv; sl_simp; exact hy9)
    (by rw [ez 10 (by decide)])
    (by subst hz; sl_simp; exact sext_ofNat (by omega)) ex
    hsp hpm hj hl (by omega) ht (by omega) $$ Hc HR HΦ [Hs] S0 S1 S2 S3 Hos HS He HA HJ Hnf Ha Hb2 Hk K
  have hv2 : x 2 - 192 = v 2 - 160 := by subst hv; sl_simp; rw [hy2]; bv_omega
  rw [hv2]; iexact Hs

theorem shl3 (n : Nat) : BitVec.ofNat 64 n <<< 3#6 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem slliw64 {n : Nat} (hn : n < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) <<< 1#5) = BitVec.ofNat 64 (2 * n) := by
  rw [← sext_ofNat (show n < 2 ^ 31 by omega)]; exact slliw_ofNat hn

set_option maxHeartbeats 8000000 in
/-- `jump_to_pc(j, t)`: record a fixup `(len, t)` and emit a placeholder `j 0`. -/
theorem jtp_bin {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    {F : List (Nat × Nat)} {t : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (h11 : x 11 = BitVec.ofNat 64 t) (ht : t < 2 ^ 31)
    (hl : ws.length + 1 < 2 ^ 28) (hF : F.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ jBuf (x 10) ws -∗ jFix (x 10) F -∗
      jtpK x f os ws F t Φ -∗ WP (AExpr.run ⟨&jump_to_pc#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs Hos HS He HA HJ HF K
  unfold jFix
  icases HF with ⟨%p, %cap, %rest, %hinv, Hfp, Hnf, Hcf, Hold⟩
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w1, S1⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w2, S2⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ H4
  have hcap : cap < 2 ^ 31 := by have := hinv.2.1; omega
  sl_step Hc with Hnf
  all_goals try bv_omega
  sl_step Hc with Hcf
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with S2
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc with S3
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hfp
  all_goals try bv_omega
  sl_step Hc
  rw [sext_ofNat (show F.length < 2 ^ 31 by omega), sext_ofNat hcap] at *
  have hS1 : x 2 - 32 + 8#64 = x 2 - 24 := by bv_omega
  have hS2 : x 2 - 32 + 16#64 = x 2 - 16 := by bv_omega
  have hS3 : x 2 - 32 + 24#64 = x 2 - 8 := by bv_omega
  sl_cases hc
  · have hc' : F.length = cap := by have := congrArg BitVec.toNat hc; simp at this; omega
    have hfull : (codeBytes (fixWords F) ++ rest).length = 8 * F.length := by rw [hc']; exact hinv.2.2.2
    sl_step Hc
    sl_cases hz
    · have hnz : F.length ≠ 0 := by intro h; simp [h] at hz
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs z hq
      iapply jtp_fgrow (x := x) (y := z) (ws := ws) (F := F) (t := t) (rest := rest) (p := p)
        (nc := 2 * F.length) (w0 := w0)
        (by subst hq; sl_simp; try exact hx0) (by subst hq; sl_simp; try bv_omega)
        (by subst hq; sl_simp; exact hgp)
        (by subst hq; sl_simp) (by subst hq; sl_simp; exact h11) (by subst hq; sl_simp)
        (by subst hq; sl_simp; rw [slliw64 (by omega), shl3])
        (by subst hq; sl_simp; rw [slliw64 (by omega)])
        (fun k a0 a1 a2 a3 a4 => by
          subst hq
          have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
          simp [updX, a2, a3, a4, this])
        hsp hpm hj hl hF ht (by omega) (by omega) hfull $$ Hc HR HΦ Hs S0 [S1] [S2] [S3] Hos HS He HA HJ
        Hnf Hcf Hfp Hold K
      · iapply ptsN_mv (by bv_omega) $$ S1
      · iapply ptsN_mv (by bv_omega) $$ S2
      · iapply ptsN_mv (by bv_omega) $$ S3
    · have hz0 : F.length = 0 := by
        have h := Classical.not_not.1 hz; have := congrArg BitVec.toNat h; simp at this; omega
      sl_step Hc
      sl_step Hc
      sl_regs z hq
      iapply jtp_fgrow (x := x) (y := z) (ws := ws) (F := F) (t := t) (rest := rest) (p := p)
        (nc := 64) (w0 := w0)
        (by subst hq; sl_simp; try exact hx0) (by subst hq; sl_simp; try bv_omega)
        (by subst hq; sl_simp; exact hgp)
        (by subst hq; sl_simp) (by subst hq; sl_simp; exact h11) (by subst hq; sl_simp)
        (by subst hq; sl_simp) (by subst hq; sl_simp)
        (fun k a0 a1 a2 a3 a4 => by
          subst hq
          have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
          simp [updX, a2, a3, a4, this])
        hsp hpm hj hl hF ht (by omega) (by omega) hfull $$ Hc HR HΦ Hs S0 [S1] [S2] [S3] Hos HS He HA HJ
        Hnf Hcf Hfp Hold K
      · iapply ptsN_mv (by bv_omega) $$ S1
      · iapply ptsN_mv (by bv_omega) $$ S2
      · iapply ptsN_mv (by bv_omega) $$ S3
  · have hc' : F.length ≠ cap := fun e => hc (by rw [e])
    have hlt : F.length < cap := by have := hinv.1; omega
    have hL : (codeBytes (fixWords F) ++ rest).length = 8 * cap := hinv.2.2.2
    sl_regs z hq
    unfold oldBlk
    icases Hold with (%hz | Hm)
    · exfalso; obtain ⟨-, h⟩ := hz; have := congrArg List.length h
      rw [hL] at this; simp at this; omega
    ihave ⟨%hp, Ha, Hb2, Hk⟩ := fix_open (j := x 10) (p := p) (cap := cap) hlt
      (by have := hinv.2.1; omega) hF hL $$ [Hcf Hfp Hm]
    · iframe Hcf; iframe Hfp; rw [hL]; iexact Hm
    ispecialize Hk $$ %ws.length %t
    iapply jtp_mid (x := x) (y := z) (ws := ws) (F := F) (t := t) (p := p) (w0 := w0)
      (by subst hq; sl_simp; try exact hx0) (by subst hq; sl_simp; try bv_omega)
        (by subst hq; sl_simp; exact hgp)
      (by subst hq; sl_simp) (by subst hq; sl_simp; exact h11) (by subst hq; sl_simp)
      (by subst hq; sl_simp)
      (fun k a0 a1 a2 a3 a4 => by
          subst hq
          have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
          simp [updX, a2, a3, a4, this])
      hsp hpm hj hl (by omega) ht (by omega) $$ Hc HR HΦ Hs S0 [S1] [S2] [S3] Hos HS He HA HJ
      Hnf Ha Hb2 Hk K
    · iapply ptsN_mv (by bv_omega) $$ S1
    · iapply ptsN_mv (by bv_omega) $$ S2
    · iapply ptsN_mv (by bv_omega) $$ S3

end JuicySteak.Jit
