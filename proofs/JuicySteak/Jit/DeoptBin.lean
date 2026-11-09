import JuicySteak.Jit.PatchBin

/-! Binary spec of `deopt_if`: emit a guard branch and record it in `guards`. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

/-- `guards`/`nguards`/`nguards_total` of the `struct J` at `j`. -/
def jGuards (j : Addr) (gs : List Nat) (tot : Nat) : IP := iprop(∃ vs : List W,
  ⌜gs.length ≤ 64 ∧ vs.length = 64 ∧ vs.take gs.length = gs.map (BitVec.ofNat 32)⌝ ∗
  bytesAt (j + 56#64) rwPerm (codeBytes vs) ∗ ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 gs.length) ∗
  ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 tot))

set_option maxHeartbeats 8000000 in
/-- `deopt_if` from `40005df0`: store the branch, record it as a guard, and return. -/
theorem deopt_tail {x y f : Nat → BitVec 64} {Φ : Byte → IP} {j b : Addr} {ws : List W} {rest : List Byte}
    {vs : List W} {n tot : Nat} {lw : BitVec 32}
    (hy2 : y 2 = x 2 - 32) (hy8 : y 8 = j) (hy10 : y 10 = b)
    (hy15 : y 15 = BitVec.ofNat 64 ws.length) (hy18 : y 18 = BitVec.ofNat 64 n)
    (hy : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → y k = x k)
    (hr : 4 ≤ rest.length) (hj : j.toNat % 8 = 0) (hb : b.toNat % 4 = 0) (hn : n < 64) (hvs : vs.length = 64)
    (_hl : ws.length < 2 ^ 28) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 lw -∗ bytesAt b rwPerm (codeBytes ws ++ rest) -∗
      bytesAt (j + 56#64) rwPerm (codeBytes vs) -∗ ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 tot) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 32) 4 -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 1)) -∗
        bytesAt b rwPerm (codeBytes (ws ++ [(y 9).setWidth 32]) ++ rest.drop 4) -∗
        bytesAt (j + 56#64) rwPerm (codeBytes (vs.set n (BitVec.ofNat 32 ws.length))) -∗
        ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (tot + 1)) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&deopt_if+0x58#64, y, f⟩) {{ Φ }} := by
  iintro #Hc S0 S1 S2 S3 Hlen Hb Hgs Htot K
  ihave ⟨⟨%v, Hv⟩, Hb⟩ := code_ext ws rest b hr $$ Hb
  ihave ⟨Hg, Hgk⟩ := code_upd vs [] (j + 56#64) n (by omega) $$ [Hgs]
  · rw [List.append_nil]; iexact Hgs
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hlen
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_step Hc with Hv
  all_goals try (rw [hy10, hy15, shl2]; done)
  sl_step Hc with Hlen
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc with Htot
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hg
  all_goals try (rw [hy8, hy18, show ∀ a : BitVec 64, a <<< 2#6 = a * 4 from fun a => by bv_decide]; bv_omega)
  sl_step Hc
  sl_step Hc with S3
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with Htot
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc with S2
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with S0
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
    by_cases a18 : k = 18
    · subst a18; sl_simp
    have : k ≠ 10 ∧ k ≠ 14 ∧ k ≠ 15 := by refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    simp only [updX, a1, a2, a8, a9, a18, this, _root_.false_and, if_false]
    exact hy k hk a1 a2 a8 a9 a18
  iapply K $$ %z %hcz [S0 S1 S2 S3] [Hlen] [Hb Hv] [Hg Hgk] [Htot]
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
  · rw [show BitVec.setWidth 32 (y 9) = BitVec.extractLsb' 0 32 (y 9) by bv_decide]
    iapply Hb $$ Hv
  · rw [show BitVec.ofNat 32 ws.length = BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
        (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
          (y 15 + 1#64)))) + 18446744073709551615#64))) by
        rw [hy15, show BitVec.ofNat 32 ws.length = (BitVec.ofNat 64 ws.length).setWidth 32 by
          apply BitVec.eq_of_toNat_eq; simp]
        generalize BitVec.ofNat 64 ws.length = L; bv_decide]
    ihave H := Hgk $$ Hg
    rw [List.append_nil]; iexact H
  · rw [show BitVec.ofNat 32 (tot + 1) = BitVec.extractLsb' 0 32 (BitVec.signExtend 64
        (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 tot) + 1#64))) by
        rw [show BitVec.ofNat 32 (tot + 1) = BitVec.ofNat 32 tot + 1 by
          apply BitVec.eq_of_toNat_eq; simp]
        generalize BitVec.ofNat 32 tot = T; bv_decide]
    iexact Htot

/-- The continuation of `deopt_if`'s emission (before repacking `jBuf`'s neighbours). -/
abbrev dK (x f : Nat → BitVec 64) (os : OS) (ws : List W) (w : W) (vs : List W) (n tot : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗
    errno -∗ allocInv -∗ jBuf (x 10) (ws ++ [w]) -∗
    bytesAt (x 10 + 56#64) rwPerm (codeBytes (vs.set n (BitVec.ofNat 32 ws.length))) -∗
    ptsN (x 10 + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (tot + 1)) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxHeartbeats 8000000 in
/-- `deopt_if`'s grow path from `40005e4c`: store the new capacity `nc`, `xrealloc` the buffer, and append. -/
theorem deopt_grow {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    {rest : List Byte} {b : Addr} {lc : BitVec 32} {nc : Nat} {vs : List W} {n tot : Nat}
    (hy0 : y 0 = 0) (hy2 : y 2 = x 2 - 32) (hy3 : y 3 = gpAddr) (hy8 : y 8 = x 10)
    (hy10 : y 10 = b) (hy11 : y 11 = BitVec.ofNat 64 (4 * nc)) (hy15 : y 15 = BitVec.ofNat 64 nc)
    (hy18 : y 18 = BitVec.ofNat 64 n)
    (hy : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → y k = x k)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0)
    (hl : ws.length + 1 < 2 ^ 28) (hn1 : ws.length < nc) (hn2 : nc ≤ max 1024 (2 * (ws.length + 1)))
    (hfull : (codeBytes ws ++ rest).length = 4 * ws.length) (hn : n < 64) (hvs : vs.length = 64) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 20 -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      ptsN (x 10 + 8#64) (.own 1) rwPerm 8 b -∗
      ptsN (x 10 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) -∗
      ptsN (x 10 + 20#64) (.own 1) rwPerm 4 lc -∗ oldBlk b (codeBytes ws ++ rest) -∗
      bytesAt (x 10 + 56#64) rwPerm (codeBytes vs) -∗ ptsN (x 10 + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 tot) -∗
      dK x f os ws ((y 9).setWidth 32) vs n tot Φ -∗ WP (AExpr.run ⟨&deopt_if+0xb4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs S0 S1 S2 S3 Hos HS He HA Hbp Hlen Hcap Hold Hgs Htot K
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
  have hra : v 1 &&& 18446744073709551614#64 = &deopt_if+0xbc#64 := by subst hv; sl_simp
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
  have ex : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → z k = x k := by
    intro k hk a1 a2 a8 a9 a18
    rw [ez k (by rintro rfl; exact hk (by decide)), ey k hk]; subst hv
    simp only [updX, a1, _root_.false_and, if_false]; exact hy k hk a1 a2 a8 a9 a18
  have z9 : z 9 = y 9 := by rw [ez 9 (by decide), ey 9 (by decide)]; subst hv; sl_simp
  have hlr : rest.length = 0 := by rw [List.length_append, codeBytes_length] at hfull; omega
  iapply deopt_tail (x := x) (y := z) (j := x 10) (b := y' 10) (ws := ws)
      (rest := rest ++ List.replicate (4 * nc - 4 * ws.length) 0)
      (by rw [ez 2 (by decide)]; exact e2) (by rw [ez 8 (by decide)]; exact e8)
      (by rw [ez 10 (by decide)])
      (by subst hz; sl_simp; exact sext_ofNat (by omega))
      (by rw [ez 18 (by decide), ey 18 (by decide)]; subst hv; sl_simp; exact hy18) ex
      (by simp; omega) hj (by have := hm.1; omega) hn hvs (by omega) hsp $$ Hc S0 S1 S2 S3 Hlen [Hb] Hgs Htot
  · rw [← List.append_assoc, ← hR]; iexact Hb
  iintro %x' %hc2 Hsl Hlen Hb Hgs Htot
  rw [z9]
  iapply K $$ %x' %hc2 [Hs Hsl] Hos HS He HA [Hcap Hbp Hm1 Hm2 Hlen Hb] Hgs Htot
  · iapply (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).2
    have hv2 : x 2 - 192 = v 2 - 160 := by subst hv; sl_simp; rw [hy2]; bv_omega
    rw [hv2]; iframe Hs; iexact Hsl
  have hL2 : (codeBytes (ws ++ [(y 9).setWidth 32]) ++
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

omit G in
theorem deopt_word {rs2 rs1 f3 : Nat} (h2 : rs2 < 32) (h1 : rs1 < 32) (h3 : f3 < 8) :
    BitVec.setWidth 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rs2) <<< 20#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 f3) <<< 12#5) |||
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 rs1) <<< 15#5) ||| 99#64))) =
      encB 0 rs2 rs1 f3 := by
  unfold encB
  rw [ofNat32_of_lt h2, ofNat32_of_lt h1, ofNat32_of_lt (show f3 < 32 by omega)]
  have : BitVec.ofNat 64 rs2 < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have : BitVec.ofNat 64 rs1 < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have : BitVec.ofNat 64 f3 < 8#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 rs2 = A at *
  generalize BitVec.ofNat 64 rs1 = B at *
  generalize BitVec.ofNat 64 f3 = C at *
  bv_decide

omit G in
theorem take_set_succ {α} (vs : List α) (n : Nat) (w : α) (hn : n < vs.length) :
    (vs.set n w).take (n + 1) = vs.take n ++ [w] := by
  rw [List.take_add_one, List.getElem?_set_self (by omega)]
  simp [List.take_set]
  exact List.set_eq_of_length_le (by simp; omega)

/-- The continuation of `deopt_if(j, f3, rs1, rs2)`, which emits `w`. -/
abbrev deoptK (x f : Nat → BitVec 64) (os : OS) (ws : List W) (w : W) (fb : Bool) (gs : List Nat) (tot : Nat)
    (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗
    errno -∗ allocInv -∗
    (if gs.length = 64 then jBuf (x 10) ws ∗ jFailed (x 10) true ∗ jGuards (x 10) gs tot
     else jBuf (x 10) (ws ++ [w]) ∗ jFailed (x 10) fb ∗ jGuards (x 10) (gs ++ [ws.length]) (tot + 1)) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

theorem deopt_close {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {ws : List W} {w : W} {fb : Bool}
    {gs : List Nat} {tot : Nat} {vs : List W} (hn : gs.length < 64) (hvs : vs.length = 64)
    (htk : vs.take gs.length = gs.map (BitVec.ofNat 32)) :
    ⊢ deoptK x f os ws w fb gs tot Φ -∗ jFailed (x 10) fb -∗
      ptsN (x 10 + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (gs.length + 1)) -∗
      dK x f os ws w vs gs.length tot Φ := by
  iintro K HF Hng %x' %hc Hs Hos HS He HA HJ Hgs Htot
  iapply K $$ %x' %hc Hs Hos HS He HA
  rw [if_neg (by omega)]
  iframe HJ; iframe HF
  unfold jGuards
  iexists vs.set gs.length (BitVec.ofNat 32 ws.length)
  isplitr
  · ipureintro
    refine ⟨by simp; omega, by simp [hvs], ?_⟩
    rw [List.length_append, List.length_singleton, take_set_succ _ _ _ (by omega), htk]; simp
  iframe Hgs
  rw [show (gs ++ [ws.length]).length = gs.length + 1 by simp]
  iframe Hng; iexact Htot

set_option maxHeartbeats 8000000 in
/-- `deopt_if(j, f3, rs1, rs2)` (`40005d98`). -/
theorem deopt_bin {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W} {fb : Bool}
    {gs : List Nat} {tot f3 rs1 rs2 : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (h11 : x 11 = BitVec.ofNat 64 f3) (h12 : x 12 = BitVec.ofNat 64 rs1)
    (h13 : x 13 = BitVec.ofNat 64 rs2) (hf3 : f3 < 8) (hr1 : rs1 < 32) (hr2 : rs2 < 32)
    (hl : ws.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ jBuf (x 10) ws -∗ jFailed (x 10) fb -∗ jGuards (x 10) gs tot -∗
      deoptK x f os ws (encB 0 rs2 rs1 f3) fb gs tot Φ -∗ WP (AExpr.run ⟨&deopt_if#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs Hos HS He HA HJ HF HG K
  unfold jGuards
  icases HG with ⟨%vs, %hv, Hgs, Hng, Htot⟩
  obtain ⟨hg64, hvs, htk⟩ := hv
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w1, S1⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w2, S2⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ H4
  unfold jFailed
  sl_step Hc
  sl_step Hc with S0
  all_goals try bv_omega
  sl_step Hc with Hng
  all_goals try bv_omega
  sl_step Hc with S2
  all_goals try bv_omega
  sl_step Hc with S3
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [sext_ofNat (show gs.length < 2 ^ 31 by omega)] at *
  sl_cases hfull
  · have h64 : gs.length = 64 := by
      have := congrArg BitVec.toNat hfull; simp at this; omega
    sl_step Hc with S3
    all_goals try bv_omega
    sl_step Hc with S2
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc with HF
    all_goals try bv_omega
    sl_step Hc with S0
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have hcl : Clobbers x y callerSaved := by
      intro k hk; subst hy
      by_cases a2 : k = 2
      · subst a2; sl_simp; bv_omega
      have : k ≠ 15 := fun h => hk (by subst h; decide)
      simp [updX, a2, this]
      repeat' split
      all_goals simp_all
    iapply K $$ %y %hcl [Hs S0 S1 S2 S3] Hos HS He HA
    · iapply (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).2
      iframe Hs
      iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
      iapply slots_succ.2; isplitl [S1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S1
      iapply slots_succ.2; isplitl [S2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S2
      iapply slots_succ.2; isplitl [S3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S3
      iempintro
    rw [if_pos h64]
    iframe HJ
    isplitl [HF]
    · unfold jFailed; simp; iexact HF
    unfold jGuards
    iexists vs
    isplitr; · ipureintro; exact ⟨hg64, hvs, htk⟩
    iframe Hgs; iframe Htot; iexact Hng
  · have hn : gs.length < 64 := by
      have : gs.length ≠ 64 := fun e => hfull (by rw [e])
      omega
    unfold jBuf; icases HJ with ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
    sl_step Hc with S1
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hlen
    all_goals try bv_omega
    sl_step Hc with Hcap
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hng
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc with Hbp
    all_goals try bv_omega
    sl_step Hc
    ihave Kd := deopt_close (x := x) (f := f) (os := os) (Φ := Φ) (ws := ws) (w := encB 0 rs2 rs1 f3) hn hvs htk $$ K [HF] [Hng]
    · unfold jFailed; iexact HF
    · rw [show BitVec.ofNat 32 (gs.length + 1) = BitVec.extractLsb' 0 32 (BitVec.signExtend 64
          (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 gs.length + 1#64))) by
          rw [show BitVec.ofNat 32 (gs.length + 1) = (BitVec.ofNat 64 gs.length + 1#64).setWidth 32 by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
          generalize BitVec.ofNat 64 gs.length = L; bv_decide]
      iexact Hng
    sl_cases hc
    · have hc' := sext_ofNat_inj (by omega) (by omega) hc
      have hfull : (codeBytes ws ++ rest).length = 4 * ws.length := by rw [hc']; exact hinv.2.2.2
      sl_step Hc
      sl_cases hz
      · sl_step Hc
        sl_step Hc
        sl_step Hc
        sl_regs y hy
        have hw : (y 9).setWidth 32 = encB 0 rs2 rs1 f3 := by subst hy; sl_simp; rw [h11, h12, h13]; exact deopt_word hr2 hr1 hf3
        iapply deopt_grow (y := y) (nc := 2 * ws.length) (ws := ws) (rest := rest) (vs := vs) (n := gs.length) (tot := tot)
          (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; bv_omega)
          (by subst hy; sl_simp; exact hgp) (by subst hy; sl_simp)
          (by subst hy; sl_simp) (by subst hy; sl_simp; try rw [slliw_ofNat (by omega), shl2])
          (by subst hy; sl_simp; try exact slliw_ofNat (by omega))
          (by subst hy; sl_simp; try exact sext_ofNat (by omega))
          (fun k a0 a1 a2 a3 a4 a5 => by
            subst hy
            have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
            simp [updX, a2, a3, a4, a5, this])
          hsp hpm hj hl (by have := sext_ofNat_ne (by omega) hz; omega) (by omega) hfull hn hvs $$ Hc HR HΦ Hs S0 [S1] [S2] [S3] Hos HS He HA Hbp Hlen Hcap Hold Hgs Htot [Kd]
        · iapply ptsN_mv (by bv_omega) $$ S1
        · iapply ptsN_mv (by bv_omega) $$ S2
        · iapply ptsN_mv (by bv_omega) $$ S3
        · rw [hw]; iexact Kd
      · sl_step Hc
        sl_step Hc
        sl_regs y hy
        have hw : (y 9).setWidth 32 = encB 0 rs2 rs1 f3 := by subst hy; sl_simp; rw [h11, h12, h13]; exact deopt_word hr2 hr1 hf3
        iapply deopt_grow (y := y) (nc := 1024) (ws := ws) (rest := rest) (vs := vs) (n := gs.length) (tot := tot)
          (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; bv_omega)
          (by subst hy; sl_simp; exact hgp) (by subst hy; sl_simp)
          (by subst hy; sl_simp) (by subst hy; sl_simp; try rw [slliw_ofNat (by omega), shl2])
          (by subst hy; sl_simp; try exact slliw_ofNat (by omega))
          (by subst hy; sl_simp; try exact sext_ofNat (by omega))
          (fun k a0 a1 a2 a3 a4 a5 => by
            subst hy
            have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
            simp [updX, a2, a3, a4, a5, this])
          hsp hpm hj hl (by have : ws.length = 0 := sext_ofNat_inj (b := 0) (by omega) (by omega) (by simpa using hz); omega) (by omega) hfull hn hvs $$ Hc HR HΦ Hs S0 [S1] [S2] [S3] Hos HS He HA Hbp Hlen Hcap Hold Hgs Htot [Kd]
        · iapply ptsN_mv (by bv_omega) $$ S1
        · iapply ptsN_mv (by bv_omega) $$ S2
        · iapply ptsN_mv (by bv_omega) $$ S3
        · rw [hw]; iexact Kd
    · have hc' : ws.length ≠ cap := fun e => hc (by rw [e])
      have hlr : rest.length = 4 * cap - 4 * ws.length := by
        have := hinv.2.2.2; rw [List.length_append, codeBytes_length] at this; omega
      sl_regs y hy
      have hw : (y 9).setWidth 32 = encB 0 rs2 rs1 f3 := by subst hy; sl_simp; rw [h11, h12, h13]; exact deopt_word hr2 hr1 hf3
      unfold oldBlk
      icases Hold with (%hz | Hm)
      · exfalso; obtain ⟨-, h⟩ := hz; have := congrArg List.length h
        simp only [List.length_append, codeBytes_length, List.length_nil] at this; omega
      unfold mblock
      icases Hm with ⟨%hm, Hm1, Hm2, Hb⟩
      iapply deopt_tail (x := x) (y := y) (j := x 10) (b := b) (ws := ws) (rest := rest) (vs := vs) (n := gs.length)
        (by subst hy; sl_simp; bv_omega) (by subst hy; sl_simp)
        (by subst hy; sl_simp) (by subst hy; sl_simp; exact sext_ofNat (by omega))
        (by subst hy; sl_simp; try exact sext_ofNat (by omega))
        (fun k a0 a1 a2 a3 a4 a5 => by
            subst hy
            have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
            simp [updX, a2, a3, a4, a5, this])
        (by omega) hj (by omega) hn hvs (by omega) hsp $$ Hc S0 [S1] [S2] [S3] Hlen Hb Hgs Htot
      · iapply ptsN_mv (by bv_omega) $$ S1
      · iapply ptsN_mv (by bv_omega) $$ S2
      · iapply ptsN_mv (by bv_omega) $$ S3
      iintro %x' %hc2 Hsl Hlen Hb Hgs Htot
      rw [hw]
      iapply Kd $$ %x' %hc2 [Hs Hsl] Hos HS He HA [Hcap Hbp Hm1 Hm2 Hlen Hb] Hgs Htot
      · iapply (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).2
        iframe Hs; iexact Hsl
      have hL1 : (codeBytes ws ++ rest).length = 4 * cap := hinv.2.2.2
      have hL2 : (codeBytes (ws ++ [encB 0 rs2 rs1 f3]) ++ rest.drop 4).length = 4 * cap := by
        simp only [List.length_append, codeBytes_length, List.length_drop, List.length_singleton]; omega
      iapply jBuf_close _ (by omega) (by omega) (by omega) hL2 ⟨hm.1, hm.2.1, by omega⟩
      iframe Hbp; iframe Hlen; iframe Hcap; iframe Hb
      rw [hL1]; iframe Hm1; iexact Hm2

end JuicySteak.Jit
