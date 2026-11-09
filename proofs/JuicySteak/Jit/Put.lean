import JuicySteak.Jit.Size
import JuicySteak.Jit.Dispatch

/-!
# The JIT compiler's code buffer: `put`
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of a list of instruction words. -/
def codeBytes (ws : List W) : List Byte := ws.flatMap (bytesOf 4)

theorem codeBytes_length (ws : List W) : (codeBytes ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [codeBytes, List.flatMap_cons, List.length_append, bytesOf_length] at ih ⊢; rw [ih]; simp; omega

theorem codeBytes_append (ws vs : List W) : codeBytes (ws ++ vs) = codeBytes ws ++ codeBytes vs := by
  simp [codeBytes]

theorem shl2 (n : Nat) : BitVec.ofNat 64 n <<< 2#6 = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem sext_ofNat {a : Nat} (ha : a < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
  have e : ∀ v : BitVec 32, v < 0x80000000#32 → BitVec.signExtend 64 v = BitVec.setWidth 64 v := by
    intro v hv; bv_decide
  rw [e _ (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sext_ofNat_inj {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (h : BitVec.signExtend 64 (BitVec.ofNat 32 a) = BitVec.signExtend 64 (BitVec.ofNat 32 b)) : a = b := by
  rw [sext_ofNat ha, sext_ofNat hb] at h
  have := congrArg BitVec.toNat h; simp at this; omega

theorem slliw_ofNat {n : Nat} (hn : n < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 n)) <<< 1#5) =
      BitVec.ofNat 64 (2 * n) := by
  have e : ∀ v : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by intro v; bv_decide
  rw [e, show BitVec.ofNat 32 n <<< 1#5 = BitVec.ofNat 32 (2 * n) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega]
  exact sext_ofNat (by omega)

theorem sext_ofNat_ne {n : Nat} (hn : n < 2 ^ 31) (h : ¬BitVec.signExtend 64 (BitVec.ofNat 32 n) = 0) :
    n ≠ 0 := by
  rintro rfl; exact h (by decide)

variable [G : JuicyGS]

/-- The code buffer of the `struct J` at `j` (`buf`, `len`, `cap`), holding the words `ws`. -/
def jBuf (j : Addr) (ws : List W) : IP := iprop(∃ (b : Addr) (cap : Nat) (rest : List Byte),
  ⌜ws.length ≤ cap ∧ cap ≤ max 1024 (2 * ws.length) ∧ ws.length < 2 ^ 28 ∧
    (codeBytes ws ++ rest).length = 4 * cap⌝ ∗
  ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ws.length) ∗
  ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ oldBlk b (codeBytes ws ++ rest))

/-- Store the next word into the free part of the buffer. -/
theorem code_ext (ws : List W) (rest : List Byte) (b : Addr) (hr : 4 ≤ rest.length) :
    bytesAt b rwPerm (codeBytes ws ++ rest) ⊢
      (∃ v : BitVec (8 * 4), ptsN (b + BitVec.ofNat 64 (4 * ws.length)) (.own 1) rwPerm 4 v) ∗
      (∀ w : W, ptsN (b + BitVec.ofNat 64 (4 * ws.length)) (.own 1) rwPerm 4 w -∗
        bytesAt b rwPerm (codeBytes (ws ++ [w]) ++ rest.drop 4)) := by
  obtain ⟨v, hv⟩ := bytesOf_surj (n := 4) (bs := rest.take 4) (by simp; omega)
  have e : rest = bytesOf 4 v ++ rest.drop 4 := by rw [hv, List.take_append_drop]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ b).1 $$ H
  rw [e]
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [← ptsN_eq_bytes, codeBytes_length]
  isplitl [H2]; · iexists v; iexact H2
  iintro %w Hw
  rw [codeBytes_append, List.append_assoc, ← e]
  iapply (bytesQ_append _ _ b).2
  iframe H1
  iapply (bytesQ_append _ _ _).2
  rw [codeBytes_length, show codeBytes [w] = bytesOf 4 w by simp [codeBytes], ← ptsN_eq_bytes]
  iframe Hw
  simp only [bytesOf_length]
  iexact H3

set_option maxHeartbeats 4000000 in
/-- `put` from the store on: `buf[len++] = insn`, restore and return. -/
theorem put_tail {x y f : Nat → BitVec 64} {Φ : Byte → IP} {j b : Addr} {ws : List W} {rest : List Byte}
    {w0 : BitVec 64} {lw : BitVec 32}
    (_hy0 : y 0 = 0) (hy2 : y 2 = x 2 - 32) (hy8 : y 8 = j) (hy10 : y 10 = b)
    (hy15 : y 15 = BitVec.ofNat 64 ws.length)
    (hy : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → y k = x k)
    (hr : 4 ≤ rest.length) (hj : j.toNat % 8 = 0) (hb : b.toNat % 4 = 0)
    (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 w0 -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      ptsN (j + 16#64) (.own 1) rwPerm 4 lw -∗ bytesAt b rwPerm (codeBytes ws ++ rest) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 32) 4 -∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 1)) -∗
        bytesAt b rwPerm (codeBytes (ws ++ [(y 9).setWidth 32]) ++ rest.drop 4) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40005128#64, y, f⟩) {{ Φ }} := by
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
  · rw [show BitVec.setWidth 32 (y 9) = BitVec.extractLsb' 0 32 (y 9) by bv_decide]
    iapply Hb $$ Hv

/-- Close the code buffer after a `put`. -/
theorem jBuf_close {j b : Addr} {ws : List W} {bs : List Byte} {cap : Nat} (w : W)
    (h1 : ws.length + 1 ≤ cap) (h2 : cap ≤ max 1024 (2 * (ws.length + 1))) (h3 : ws.length + 1 < 2 ^ 28)
    (h4 : (codeBytes (ws ++ [w]) ++ bs).length = 4 * cap)
    (hm : b.toNat % 16 = 0 ∧ 16 ≤ b.toNat ∧ b.toNat + 4 * cap < 2 ^ 64) :
    ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ws.length + 1)) ∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗
      ptsN (b - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (4 * cap)) ∗ anyBytes (b - 8) 8 ∗
      bytesAt b rwPerm (codeBytes (ws ++ [w]) ++ bs) ⊢ jBuf j (ws ++ [w]) := by
  iintro ⟨Hbp, Hlen, Hcap, Hm1, Hm2, Hb⟩
  unfold jBuf oldBlk mblock
  iexists b; iexists cap; iexists bs
  rw [show (ws ++ [w]).length = ws.length + 1 by simp, h4]
  isplitr
  · ipureintro; exact ⟨by omega, by omega, by omega, rfl⟩
  iframe Hbp; iframe Hlen; iframe Hcap; iright
  isplitr
  · ipureintro; exact ⟨hm.1, hm.2.1, hm.2.2, rfl⟩
  iframe Hm1; iframe Hm2; iexact Hb

/-- The continuation of `put(j, insn)`. -/
abbrev putK (x f : Nat → BitVec 64) (os : OS) (ws : List W) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗
    errno -∗ allocInv -∗ jBuf (x 10) (ws ++ [(x 11).setWidth 32]) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

set_option maxHeartbeats 8000000 in
/-- `put`'s grow path from `4000515c`: store the new capacity `nc`, `xrealloc` the buffer, and append. -/
theorem put_grow {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    {rest : List Byte} {b : Addr} {lc : BitVec 32} {w0 : BitVec 64} {nc : Nat}
    (hy0 : y 0 = 0) (hy2 : y 2 = x 2 - 32) (hy3 : y 3 = gpAddr) (hy8 : y 8 = x 10) (hy9 : y 9 = x 11)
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
      putK x f os ws Φ -∗ WP (AExpr.run ⟨0x4000515c#64, y, f⟩) {{ Φ }} := by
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
  have hra : v 1 &&& 18446744073709551614#64 = 0x40005164#64 := by subst hv; sl_simp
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
  have z9 : z 9 = x 11 := by rw [ez 9 (by decide), ey 9 (by decide)]; subst hv; sl_simp; exact hy9
  have hlr : rest.length = 0 := by rw [List.length_append, codeBytes_length] at hfull; omega
  iapply put_tail (x := x) (y := z) (j := x 10) (b := y' 10) (ws := ws)
      (rest := rest ++ List.replicate (4 * nc - 4 * ws.length) 0)
      (by rw [ez 0 (by decide), ey 0 (by decide)]; subst hv; sl_simp; try exact hy0)
      (by rw [ez 2 (by decide)]; exact e2) (by rw [ez 8 (by decide)]; exact e8)
      (by rw [ez 10 (by decide)])
      (by subst hz; sl_simp; exact sext_ofNat (by omega)) ex
      (by simp; omega) hj (by have := hm.1; omega) hsp $$ Hc S0 S1 S2 S3 Hlen [Hb]
  · rw [← List.append_assoc, ← hR]; iexact Hb
  iintro %x' %hc2 Hsl Hlen Hb
  rw [z9]
  unfold putK
  iapply K $$ %x' %hc2 [Hs Hsl] Hos HS He HA [Hcap Hbp Hm1 Hm2 Hlen Hb]
  · iapply (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).2
    have hv2 : x 2 - 192 = v 2 - 160 := by subst hv; sl_simp; rw [hy2]; bv_omega
    rw [hv2]; iframe Hs; iexact Hsl
  have hL2 : (codeBytes (ws ++ [(x 11).setWidth 32]) ++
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

set_option maxHeartbeats 8000000 in
/-- `put(j, insn)` (`40005100`): append `insn` to the code buffer, growing it if full. -/
theorem put_bin {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hl : ws.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 24 -∗ osIs os -∗ stdStreams os -∗ errno -∗
      allocInv -∗ jBuf (x 10) ws -∗ putK x f os ws Φ -∗ WP (AExpr.run ⟨0x40005100#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs Hos HS He HA HJ K
  unfold jBuf; icases HJ with ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w1, S1⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w2, S2⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ H4
  sl_step Hc with Hlen
  all_goals try bv_omega
  sl_step Hc with Hcap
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
  sl_step Hc with Hbp
  all_goals try bv_omega
  sl_step Hc
  sl_cases hc
  · have hc' := sext_ofNat_inj (by omega) (by omega) hc
    have hfull : (codeBytes ws ++ rest).length = 4 * ws.length := by rw [hc']; exact hinv.2.2.2
    sl_step Hc
    sl_cases hz
    · sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs y hy
      iapply put_grow (y := y) (nc := 2 * ws.length) (ws := ws) (rest := rest)
        (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; bv_omega)
        (by subst hy; sl_simp; exact hgp) (by subst hy; sl_simp) (by subst hy; sl_simp)
        (by subst hy; sl_simp) (by subst hy; sl_simp; rw [slliw_ofNat (by omega), shl2])
        (by subst hy; sl_simp; exact slliw_ofNat (by omega))
        (fun k a0 a1 a2 a3 a4 => by
          subst hy
          have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 14 ∧ k ≠ 15 := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
          simp [updX, a2, a3, a4, this])
        hsp hpm hj hl (by have := sext_ofNat_ne (by omega) hz; omega) (by omega) hfull $$ Hc HR HΦ Hs S0 [S1] [S2] [S3] Hos HS He HA Hbp Hlen Hcap Hold K
      · iapply ptsN_mv (by bv_omega) $$ S1
      · iapply ptsN_mv (by bv_omega) $$ S2
      · iapply ptsN_mv (by bv_omega) $$ S3
    · sl_step Hc
      sl_step Hc
      sl_regs y hy
      iapply put_grow (y := y) (nc := 1024) (ws := ws) (rest := rest)
        (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; bv_omega)
        (by subst hy; sl_simp; exact hgp) (by subst hy; sl_simp) (by subst hy; sl_simp)
        (by subst hy; sl_simp) (by subst hy; sl_simp) (by subst hy; sl_simp)
        (fun k a0 a1 a2 a3 a4 => by
          subst hy
          have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 14 ∧ k ≠ 15 := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
          simp [updX, a2, a3, a4, this])
        hsp hpm hj hl (by have : ws.length = 0 := sext_ofNat_inj (b := 0) (by omega) (by omega) (by simpa using hz); omega) (by omega) hfull $$ Hc HR HΦ Hs S0 [S1] [S2] [S3] Hos HS He HA Hbp Hlen Hcap Hold K
      · iapply ptsN_mv (by bv_omega) $$ S1
      · iapply ptsN_mv (by bv_omega) $$ S2
      · iapply ptsN_mv (by bv_omega) $$ S3
  · have hc' : ws.length ≠ cap := fun e => hc (by rw [e])
    have hlr : rest.length = 4 * cap - 4 * ws.length := by
      have := hinv.2.2.2; rw [List.length_append, codeBytes_length] at this; omega
    sl_regs y hy
    unfold oldBlk
    icases Hold with (%hz | Hm)
    · exfalso; obtain ⟨-, h⟩ := hz; have := congrArg List.length h
      simp only [List.length_append, codeBytes_length, List.length_nil] at this; omega
    unfold mblock
    icases Hm with ⟨%hm, Hm1, Hm2, Hb⟩
    iapply put_tail (x := x) (y := y) (j := x 10) (b := b) (ws := ws) (rest := rest)
      (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; bv_omega) (by subst hy; sl_simp)
      (by subst hy; sl_simp) (by subst hy; sl_simp; exact sext_ofNat (by omega))
      (fun k a0 a1 a2 a3 a4 => by
        subst hy
        have : k ≠ 10 ∧ k ≠ 14 ∧ k ≠ 15 := by refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
        simp [updX, a2, a3, a4, this])
      (by omega) hj (by omega) hsp $$ Hc S0 [S1] [S2] [S3] Hlen Hb
    · iapply ptsN_mv (by bv_omega) $$ S1
    · iapply ptsN_mv (by bv_omega) $$ S2
    · iapply ptsN_mv (by bv_omega) $$ S3
    iintro %x' %hc2 Hsl Hlen Hb
    have hy9 : y 9 = x 11 := by subst hy; sl_simp
    rw [hy9]
    unfold putK
    iapply K $$ %x' %hc2 [Hs Hsl] Hos HS He HA [Hcap Hbp Hm1 Hm2 Hlen Hb]
    · iapply (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).2
      iframe Hs; iexact Hsl
    have hL1 : (codeBytes ws ++ rest).length = 4 * cap := hinv.2.2.2
    have hL2 : (codeBytes (ws ++ [(x 11).setWidth 32]) ++ rest.drop 4).length = 4 * cap := by
      simp only [List.length_append, codeBytes_length, List.length_drop, List.length_singleton]; omega
    iapply jBuf_close _ (by omega) (by omega) (by omega) hL2 ⟨hm.1, hm.2.1, by omega⟩
    iframe Hbp; iframe Hlen; iframe Hcap; iframe Hb
    rw [hL1]; iframe Hm1; iexact Hm2

end JuicySteak.Jit
