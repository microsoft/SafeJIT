/-
`add_patch` (`400009c4`): append a jump site to a loop's `breaks`/`continues` list.
-/
import JuicySteak.Sep.CompTokIs

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- The bytes of a list of `int`s. -/
def intsBytes (ps : List (BitVec 32)) : List Byte := ps.flatMap (bytesOf 4)

omit G HG in
theorem intsBytes_length (ps : List (BitVec 32)) : (intsBytes ps).length = 4 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [intsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at ih ⊢; rw [ih]
    simp; omega

omit G HG in
theorem ap_lo (m : Nat) : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m := by
  apply BitVec.eq_of_toNat_eq; simp; try omega

omit G HG in
theorem ap_dbl (n : Nat) : BitVec.ofNat 32 n <<< 1#5 = BitVec.ofNat 32 (2 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; try omega

/-- A patch list `int *v, n, cap` at `a` (`v` at `a`, `n` at `a + 8`, `cap` at `a + 12`). -/
def plAt (a : Addr) (ps : List (BitVec 32)) : IP :=
  iprop(∃ (p : Addr) (cap : Nat), ⌜ps.length ≤ cap ∧ cap < 2 ^ 30⌝ ∗
    ptsN a (.own 1) rwPerm 8 p ∗ ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ps.length) ∗
    ptsN (a + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (4 * cap) (intsBytes ps))

omit HG in
theorem plAt_eq {a : Addr} {ps : List (BitVec 32)} : plAt a ps ⊣⊢
    ∃ (p : Addr) (cap : Nat), ⌜ps.length ≤ cap ∧ cap < 2 ^ 30⌝ ∗
      ptsN a (.own 1) rwPerm 8 p ∗ ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ps.length) ∗
      ptsN (a + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (4 * cap) (intsBytes ps) := .rfl

omit G HG in
theorem intsBytes_snoc (ps : List (BitVec 32)) (v : BitVec 32) :
    intsBytes (ps ++ [v]) = intsBytes ps ++ bytesOf 4 v := by
  simp [intsBytes, List.flatMap_append]

set_option maxHeartbeats 16000000 in
/-- `400009f4`: store `at` and bump `n`, then return. -/
theorem ap_tail {x y f : Nat → BitVec 64} {ps : List (BitVec 32)} {p : Addr} {cap : Nat} {Φ : Byte → IP}
    (hsp : (x 2).toNat % 16 = 0) (hsl : 192 ≤ (x 2).toNat)
    (hal : (x 10).toNat % 8 = 0) (h11 : x 11 = x 10 + 8#64) (h12 : x 12 = x 10 + 12#64)
    (hy : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved)) (h2 : y 2 = x 2 - 32)
    (h8 : y 8 = x 11) (h9 : y 9 = x 10) (h18 : y 18 = x 13) (h10 : y 10 = p)
    (h15 : y 15 = (BitVec.ofNat 32 ps.length).signExtend 64) (hc : ps.length < cap ∧ cap < 2 ^ 30) :
    ⊢ textCode -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗
        plAt (x 10) (ps ++ [(x 13).setWidth 32]) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      slots (x 2 - 192) 20 -∗ rtWorld -∗ sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗
      sv (x 2 - 16) (x 8) -∗ sv (x 2 - 8) (x 1) -∗ ptsN (x 10) (.own 1) rwPerm 8 p -∗
      ptsN (x 10 + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ps.length) -∗
      ptsN (x 10 + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (4 * cap) (intsBytes ps) -∗
      WP (AExpr.run ⟨&add_patch+0x30#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K Hs HW S18 S9 S8 S1 HV HN HC HB
  ihave ⟨%w, %⟨ha, hp16⟩, Hw, KB⟩ := gbuf_push 4 (by rw [intsBytes_length]; omega) (by omega) $$ HB
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [h8, h11]; bv_omega)
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  case haa =>
    rw [h10, h15, intsBytes_length, cs_sext_ofNat (by omega)]
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  case hal => rw [ha, intsBytes_length]; omega
  sl_step Hc with S9
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S18
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hA : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by rw [← hw]; eclobu hy
  have hC : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix (clob_fix (clob_fix hA (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp; rw [h2]; bv_omega)) (by rw [← hw]; sl_simp)) (by rw [← hw]; sl_simp))
      (by rw [← hw]; sl_simp)
  have hl1 : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 15 + 1#64))) =
      BitVec.ofNat 32 (ps ++ [(x 13).setWidth 32]).length := by
    have e : ∀ m, m < 2 ^ 31 → BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m := by
      intro m hm; apply BitVec.eq_of_toNat_eq; simp; try omega
    rw [h15, cs_sext_ofNat (by omega), show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add,
      e _ (by omega), cs_sext_ofNat (by omega), e _ (by omega)]
    simp
  rw [hl1]
  iapply K $$ %w %hC [Hs S18 S9 S8 S1] HW
  · iapply (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).2
    iframe Hs; iapply ti_frame; iframe
  unfold plAt
  iexists p, cap
  isplitr; · ipureintro; simp; omega
  iframe HV; iframe HN; iframe HC
  ihave HB := KB $$ Hw
  rw [intsBytes_snoc, show (x 13).setWidth 32 = BitVec.extractLsb' 0 32 (y 18) by
    rw [h18]; apply BitVec.eq_of_toNat_eq; simp]
  iexact HB

set_option maxHeartbeats 16000000 in
/-- `40000a2c`: store the new capacity and `xrealloc` the list. -/
theorem ap_grow {x y f : Nat → BitVec 64} {pm : Perm} {ps : List (BitVec 32)} {p : Addr} {cap c' : Nat}
    {Φ : Byte → IP} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (hsl : 192 ≤ (x 2).toNat)
    (hal : (x 10).toNat % 8 = 0) (h11 : x 11 = x 10 + 8#64) (h12 : x 12 = x 10 + 12#64)
    (hy : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved)) (h2 : y 2 = x 2 - 32)
    (h8 : y 8 = x 11) (h9 : y 9 = x 10) (h18 : y 18 = x 13) (h10 : y 10 = p) (hy12 : y 12 = x 12)
    (h15 : y 15 = (BitVec.ofNat 32 c').signExtend 64) (hy11 : y 11 = BitVec.ofNat 64 (4 * c'))
    (hc : ps.length = cap ∧ ps.length < c' ∧ c' < 2 ^ 30) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗
        plAt (x 10) (ps ++ [(x 13).setWidth 32]) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      slots (x 2 - 192) 20 -∗ rtWorld -∗ sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗
      sv (x 2 - 16) (x 8) -∗ sv (x 2 - 8) (x 1) -∗ ptsN (x 10) (.own 1) rwPerm 8 p -∗
      ptsN (x 10 + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ps.length) -∗
      ptsN (x 10 + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf p (4 * cap) (intsBytes ps) -∗
      WP (AExpr.run ⟨&add_patch+0x68#64, y, f⟩) {{ Φ }} := by
  iintro #HR #HΦ K Hs HW S18 S9 S8 S1 HV HN HC HB
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with HC
  all_goals try (rw [hy12, h12]; bv_omega)
  sl_step Hc
  sl_regs u hu
  iapply xrealloc_gbuf (x := u) (f := f) (Φ := Φ) (pm := pm) (n := 4 * c') (bs := intsBytes ps)
    (by rw [← hu]; sl_simp; exact (hy 0 (by decide)).trans hx0)
    (by rw [← hu]; sl_simp; exact (hy 3 (by decide)).trans hgp)
    (by rw [← hu]; sl_simp; rw [h2]; bv_omega) (by rw [← hu]; sl_simp; exact h10)
    (by rw [← hu]; sl_simp; exact hy11) (by rw [intsBytes_length]; omega) (by omega) (by omega)
    $$ HR HΦ [Hs] HW HB
  · rw [show u 2 - 160 = x 2 - 192 by rw [← hu]; sl_simp; rw [h2]; bv_omega]; iexact Hs
  iintro %x1 %hc1 Hs HW HB
  rw [show u 1 &&& 18446744073709551614#64 = &add_patch+0x70#64 by rw [← hu]; sl_simp; try rfl]
  rw [show u 2 - 160 = x 2 - 192 by rw [← hu]; sl_simp; rw [h2]; bv_omega]
  have eA : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by
    have : Clobbers x u (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by rw [← hu]; eclobu hy
    exact this.trans (hc1.mono fun j hj => by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  have e8 : x1 8 = x 11 := by rw [hc1 8 (by decide), ← hu]; sl_simp; exact h8
  have e9 : x1 9 = x 10 := by rw [hc1 9 (by decide), ← hu]; sl_simp; exact h9
  sl_step Hc with HN
  all_goals try (rw [e8, h11]; bv_omega)
  sl_step Hc with HV
  all_goals try (rw [e9]; bv_omega)
  sl_step Hc
  sl_regs w hw
  iapply ap_tail (x := x) (y := w) (cap := c') hsp hsl hal h11 h12 (by rw [← hw]; eclobu eA)
    (by rw [← hw]; sl_simp; rw [hc1 2 (by decide), ← hu]; sl_simp; exact h2)
    (by rw [← hw]; sl_simp; exact e8) (by rw [← hw]; sl_simp; exact e9)
    (by rw [← hw]; sl_simp; rw [hc1 18 (by decide), ← hu]; sl_simp; exact h18)
    (by rw [← hw]; sl_simp) (by rw [← hw]; sl_simp) ⟨hc.2.1, hc.2.2⟩ $$ Hc K Hs HW S18 S9 S8 S1 HV HN [HC] HB
  iapply ptsN_cong rfl ?_ $$ HC
  rw [h15, cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp; try omega

set_option maxHeartbeats 16000000 in
/-- `add_patch(&v, &n, &cap, at)`. -/
theorem add_patch_spec (x f : Nat → BitVec 64) {pm : Perm} {ps : List (BitVec 32)} (Φ : Byte → IP)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 192 ≤ (x 2).toNat)
    (hal : (x 10).toNat % 8 = 0) (h11 : x 11 = x 10 + 8#64) (h12 : x 12 = x 10 + 12#64)
    (hn : ps.length < 2 ^ 28) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗ plAt (x 10) ps -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗
        plAt (x 10) (ps ++ [(x 13).setWidth 32]) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&add_patch#64, x, f⟩) {{ Φ }} := by
  iintro #HR #HΦ Hsl HW HP K
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨%p, %cap, %hc, HV, HN, HC, HB⟩ := plAt_eq.1 $$ HP
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).1 $$ Hsl
  ihave ⟨⟨%a0, S18⟩, ⟨%a1, S9⟩, ⟨%a2, S8⟩, ⟨%a3, S1⟩⟩ := ti_unframe (x 2) $$ Hf
  sl_step Hc with HN
  all_goals try (rw [h11]; bv_omega)
  sl_step Hc with HC
  all_goals try (rw [h12]; bv_omega)
  sl_step Hc
  sl_step Hc with S8
  all_goals try bv_omega
  sl_step Hc with S9
  all_goals try bv_omega
  sl_step Hc with S18
  all_goals try bv_omega
  sl_step Hc with S1
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with HV
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  have hl : (BitVec.ofNat 32 ps.length).signExtend 64 = BitVec.ofNat 64 ps.length := cs_sext_ofNat (by omega)
  have hcp : (BitVec.ofNat 32 cap).signExtend 64 = BitVec.ofNat 64 cap := cs_sext_ofNat (by omega)
  have yA : ∀ y : Nat → BitVec 64, y = x → Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) :=
    fun y h => h ▸ fun _ _ => rfl
  sl_cases e0
  · have hlc : ps.length = cap := by
      rw [hl, hcp] at e0; have := congrArg BitVec.toNat e0; simp at this; omega
    sl_step Hc
    sl_cases e1
    · sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs y hy
      iapply ap_grow (y := y) (f := f) (Φ := Φ) (pm := pm) (ps := ps) (p := p) (cap := cap) (c' := 2 * cap) hx0 hgp hsp hsl hal h11 h12 (by rw [← hy]; eclobu yA x rfl)
        (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp)
        (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp)
        (by rw [← hy]; sl_simp; rw [hl, ap_lo _, hlc, ap_dbl])
        (by rw [← hy]; sl_simp; rw [hl, ap_lo _, hlc, ap_dbl, cs_sext_ofNat (by omega)]
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega)
        ⟨hlc, by rw [hl] at e1; have : ps.length ≠ 0 := fun h => e1 (by rw [h]; rfl)
                 omega, by omega⟩
        $$ HR HΦ K Hs HW S18 S9 S8 S1 HV HN HC HB
    · sl_step Hc
      sl_step Hc
      sl_regs y hy
      iapply ap_grow (y := y) (f := f) (Φ := Φ) (pm := pm) (ps := ps) (p := p) (cap := cap) (c' := 8) hx0 hgp hsp hsl hal h11 h12 (by rw [← hy]; eclobu yA x rfl)
        (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp)
        (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp)
        (by rw [← hy]; sl_simp; try rfl) (by rw [← hy]; sl_simp; try rfl)
        ⟨hlc, by rw [hl] at e1; have := congrArg BitVec.toNat (Classical.not_not.1 e1); simp at this; omega,
         by omega⟩
        $$ HR HΦ K Hs HW S18 S9 S8 S1 HV HN HC HB
  · have hlc : ps.length < cap := by
      rcases Nat.lt_or_ge ps.length cap with h | h
      · exact h
      · exact absurd (by rw [show cap = ps.length by omega]) e0
    sl_regs y hy
    iapply ap_tail (x := x) (y := y) (f := f) (Φ := Φ) (ps := ps) (p := p) (cap := cap) hsp hsl hal h11 h12 (by rw [← hy]; eclobu yA x rfl)
      (by rw [← hy]; sl_simp; bv_omega) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp)
      (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) (by rw [← hy]; sl_simp) ⟨hlc, hc.2⟩
      $$ Hc K Hs HW S18 S9 S8 S1 HV HN HC HB

end JuicySteak.Sep
