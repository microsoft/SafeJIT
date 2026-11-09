import JuicySteak.Sep.StrtodTail

/-! # `strtod` in separation logic: front end (whitespace, sign, `"Infinity"`, hex prefix,
decimal mantissa, exponent, trailing-zero strip) and the top-level spec. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

set_option linter.unusedSectionVars false

section sdp
variable {x f : Nat → BitVec 64} {dq : DFrac} {ps : Perm} {str : List Byte} {Φ : Byte → IP}

/-- The trailing-zero strip loop's invariant at `dbf0`: `a5 = dig + j`. -/
abbrev sdStL (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)
    (g : Nat → BitVec 64) (ds : List Byte) : IP :=
  iprop(∀ j y, ⌜S2 x y ∧ 2 ≤ j ∧ j ≤ 801 ∧ y 21 = sdDig ∧ y 15 = sdDig + BitVec.ofNat 64 j ∧
      y 9 + y 29 - y 18 = BitVec.ofNat 64 (j - 1)⌝ -∗
    sdM2 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x498#64, y, g⟩) {{ Φ }})

/-- What `d960` needs: phase-1 registers, `a1 = end`, `a3 = nd` digits collected. -/
abbrev sdE (x y : Nat → BitVec 64) (nd : Nat) (ds : List Byte) : Prop :=
  S1 x y ∧ y 11 = x 11 ∧ y 13 = BitVec.ofNat 64 nd ∧ nd ≤ 800 ∧ (nd ≠ 0 → ds.getD 0 0 ≠ 0)

/-- The exponent digit loop's invariant at `d928`: `a0` at index `j` (a digit). -/
abbrev sdExL (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)
    (g : Nat → BitVec 64) (ds : List Byte) (nd : Nat) : IP :=
  iprop(∀ j y, ⌜sdE x y nd ds ∧ j < str.length ∧ y 10 = x 10 + BitVec.ofNat 64 j ∧ y 17 = 9#64⌝ -∗
    sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x1d0#64, y, g⟩) {{ Φ }})

/-- The decimal mantissa loop's registers: `a5` at index `i`, `nd` digits stored. -/
abbrev sdD (x y : Nat → BitVec 64) (str : List Byte) (i nd : Nat) (ds : List Byte) : Prop :=
  sdE x y nd ds ∧ ds.length = 801 ∧ i ≤ str.length ∧ y 15 = x 10 + BitVec.ofNat 64 i ∧ y 28 = 46#64 ∧
    y 30 = 9#64 ∧ y 7 = 799#64 ∧ y 5 = sdDig ∧ y 10 = x 10

/-- The decimal mantissa loop's invariant at `d85c`. -/
abbrev sdDecL (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)
    (g : Nat → BitVec 64) : IP :=
  iprop(∀ i nd ds y, ⌜sdD x y str i nd ds⌝ -∗
    sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x104#64, y, g⟩) {{ Φ }})

/-- The `"Infinity"` comparison loop's invariant at `d7b0`, at byte `k`; `a5 = s + i`. -/
abbrev sdInfL (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)
    (g : Nat → BitVec 64) (ds : List Byte) (i : Nat) : IP :=
  iprop(∀ k y, ⌜S1 x y ∧ y 11 = x 11 ∧ k < 8 ∧ i + k ≤ str.length ∧ y 15 = x 10 + BitVec.ofNat 64 i ∧
      y 12 = x 10 + BitVec.ofNat 64 (i + k) ∧ y 14 = &"Infinity"#64 + BitVec.ofNat 64 k ∧ y 6 = &"Infinity"+0x8#64 ∧
      y 13 = BitVec.setWidth 64 ((str ++ [0]).getD i 0) ∧ y 10 = x 10⌝ -∗
    sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x58#64, y, g⟩) {{ Φ }})

/-- The whitespace loop's invariant at `d770`. -/
abbrev sdWsL (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)
    (g : Nat → BitVec 64) (ds : List Byte) : IP :=
  iprop(∀ i y, ⌜S1 x y ∧ y 11 = x 11 ∧ i ≤ str.length ∧ y 15 = x 10 + BitVec.ofNat 64 i ∧ y 12 = 32#64 ∧
      y 16 = 4#64 ∧ y 10 = x 10⌝ -∗
    sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x18#64, y, g⟩) {{ Φ }})

variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
include hx0 hgp hsp

set_option maxHeartbeats 4000000 in
/-- The trailing-zero strip loop at `dbf0`. -/
theorem sd_strip {g : Nat → BitVec 64} {ds : List Byte} (hg : FAgS f g) (hl : ds.length = 801)
    (hd0 : ds.getD 0 0 ≠ 0) : ⊢ textCode -∗ sdStL x f dq ps str Φ g ds := by
  iintro #Hc
  iloeb as IH
  iintro %j %y %⟨hy, hj2, hj, h21, h15, hs⟩ ⟨HF, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have ha : y 15 + 18446744073709551614#64 = sdDig + BitVec.ofNat 64 (j - 2) := by
    rw [h15]
    have : (BitVec.ofNat 64 j).toNat = j := by simp; omega
    have : (BitVec.ofNat 64 (j - 2)).toNat = j - 2 := by simp; omega
    bv_omega
  ihave ⟨Hb, Hw⟩ := bytesQ_read ds (j - 2) sdDig (by omega) $$ HD
  sl_step Hc with Hb
  ihave HD := Hw $$ Hb
  iterate 4 sl_step Hc
  sl_cases hb
  · have hj3 : j ≠ 2 := by
      rintro rfl
      apply hd0
      simp only [Nat.sub_self] at hb
      generalize ds.getD 0 0 = b at hb ⊢
      bv_decide
    have e1 : (BitVec.ofNat 64 j).toNat = j := by simp; omega
    have e2 : (BitVec.ofNat 64 (j - 1)).toNat = j - 1 := by simp; omega
    have e3 : (BitVec.ofNat 64 (j - 1 - 1)).toNat = j - 1 - 1 := by simp; omega
    iapply IH $$ %(j - 1) %_ [] [HF HS HE Herr HD HN HM K]
    · ipureintro
      refine ⟨by s3_same hy, by omega, by omega, by sl_simp; exact h21, ?_, ?_⟩
      · sl_simp; rw [h15]; bv_omega
      · sl_simp; bv_omega
    sdm_close
  iterate 3 sl_step Hc
  sl_regs z hz
  have h9 : z 9 = BitVec.ofNat 64 (j - 1) := by
    subst hz; sl_simp
    have hv : (BitVec.ofNat 64 (j - 1)).toNat = j - 1 := by simp; omega
    generalize BitVec.ofNat 64 (j - 1) = v at hs hv
    have h1 : v ≤ 800#64 := by bv_omega
    generalize y 9 = a, y 29 = b, y 18 = d at hs ⊢
    subst hs
    bv_decide
  have hz2 : S2 x z := by subst hz; s3_same hy
  have hz21 : z 21 = sdDig := by subst hz; sl_simp; exact h21
  iapply sd_main hx0 hgp hsp (hy := hz2) hg hl (k := j - 1) (by omega) (by omega) h9 hz21 $$
    Hc [HF HS HE Herr HD HN HM K]
  sdm_close

omit G hx0 hgp hsp in
theorem sd_sx_dec {nd : Nat} (h1 : nd ≠ 0) (h : nd ≤ 800) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 nd + 18446744073709551615#64)) =
      BitVec.ofNat 64 (nd - 1) := by
  have : (BitVec.ofNat 64 (nd - 1)).toNat = nd - 1 := by simp; omega
  have e : BitVec.ofNat 64 nd = BitVec.ofNat 64 (nd - 1) + 1#64 := by bv_omega
  rw [e]
  generalize BitVec.ofNat 64 (nd - 1) = v at this
  have : v ≤ 800#64 := by bv_omega
  bv_decide

omit G hx0 hgp hsp in
theorem sd_sx_inc {nd : Nat} (h : nd ≤ 800) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 nd + 1#64)) = BitVec.ofNat 64 (nd + 1) := by
  have hv : (BitVec.ofNat 64 nd).toNat = nd := by simp; omega
  have : (BitVec.ofNat 64 (nd + 1)).toNat = nd + 1 := by simp; omega
  have e : BitVec.ofNat 64 (nd + 1) = BitVec.ofNat 64 nd + 1#64 := by bv_omega
  rw [e]
  generalize BitVec.ofNat 64 nd = v at hv
  have : v ≤ 800#64 := by bv_omega
  bv_decide

set_option hygiene false in
/-- From phase 1 to phase 2 after straight-line code. -/
macro "s2_up" hy:ident : tactic => `(tactic|
  exact ⟨(($hy).1.mono (by decide)).trans (by unfold callerSaved; clobbers), by sl_simp; exact ($hy).2⟩)

set_option maxHeartbeats 4000000 in
/-- `d968`: no digits, or save `s5`, `s1`, `s2` and convert the `nd` collected digits. -/
theorem sd_d968 {y g : Nat → BitVec 64} {ds : List Byte} {nd : Nat} (hy : S1 x y) (hg : FAgS f g)
    (hl : ds.length = 801) (h13 : y 13 = BitVec.ofNat 64 nd) (hnd : nd ≤ 800) (hdig : nd ≠ 0 → ds.getD 0 0 ≠ 0) :
    ⊢ textCode -∗ sdM1 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x210#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy2 := hy.2
  have e21 : y 21 = x 21 := hy.1 21 (by decide)
  have e9 : y 9 = x 9 := hy.1 9 (by decide)
  have e18 : y 18 = x 18 := hy.1 18 (by decide)
  have hndv : (BitVec.ofNat 64 nd).toNat = nd := by simp; omega
  iintro #Hc ⟨⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
  sl_step Hc
  sl_cases hb
  · iterate 5 sl_step Hc
    iapply sd_md hx0 hgp hsp (hy := by s3_same hy) hg hl $$ Hc [Hl H0 H1 H2 H3 H4 H5 H6 H7 HS HE Herr HD HN HM K]
    isplitl [Hl H0 H1 H2 H3 H4 H5 H6 H7]; · sdf_close
    isplitl [HS HE Herr HD HN HM]; · sdo_close
    iexact K
  have hnd0 : nd ≠ 0 := fun h => hb (by rw [h13, h]; rfl)
  have hd0 := hdig hnd0
  icases H1 with ⟨%w1, H1⟩
  icases H5 with ⟨%w5, H5⟩
  icases H4 with ⟨%w4, H4⟩
  sl_step Hc with H1
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc; sl_step Hc
  sl_cases ht
  · -- strip trailing zeros
    iterate 4 sl_step Hc
    rw [h13, sd_sx_dec hnd0 hnd]
    ihave ⟨Hb, Hw⟩ := bytesQ_read ds (nd - 1) sdDig (by omega) $$ HD
    sl_step Hc with Hb
    ihave HD := Hw $$ Hb
    iterate 3 sl_step Hc
    sl_cases hz
    · sl_step Hc; sl_step Hc
      iapply sd_main hx0 hgp hsp (hy := by s2_up hy) hg hl (k := nd) (by omega) (by omega)
        (by sl_simp; try exact h13) (by sl_simp; try rfl) $$ Hc [Hl H0 H1 H2 H3 H4 H5 H6 H7 HS HE Herr HD HN HM K]
      isplitl [Hl H0 H1 H2 H3 H4 H5 H6 H7]; · rw [e21, e9, e18]; sdf_close
      isplitl [HS HE Herr HD HN HM]; · sdo_close
      iexact K
    have hnd2 : 2 ≤ nd := by
      refine Nat.lt_of_le_of_ne (by omega) fun h1 => hd0 ?_
      rw [show 0 = nd - 1 by omega]
      generalize ds.getD (nd - 1) 0 = b at hz ⊢
      bv_decide
    iapply sd_strip hx0 hgp hsp hg hl hd0 $$ Hc %nd %_ [] [Hl H0 H1 H2 H3 H4 H5 H6 H7 HS HE Herr HD HN HM K]
    · ipureintro
      refine ⟨by s2_up hy, hnd2, by omega, by sl_simp; try rfl, by sl_simp; rw [h13]; try rfl, ?_⟩
      sl_simp; bv_omega
    isplitl [Hl H0 H1 H2 H3 H4 H5 H6 H7]; · rw [e21, e9, e18]; sdf_close
    isplitl [HS HE Herr HD HN HM]; · sdo_close
    iexact K
  -- a sticky digit: `dig[nd] = 1`
  iterate 4 sl_step Hc
  rw [h13]
  ihave ⟨Hb, Hw⟩ := bytesQ_write ds nd sdDig (by omega) $$ HD
  sl_step Hc with Hb
  ihave HD := Hw $$ Hb
  sl_step Hc
  iapply sd_main hx0 hgp hsp (hy := by s2_up hy) hg (ds := ds.set nd 1#8) (by simp [hl]) (k := nd + 1) (by omega) (by omega)
    (by sl_simp; exact sd_sx_inc hnd) (by sl_simp; try rfl) $$ Hc [Hl H0 H1 H2 H3 H4 H5 H6 H7 HS HE Herr HD HN HM K]
  isplitl [Hl H0 H1 H2 H3 H4 H5 H6 H7]; · rw [e21, e9, e18]; sdf_close
  isplitl [HS HE Herr HD HN HM]; · sdo_close
  iexact K

set_option maxHeartbeats 4000000 in
/-- `d960`: store `*end`, then convert the `nd` collected digits. -/
theorem sd_d960 {y g : Nat → BitVec 64} {ds : List Byte} {nd i : Nat} (hg : FAgS f g)
    (hl : ds.length = 801) (he : sdE x y nd ds) (hi : i ≤ str.length) (h15 : y 15 = x 10 + BitVec.ofNat 64 i) :
    ⊢ textCode -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x208#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, h11, h13, hnd, hdig⟩ := he
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc ⟨HF, ⟨HS, HE, HO⟩, K⟩
  sl_step Hc
  sl_cases hz
  · iapply sd_d968 hx0 hgp hsp hy hg hl h13 hnd hdig $$ Hc [HF HS HO K]
    isplitl [HF]; · iexact HF
    isplitl [HS HO]; · isplitl [HS]; · iexact HS
                       isplitr; · ileft; ipureintro; rw [← h11]; simpa using hz
                       iexact HO
    iexact K
  icases HE with (%h0 | ⟨%hal8, %w8, HW⟩)
  · exact (hz (h11.trans h0)).elim
  sl_step Hc with HW
  iapply sd_d968 hx0 hgp hsp hy hg hl h13 hnd hdig $$ Hc [HF HS HW HO K]
  isplitl [HF]; · iexact HF
  isplitl [HS HW HO]
  · isplitl [HS]; · iexact HS
    isplitl [HW]
    · iright; isplitr; · ipureintro; exact hal8
      iexists i; isplitr; · ipureintro; exact hi
      end_val
    iexact HO
  iexact K

set_option hygiene false in
/-- `sdE` survives straight-line scratch code. -/
macro "sde_up" he:ident : tactic => `(tactic|
  exact ⟨⟨($he).1.1.trans (by unfold callerSaved; clobbers), by sl_simp; try exact ($he).1.2⟩,
    by sl_simp; try exact ($he).2.1, by sl_simp; try exact ($he).2.2.1, ($he).2.2.2.1, ($he).2.2.2.2⟩)

set_option hygiene false in
macro "sdm1_close" : tactic => `(tactic| (
  isplitl [HF]; · iexact HF
  isplitl [HS HE HO]; · isplitl [HS]; · iexact HS
                        isplitl [HE]; · iexact HE
                        iexact HO
  iexact K))

set_option maxHeartbeats 4000000 in
/-- `d940`: load the next exponent character; loop on a digit. -/
theorem sd_e940 {g : Nat → BitVec 64} {ds : List Byte} {nd : Nat} (hr : ps.r = true) (hg : FAgS f g) (hl : ds.length = 801) :
    ⊢ textCode -∗ □ sdExL x f dq ps str Φ g ds nd -∗
      ∀ j y, ⌜sdE x y nd ds ∧ j < str.length ∧ y 10 = x 10 + BitVec.ofNat 64 (j + 1) ∧ y 17 = 9#64⌝ -∗
        sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x1e8#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #IH %j %y %⟨he, hj, h10, h17⟩ ⟨HF, ⟨HS, HE, HO⟩, K⟩
  have hy0 : y 0 = 0 := (he.1.1 0 (by decide)).trans hx0
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) (j + 1) (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  iterate 3 sl_step Hc
  sl_cases hb
  · have hj1 : j + 1 < str.length := by
      refine Nat.lt_of_le_of_ne hj fun h => hb ?_
      rw [h, cstr_getD_len, h17]; decide
    iapply IH $$ %(j + 1) %_ [] [HF HS HE HO K]
    · ipureintro
      refine ⟨by sde_up he, hj1, by sl_simp; try exact h10, by sl_simp; try exact h17⟩
    sdm1_close
  sl_step Hc
  sl_cases ht
  · iterate 2 sl_step Hc
    iapply sd_d960 hx0 hgp hsp hg hl (by sde_up he) (str := str) (i := j + 1) (by omega) (by sl_simp; try exact h10)
      $$ Hc [HF HS HE HO K]
    sdm1_close
  iterate 3 sl_step Hc
  iapply sd_d960 hx0 hgp hsp hg hl (by sde_up he) (str := str) (i := j + 1) (by omega) (by sl_simp; try exact h10)
    $$ Hc [HF HS HE HO K]
  sdm1_close

set_option maxHeartbeats 4000000 in
/-- The exponent digit loop at `d928`. -/
theorem sd_exp_loop {g : Nat → BitVec 64} {ds : List Byte} {nd : Nat} (hr : ps.r = true) (hg : FAgS f g)
    (hl : ds.length = 801) : ⊢ textCode -∗ sdExL x f dq ps str Φ g ds nd := by
  iintro #Hc
  iloeb as IH
  iintro %j %y %⟨he, hj, h10, h17⟩ HM
  have hy0 : y 0 = 0 := (he.1.1 0 (by decide)).trans hx0
  iterate 5 sl_step Hc
  sl_cases hb
  · iapply sd_e940 hx0 hgp hsp hr hg hl $$ Hc IH %j %_ [] HM
    ipureintro
    refine ⟨by sde_up he, hj, by sl_simp; rw [h10]; bv_omega, by sl_simp; try exact h17⟩
  sl_step Hc
  iapply sd_e940 hx0 hgp hsp hr hg hl $$ Hc IH %j %_ [] HM
  ipureintro
  refine ⟨by sde_up he, hj, by sl_simp; rw [h10]; bv_omega, by sl_simp; try exact h17⟩

set_option maxHeartbeats 4000000 in
/-- `d908`: the first exponent digit `a4 = s[j]`, `a0 = s + j`. -/
theorem sd_exp_first {y g : Nat → BitVec 64} {ds : List Byte} {nd j i : Nat} (hr : ps.r = true) (hg : FAgS f g)
    (hl : ds.length = 801) (he : sdE x y nd ds) (hj : j ≤ str.length) (h10 : y 10 = x 10 + BitVec.ofNat 64 j)
    (h14 : y 14 = BitVec.setWidth 64 ((str ++ [0]).getD j 0)) (hi : i ≤ str.length)
    (h15 : y 15 = x 10 + BitVec.ofNat 64 i) :
    ⊢ textCode -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x1b0#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (he.1.1 0 (by decide)).trans hx0
  iintro #Hc HM
  iterate 4 sl_step Hc
  sl_cases hb
  · iapply sd_d960 hx0 hgp hsp hg hl (by sde_up he) hi (by sl_simp; try exact h15) $$ Hc HM
  have hj1 : j < str.length := by
    refine Nat.lt_of_le_of_ne hj fun h => hb ?_
    rw [h14, h, cstr_getD_len]; decide
  iterate 4 sl_step Hc
  iapply sd_exp_loop hx0 hgp hsp hr hg hl $$ Hc %j %_ [] HM
  ipureintro
  refine ⟨by sde_up he, hj1, by sl_simp; try exact h10, by sl_simp; try rfl⟩

set_option maxHeartbeats 4000000 in
/-- `d8e0`: a non-digit `a2 = s[i]` ends the mantissa; parse an exponent if any. -/
theorem sd_exp {y g : Nat → BitVec 64} {ds : List Byte} {nd i : Nat} (hr : ps.r = true) (hg : FAgS f g)
    (hl : ds.length = 801) (he : sdE x y nd ds) (hi : i ≤ str.length) (h15 : y 15 = x 10 + BitVec.ofNat 64 i)
    (h12 : y 12 = BitVec.setWidth 64 ((str ++ [0]).getD i 0)) (h10 : y 10 = x 10) :
    ⊢ textCode -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x188#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (he.1.1 0 (by decide)).trans hx0
  iintro #Hc HM
  sl_step Hc
  sl_cases ht
  · iapply sd_none hx0 hgp hsp (hy := he.1) hg hl he.2.1 h10 $$ Hc HM
  iterate 3 sl_step Hc
  sl_cases hb
  · iapply sd_d960 hx0 hgp hsp hg hl (by sde_up he) hi (by sl_simp; try exact h15) $$ Hc HM
  have hi1 : i < str.length := by
    refine Nat.lt_of_le_of_ne hi fun h => hb ?_
    rw [h12, h, cstr_getD_len]; decide
  icases HM with ⟨HF, ⟨HS, HE, HO⟩, K⟩
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) (i + 1) (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  iterate 3 sl_step Hc
  sl_cases hs
  · have hi2 : i + 1 < str.length := by
      refine Nat.lt_of_le_of_ne hi1 fun h => ?_
      rw [h, cstr_getD_len] at hs; exact absurd hs (by decide)
    iterate 2 sl_step Hc
    ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) (i + 2) (x 10) (by simp; omega) $$ HS
    sl_step Hc with Hb
    ihave HS := Hw $$ Hb
    iterate 2 sl_step Hc
    iapply sd_exp_first hx0 hgp hsp hr hg hl (str := str) (j := i + 2) (by sde_up he) (by omega) (by sl_simp; rw [h15]; bv_omega)
      (by sl_simp; try rfl) hi (by sl_simp; try exact h15) $$ Hc [HF HS HE HO K]
    sdm1_close
  iterate 2 sl_step Hc
  iapply sd_exp_first hx0 hgp hsp hr hg hl (str := str) (j := i + 1) (by sde_up he) (by omega) (by sl_simp; rw [h15]; bv_omega)
    (by sl_simp; try rfl) hi (by sl_simp; try exact h15) $$ Hc [HF HS HE HO K]
  sdm1_close

set_option hygiene false in
/-- Re-establish `sdD` after scratch code: try the obvious closers on each field. -/
macro "sdd_up" hy:ident : tactic => `(tactic| (
  refine ⟨⟨⟨($hy).1.trans (by unfold callerSaved; clobbers), ?_⟩, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try sl_simp) <;> first | assumption | exact ($hy).2 | omega | (rw [h15]; bv_omega) | rfl | (rw [h13]; exact sd_sx_inc hnd) | (simp; done) | skip))

set_option maxHeartbeats 4000000 in
/-- `d864`: a `.` at index `i`. -/
theorem sd_dot {g : Nat → BitVec 64} (hg : FAgS f g) :
    ⊢ textCode -∗ □ sdDecL x f dq ps str Φ g -∗ ∀ i nd ds y, ⌜sdD x y str i nd ds ∧ i < str.length⌝ -∗
      sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x10c#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #IH %i %nd %ds %y %⟨⟨⟨hy, h11, h13, hnd, hdig⟩, hl, hi, h15, h28, h30, h7, h5, h10⟩, hlt⟩ HM
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  sl_step Hc
  sl_cases ha
  · iterate 3 sl_step Hc
    iapply IH $$ %(i + 1) %nd %ds %_ [] HM
    ipureintro
    sdd_up hy
  sl_step Hc
  sl_cases ht
  · iapply sd_d960 hx0 hgp hsp hg hl ⟨hy, h11, h13, hnd, hdig⟩ (by omega) (by sl_simp; try exact h15) $$ Hc HM
  iapply sd_none hx0 hgp hsp (hy := hy) hg hl h11 (by sl_simp; try exact h10) $$ Hc HM

set_option maxHeartbeats 8000000 in
/-- `d838`: the byte `a2 = s[i]` (not `.`) in the mantissa. -/
theorem sd_body {g : Nat → BitVec 64} (hr : ps.r = true) (hg : FAgS f g) :
    ⊢ textCode -∗ □ sdDecL x f dq ps str Φ g -∗ ∀ i nd ds y,
      ⌜sdD x y str i nd ds ∧ y 12 = BitVec.setWidth 64 ((str ++ [0]).getD i 0)⌝ -∗
      sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0xe0#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #IH %i %nd %ds %y %⟨⟨⟨hy, h11, h13, hnd, hdig⟩, hl, hi, h15, h28, h30, h7, h5, h10⟩, h12⟩ HM
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have he : sdE x y nd ds := ⟨hy, h11, h13, hnd, hdig⟩
  iterate 3 sl_step Hc
  sl_cases hb
  · iapply sd_exp hx0 hgp hsp hr hg hl (by sde_up he) hi (by sl_simp; try exact h15) (by sl_simp; try exact h12)
      (by sl_simp; try exact h10) $$ Hc HM
  have hlt : i < str.length := by
    refine Nat.lt_of_le_of_ne hi fun h => hb ?_
    rw [h12, h, cstr_getD_len, h30]; decide
  iterate 2 sl_step Hc
  sl_cases hz
  · sl_step Hc
    sl_cases hov
    · sl_run Hc Hv Hhi to &strtod+0x104
      all_goals
        iapply IH $$ %(i + 1) %nd %ds %_ [] HM
        ipureintro
        sdd_up hy
    have hnd9 : nd ≤ 799 := by
      rcases Nat.lt_or_ge nd 800 with h | h
      · omega
      exfalso; apply hov; rw [h7, h13, show nd = 800 by omega]; decide
    sl_step Hc
    rw [h5, h13]
    icases HM with ⟨HF, ⟨HS, HE, Herr, HD, HN, HM⟩, K⟩
    ihave ⟨Hb, Hw⟩ := bytesQ_write ds nd sdDig (by omega) $$ HD
    sl_step Hc with Hb
    ihave HD := Hw $$ Hb
    have hv0 : nd = 0 → BitVec.extractLsb' 0 8
        (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 12 + 18446744073709551568#64))) ≠ 0 := by
      intro h0
      rw [h13, h0] at hz; rw [h30] at hb
      generalize y 12 = w at hz hb ⊢
      bv_decide
    generalize BitVec.extractLsb' 0 8
      (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 12 + 18446744073709551568#64))) = v at hv0 ⊢
    have hdig' : nd + 1 ≠ 0 → (ds.set nd v).getD 0 0 ≠ 0 := by
      intro _
      rcases Nat.eq_zero_or_pos nd with h0 | h0
      · subst h0; simpa [List.getD_eq_getElem?_getD, hl] using hv0 rfl
      · have := hdig (by omega)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_set] at this ⊢
        rwa [if_neg (by omega)]
    sl_run Hc Hv Hhi to &strtod+0x104
    all_goals
      iapply IH $$ %(i + 1) %(nd + 1) %(ds.set nd v) %_ [] [HF HS HE Herr HD HN HM K]
      · ipureintro
        sdd_up hy
        simp [hl]
      isplitl [HF]; · iexact HF
      isplitl [HS HE Herr HD HN HM]; · sdo_close
      iexact K
  sl_run Hc Hv Hhi to &strtod+0x104
  all_goals
    iapply IH $$ %(i + 1) %0 %ds %_ [] HM
    ipureintro
    sdd_up hy

set_option maxHeartbeats 4000000 in
/-- The decimal mantissa loop head `d85c`. -/
theorem sd_dec_loop {g : Nat → BitVec 64} (hr : ps.r = true) (hg : FAgS f g) :
    ⊢ textCode -∗ sdDecL x f dq ps str Φ g := by
  iintro #Hc
  iloeb as IH
  iintro %i %nd %ds %y %hD ⟨HF, ⟨HS, HE, HO⟩, K⟩
  obtain ⟨⟨hy, h11, h13, hnd, hdig⟩, hl, hi, h15, h28, h30, h7, h5, h10⟩ := hD
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) i (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  sl_step Hc
  sl_cases hb
  · iapply sd_body hx0 hgp hsp hr hg $$ Hc IH %i %nd %ds %_ [] [HF HS HE HO K]
    · ipureintro
      refine ⟨by sdd_up hy, by sl_simp; try rfl⟩
    sdm1_close
  have hlt : i < str.length := by
    refine Nat.lt_of_le_of_ne hi fun h => ?_
    rw [h, cstr_getD_len, h28] at hb; exact absurd hb (by decide)
  iapply sd_dot hx0 hgp hsp hg $$ Hc IH %i %nd %ds %_ [] [HF HS HE HO K]
  · ipureintro
    exact ⟨by sdd_up hy, hlt⟩
  sdm1_close

theorem sd_dec_loop_p {g : Nat → BitVec 64} (hr : ps.r = true) (hg : FAgS f g) :
    ⊢ textCode -∗ □ sdDecL x f dq ps str Φ g := by
  iintro #Hc
  imodintro
  iapply sd_dec_loop hx0 hgp hsp hr hg $$ Hc

set_option maxHeartbeats 4000000 in
/-- `d808`: start of the decimal mantissa, `a5` at index `i`. -/
theorem sd_d808 {y g : Nat → BitVec 64} {ds : List Byte} {i : Nat} (hr : ps.r = true) (hg : FAgS f g)
    (hl : ds.length = 801) (hy : S1 x y) (h11 : y 11 = x 11) (hi : i ≤ str.length)
    (h15 : y 15 = x 10 + BitVec.ofNat 64 i) (h10 : y 10 = x 10) :
    ⊢ textCode -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0xb0#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hnd : (0 : Nat) ≤ 800 := by omega
  have hdig : (0 : Nat) ≠ 0 → ds.getD 0 0 ≠ 0 := fun h => absurd rfl h
  have h13 : (0#64 : BitVec 64) = BitVec.ofNat 64 0 := rfl
  iintro #Hc ⟨HF, ⟨HS, HE, HO⟩, K⟩
  ihave IH := sd_dec_loop_p hx0 hgp hsp (str := str) (Φ := Φ) hr hg $$ Hc
  icases IH with #IH
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) i (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  iterate 11 sl_step Hc
  sl_cases hb
  · have hlt : i < str.length := by
      refine Nat.lt_of_le_of_ne hi fun h => ?_
      rw [h, cstr_getD_len] at hb; exact absurd hb (by decide)
    iapply sd_dot hx0 hgp hsp hg $$ Hc IH %i %0 %ds %_ [] [HF HS HE HO K]
    · ipureintro
      exact ⟨by sdd_up hy, hlt⟩
    sdm1_close
  iapply sd_body hx0 hgp hsp hr hg $$ Hc IH %i %0 %ds %_ [] [HF HS HE HO K]
  · ipureintro
    refine ⟨by sdd_up hy, by sl_simp; try rfl⟩
  sdm1_close

set_option hygiene false in
macro "s1_up" hy:ident : tactic => `(tactic|
  exact ⟨($hy).1.trans (by unfold callerSaved; clobbers), by sl_simp; try exact ($hy).2⟩)

set_option maxHeartbeats 4000000 in
/-- `d7c8`: `"Infinity"` matched. -/
theorem sd_d7c8 {y g : Nat → BitVec 64} {ds : List Byte} {i : Nat} (hg : FAgS f g) (hl : ds.length = 801)
    (hy : S1 x y) (h11 : y 11 = x 11) (hi : i + 8 ≤ str.length) (h15 : y 15 = x 10 + BitVec.ofNat 64 i) :
    ⊢ textCode -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x70#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc ⟨HF, ⟨HS, HE, HO⟩, K⟩
  sl_step Hc
  sl_cases hz
  · iterate 5 sl_step Hc
    iapply sd_md hx0 hgp hsp (hy := by s1_up hy) hg hl $$ Hc [HF HS HO K]
    isplitl [HF]; · iexact HF
    isplitl [HS HO]; · isplitl [HS]; · iexact HS
                       isplitr; · ileft; ipureintro; rw [← h11]; simpa using hz
                       iexact HO
    iexact K
  icases HE with (%h0 | ⟨%hal8, %w8, HW⟩)
  · exact (hz (h11.trans h0)).elim
  sl_step Hc
  sl_step Hc with HW
  iterate 5 sl_step Hc
  iapply sd_md hx0 hgp hsp (hy := by s1_up hy) hg hl $$ Hc [HF HS HW HO K]
  isplitl [HF]; · iexact HF
  isplitl [HS HW HO]
  · isplitl [HS]; · iexact HS
    isplitl [HW]
    · iright; isplitr; · ipureintro; exact hal8
      iexists i + 8; isplitr; · ipureintro; exact hi
      end_val
    iexact HO
  iexact K

set_option maxHeartbeats 4000000 in
/-- `db0c`: `s[i] = '0'`; check for a hex prefix. -/
theorem sd_db0c {y g : Nat → BitVec 64} {ds : List Byte} {i : Nat} (hr : ps.r = true) (hg : FAgS f g)
    (hl : ds.length = 801) (hy : S1 x y) (h11 : y 11 = x 11) (hlt : i < str.length)
    (h15 : y 15 = x 10 + BitVec.ofNat 64 i) (h10 : y 10 = x 10) :
    ⊢ textCode -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x3b4#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc ⟨HF, ⟨HS, HE, HO⟩, K⟩
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) (i + 1) (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  iterate 3 sl_step Hc
  sl_cases hb
  · iapply sd_d808 hx0 hgp hsp (str := str) (dq := dq) hr hg hl (i := i) (by s1_up hy) (by sl_simp; try exact h11) (by omega)
      (by sl_simp; try exact h15) (by sl_simp; try exact h10) $$ Hc [HF HS HE HO K]
    sdm1_close
  have hi1 : i + 1 < str.length := by
    refine Nat.lt_of_le_of_ne hlt fun h => hb ?_
    rw [h, cstr_getD_len]; decide
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) (i + 2) (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  iterate 4 sl_step Hc
  sl_cases hc
  · iapply sd_d808 hx0 hgp hsp (str := str) (dq := dq) hr hg hl (i := i) (by s1_up hy) (by sl_simp; try exact h11) (by omega)
      (by sl_simp; try exact h15) (by sl_simp; try exact h10) $$ Hc [HF HS HE HO K]
    sdm1_close
  iterate 8 sl_step Hc
  sl_cases hd
  · iapply sd_d808 hx0 hgp hsp (str := str) (dq := dq) hr hg hl (i := i) (by s1_up hy) (by sl_simp; try exact h11) (by omega)
      (by sl_simp; try exact h15) (by sl_simp; try exact h10) $$ Hc [HF HS HE HO K]
    sdm1_close
  iterate 6 sl_step Hc
  iapply sd_hex_loop hx0 hgp hsp (str := str) (dq := dq) hr hg hl $$ Hc %(i + 2) %_ [] [HF HS HE HO K]
  · ipureintro
    refine ⟨by s1_up hy, by omega, by sl_simp; rw [h15]; bv_omega, by sl_simp; try exact h11, by sl_simp; try rfl⟩
  sdm1_close

set_option maxHeartbeats 4000000 in
/-- `d800`: not `"Infinity"`; `a3 = s[i]`. -/
theorem sd_d800 {y g : Nat → BitVec 64} {ds : List Byte} {i : Nat} (hr : ps.r = true) (hg : FAgS f g)
    (hl : ds.length = 801) (hy : S1 x y) (h11 : y 11 = x 11) (hi : i ≤ str.length)
    (h15 : y 15 = x 10 + BitVec.ofNat 64 i) (h13 : y 13 = BitVec.setWidth 64 ((str ++ [0]).getD i 0))
    (h10 : y 10 = x 10) :
    ⊢ textCode -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0xa8#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc HM
  iterate 2 sl_step Hc
  sl_cases hb
  · have hlt : i < str.length := by
      refine Nat.lt_of_le_of_ne hi fun h => ?_
      rw [h13, h, cstr_getD_len] at hb; exact absurd hb (by decide)
    iapply sd_db0c hx0 hgp hsp (str := str) (dq := dq) hr hg hl (by s1_up hy) (by sl_simp; try exact h11) hlt
      (by sl_simp; try exact h15) (by sl_simp; try exact h10) $$ Hc HM
  iapply sd_d808 hx0 hgp hsp (str := str) (dq := dq) hr hg hl (by s1_up hy) (by sl_simp; try exact h11) hi
    (by sl_simp; try exact h15) (by sl_simp; try exact h10) $$ Hc HM

omit G hx0 hgp hsp in
theorem sd_inf_nz : ∀ k < 8, ([73, 110, 102, 105, 110, 105, 116, 121] : List Byte).getD k 0 ≠ 0 := by decide

set_option maxHeartbeats 4000000 in
/-- The `"Infinity"` comparison loop at `d7b0`. -/
theorem sd_inf {g : Nat → BitVec 64} {ds : List Byte} {i : Nat} {pm : Perm} (hr : ps.r = true)
    (hpm : pm.r = true) (hg : FAgS f g) (hl : ds.length = 801) :
    ⊢ textCode -∗ □ sdRo pm -∗ sdInfL x f dq ps str Φ g ds i := by
  iintro #Hc #HR
  iloeb as IH
  iintro %k %y %⟨hy, h11, hk, hik, h15, h12, h14, h6, h13, h10⟩ ⟨HF, ⟨HS, HE, HO⟩, K⟩
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) (i + k) (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  ihave ⟨Hl, -⟩ := bytesQ_read [73, 110, 102, 105, 110, 105, 116, 121] k &"Infinity"#64 (by simp; omega) $$ HR
  sl_step Hc with Hl
  iterate 3 sl_step Hc
  sl_cases hb
  · iapply sd_d800 hx0 hgp hsp (str := str) (dq := dq) hr hg hl (i := i) (by s1_up hy) (by sl_simp; try exact h11)
      (by omega) (by sl_simp; try exact h15) (by sl_simp; try exact h13) (by sl_simp; try exact h10) $$ Hc [HF HS HE HO K]
    sdm1_close
  have hlt : i + k < str.length := by
    refine Nat.lt_of_le_of_ne hik fun h => sd_inf_nz k hk ?_
    rw [h, cstr_getD_len] at hb
    generalize ([73, 110, 102, 105, 110, 105, 116, 121] : List Byte).getD k 0 = u at hb ⊢
    bv_decide
  sl_step Hc
  sl_cases hc
  · have hk' : k + 1 < 8 := by
      rcases Nat.lt_or_ge (k + 1) 8 with h | h
      · exact h
      exfalso; apply hc; rw [h6, h14, show k = 7 by omega]; decide
    iapply IH $$ %(k + 1) %_ [] [HF HS HE HO K]
    · ipureintro
      refine ⟨by s1_up hy, by sl_simp; try exact h11, hk', by omega, by sl_simp; try exact h15,
        by sl_simp; rw [h12]; bv_omega, by sl_simp; rw [h14]; bv_omega, by sl_simp; try exact h6,
        by sl_simp; try exact h13, by sl_simp; try exact h10⟩
    sdm1_close
  have hk7 : k = 7 := by
    rcases Nat.lt_or_ge k 7 with h | h
    · exfalso; apply hc; rw [h6, h14]
      have : BitVec.ofNat 64 k < 7 := by bv_omega
      generalize BitVec.ofNat 64 k = u at this ⊢
      bv_decide
    · omega
  subst hk7
  iapply sd_d7c8 hx0 hgp hsp hg hl (by s1_up hy) (by sl_simp; try exact h11) (str := str) (i := i) (by omega)
    (by sl_simp; try exact h15) $$ Hc [HF HS HE HO K]
  sdm1_close

set_option maxHeartbeats 4000000 in
/-- `d7a0`: compare against `"Infinity"`, `a5 = s + i`, `a3 = s[i]`. -/
theorem sd_d7a0 {y g : Nat → BitVec 64} {ds : List Byte} {i : Nat} {pm : Perm} (hr : ps.r = true)
    (hpm : pm.r = true) (hg : FAgS f g) (hl : ds.length = 801) (hy : S1 x y) (h11 : y 11 = x 11)
    (hi : i ≤ str.length) (h15 : y 15 = x 10 + BitVec.ofNat 64 i)
    (h13 : y 13 = BitVec.setWidth 64 ((str ++ [0]).getD i 0)) (h10 : y 10 = x 10) :
    ⊢ textCode -∗ □ sdRo pm -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x48#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #HR HM
  iterate 4 sl_step Hc
  iapply sd_inf hx0 hgp hsp (str := str) (dq := dq) (i := i) hr hpm hg hl $$ Hc HR %0 %_ [] HM
  ipureintro
  refine ⟨by s1_up hy, by sl_simp; try exact h11, by omega, by omega, by sl_simp; try exact h15,
    by sl_simp; try exact h15, by sl_simp; try rfl, by sl_simp; try rfl, by sl_simp; try exact h13, by sl_simp; try exact h10⟩

set_option maxHeartbeats 4000000 in
/-- `d780`: an optional sign, `a3 = s[i]`. -/
theorem sd_d780 {y g : Nat → BitVec 64} {ds : List Byte} {i : Nat} {pm : Perm} (hr : ps.r = true)
    (hpm : pm.r = true) (hg : FAgS f g) (hl : ds.length = 801) (hy : S1 x y) (h11 : y 11 = x 11)
    (hi : i ≤ str.length) (h15 : y 15 = x 10 + BitVec.ofNat 64 i)
    (h13 : y 13 = BitVec.setWidth 64 ((str ++ [0]).getD i 0)) (h10 : y 10 = x 10) :
    ⊢ textCode -∗ □ sdRo pm -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x28#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #Hc #HR ⟨HF, ⟨HS, HE, HO⟩, K⟩
  iterate 4 sl_step Hc
  sl_cases hb
  · iapply sd_d7a0 hx0 hgp hsp (str := str) (dq := dq) hr hpm hg hl (by s1_up hy) (by sl_simp; try exact h11) hi
      (by sl_simp; try exact h15) (by sl_simp; try exact h13) (by sl_simp; try exact h10) $$ Hc HR [HF HS HE HO K]
    sdm1_close
  have hlt : i < str.length := by
    refine Nat.lt_of_le_of_ne hi fun h => hb ?_
    rw [h13, h, cstr_getD_len]; decide
  iterate 3 sl_step Hc
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) (i + 1) (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  iapply sd_d7a0 hx0 hgp hsp (str := str) (dq := dq) (i := i + 1) hr hpm hg hl (by s1_up hy)
    (by sl_simp; try exact h11) hlt (by sl_simp; rw [h15]; bv_omega) (by sl_simp; try rfl) (by sl_simp; try exact h10) $$ Hc HR [HF HS HE HO K]
  sdm1_close

set_option maxHeartbeats 4000000 in
/-- The whitespace loop at `d770`. -/
theorem sd_ws {g : Nat → BitVec 64} {ds : List Byte} {pm : Perm} (hr : ps.r = true) (hpm : pm.r = true)
    (hg : FAgS f g) (hl : ds.length = 801) :
    ⊢ textCode -∗ □ sdRo pm -∗ sdWsL x f dq ps str Φ g ds := by
  iintro #Hc #HR
  iloeb as IH
  iintro %i %y %⟨hy, h11, hi, h15, h12, h16, h10⟩ ⟨HF, ⟨HS, HE, HO⟩, K⟩
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  ihave ⟨Hb, Hw⟩ := bytesQ_read (str ++ [0]) i (x 10) (by simp; omega) $$ HS
  sl_step Hc with Hb
  ihave HS := Hw $$ Hb
  iterate 2 sl_step Hc
  sl_cases hb
  · have hlt : i < str.length := by
      refine Nat.lt_of_le_of_ne hi fun h => ?_
      rw [h, cstr_getD_len, h12] at hb; exact absurd hb (by decide)
    iterate 2 sl_step Hc
    iapply IH $$ %(i + 1) %_ [] [HF HS HE HO K]
    · ipureintro
      refine ⟨by s1_up hy, by sl_simp; try exact h11, hlt, by sl_simp; rw [h15]; bv_omega,
        by sl_simp; try exact h12, by sl_simp; try exact h16, by sl_simp; try exact h10⟩
    sdm1_close
  sl_step Hc
  sl_cases hc
  · have hlt : i < str.length := by
      refine Nat.lt_of_le_of_ne hi fun h => ?_
      rw [h, cstr_getD_len, h16] at hc; exact absurd hc (by decide)
    iterate 2 sl_step Hc
    iapply IH $$ %(i + 1) %_ [] [HF HS HE HO K]
    · ipureintro
      refine ⟨by s1_up hy, by sl_simp; try exact h11, hlt, by sl_simp; rw [h15]; bv_omega,
        by sl_simp; try exact h12, by sl_simp; try exact h16, by sl_simp; try exact h10⟩
    sdm1_close
  iapply sd_d780 hx0 hgp hsp (str := str) (dq := dq) (i := i) hr hpm hg hl (by s1_up hy)
    (by sl_simp; try exact h11) hi (by sl_simp; try exact h15) (by sl_simp; try rfl) (by sl_simp; try exact h10)
    $$ Hc HR [HF HS HE HO K]
  sdm1_close

set_option maxHeartbeats 4000000 in
/-- `strtod(s, end)` (`4000d758`) is safe: it only touches its footprint and returns to its caller. -/
theorem strtod_spec {ds : List Byte} {pm : Perm} (hr : ps.r = true) (hpm : pm.r = true)
    (hl : ds.length = 801) :
    ⊢ textCode -∗ □ sdRo pm -∗ slots (x 2 - 112) 14 -∗ sdOutW x dq ps str ds -∗ sdK x f dq ps str Φ -∗
      WP (AExpr.run ⟨&strtod#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR Hs HO K
  ihave ⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩ := sd_open x $$ Hs
  icases H7 with ⟨%w7, H7⟩
  icases H3 with ⟨%w3, H3⟩
  sl_step Hc
  sl_step Hc with H7
  sl_step Hc with H3
  iterate 3 sl_step Hc
  iapply sd_ws hx0 hgp hsp (str := str) (dq := dq) hr hpm (fun _ _ _ _ => rfl) hl $$ Hc HR %0 %_ []
    [Hl H0 H1 H2 H3 H4 H5 H6 H7 HO K]
  · ipureintro
    refine ⟨⟨by unfold callerSaved; clobbers, ?_⟩, ?_, by omega, ?_, ?_, ?_, ?_⟩ <;> sl_simp
    all_goals bv_omega
  isplitl [Hl H0 H1 H2 H3 H4 H5 H6 H7]
  · isplitl [Hl]; · iexact Hl
    isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [H4]; · iexact H4
    isplitl [H5]; · iexact H5
    isplitl [H6]; · iexact H6
    iexact H7
  isplitl [HO]; · iexact HO
  iexact K

end sdp

end JuicySteak.Sep
