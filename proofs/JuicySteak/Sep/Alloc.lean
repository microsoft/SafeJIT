/-
`calloc`, `free` and `realloc` (`src/libc/malloc.c`) in separation logic, on
top of `malloc_spec`.  `realloc` reads the size from the block header owned by
`mblock`; the old block is never freed, so it stays with the caller.
-/
import JuicySteak.Sep.Malloc
import JuicySteak.Sep.Spec

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

omit G in
theorem mulhu_zero {a b : BitVec 64}
    (h : BitVec.extractLsb' 64 64 (BitVec.setWidth 128 a * BitVec.setWidth 128 b) = 0) :
    (a * b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have hp : a.toNat * b.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul_of_lt_of_lt ha hb; simpa using this
  have h2 := congrArg BitVec.toNat h
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans ha (by decide : 2^64 < 2^128)),
    Nat.mod_eq_of_lt (Nat.lt_trans hb (by decide : 2^64 < 2^128)), Nat.mod_eq_of_lt hp,
    Nat.shiftRight_eq_div_pow] at h2
  have : a.toNat * b.toNat < 2 ^ 64 := by
    have h3 : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (by simpa [← Nat.pow_add] using hp)
    rw [Nat.mod_eq_of_lt h3] at h2
    exact (Nat.div_eq_zero_iff_lt (by decide)).1 h2
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt this]

/-- `calloc(n, m)` is `malloc(n * m)`, or `0` on overflow. -/
theorem calloc_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ allocInv -∗ slots (x 2 - 48) 6 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        (⌜x' 10 = 0⌝ ∨ mblock (x' 10) ((x 10).toNat * (x 11).toNat)
          (List.replicate ((x 10).toNat * (x 11).toNat) 0)) -∗
        allocInv -∗ slots (x 2 - 48) 6 -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&calloc#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hos He HA Hs K
  sl_step Hc
  by_cases h0 : x 11 = 0
  · rw [if_pos h0]
    sl_step Hc; sl_step Hc
    have M := malloc_spec (updX x 10 (x 11 * x 10)) f os (by sl_simp <;> exact hx0)
      (by sl_simp <;> exact hgp) (by sl_simp <;> exact hsp) Φ
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
    iapply M $$ Hc Hos He HA Hs
    iintro %x' %hcl Hr HA Hs Hos He
    iapply K $$ %x' [] [Hr] HA Hs Hos He
    · ipureintro; exact Clobbers.trans (by unfold callerSaved; clobbers) hcl
    · rw [show (x 10).toNat * (x 11).toNat = (x 11 * x 10).toNat by simp [h0]]
      iexact Hr
  rw [if_neg h0]
  sl_step Hc; sl_step Hc
  by_cases hov : BitVec.extractLsb' 64 64 (BitVec.setWidth 128 (x 11) * BitVec.setWidth 128 (x 10)) = 0
  · rw [if_neg (by simpa using hov)]
    sl_step Hc; sl_step Hc
    have M := malloc_spec (updX (updX x 15 (BitVec.extractLsb' 64 64
      (BitVec.setWidth 128 (x 11) * BitVec.setWidth 128 (x 10)))) 10 (x 11 * x 10)) f os
      (by sl_simp <;> exact hx0) (by sl_simp <;> exact hgp) (by sl_simp <;> exact hsp) Φ
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
    iapply M $$ Hc Hos He HA Hs
    iintro %x' %hcl Hr HA Hs Hos He
    iapply K $$ %x' [] [Hr] HA Hs Hos He
    · ipureintro; exact Clobbers.trans (by unfold callerSaved; clobbers) hcl
    · rw [mulhu_zero hov, Nat.mul_comm]
      iexact Hr
  rw [if_pos (by simpa using hov)]
  sl_step Hc; sl_step Hc
  iapply K $$ %_ [] [] HA Hs Hos He
  · ipureintro; (try unfold callerSaved); clobbers
  · ileft; ipureintro; sl_simp

/-- An allocated block as `free` sees it: its header and its whole capacity. -/
theorem mblock_open {p : Addr} {n : Nat} {bs : List Byte} : mblock p n bs ⊢
    ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ n ≤ 2 ^ 40 ∧ p.toNat + mcap n < 2 ^ 64⌝ ∗
    ptsN (p - 16) (.own 1) rwPerm 8 (BitVec.ofNat _ n) ∗ anyBytes (p - 8) 8 ∗ anyBytes p (mcap n) := by
  unfold mblock mpad
  iintro ⟨%h, Hh, ⟨%hp, H8, Hr⟩, Hb⟩
  have := (mclass_spec hp.1).2.1
  iframe Hh H8
  isplitl []; · ipureintro; exact ⟨h.1, h.2.1, hp.1, hp.2⟩
  iapply (anyB_cast rfl (show n + (mcap n - n) = mcap n by omega))
  iapply anyB_app
  isplitl [Hb]; · iapply anyB_of h.2.2.2 $$ Hb
  iexact Hr

set_option maxHeartbeats 2000000 in
/-- `free`'s class loop (`+0x20`): `a5` the capacity of class `a4`, `a3` the size. -/
theorem free_loop (f : Nat → BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 40) (Φ : Byte → IP) :
    ∀ (d k : Nat) (x : Nat → BitVec 64), d = 94 - k → 64 < k → k ≤ 94 → ccap k < n → x 0 = 0 →
    (x 15).toNat = ccap k → (x 14).toNat = k → (x 13).toNat = n →
    ⊢ textCode -∗ (∀ x', ⌜Clobbers x x' [14, 15] ∧ x' 14 = BitVec.ofNat 64 (bigCls n (ccap k) k)⌝ -∗
        WP (AExpr.run ⟨&free+0x2c#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&free+0x20#64, x, f⟩) {{ Φ }}
  | d, k, x, hd, hk, hk', hc, hx0, h15, h14, h13 => by
    have hk94 : k < 94 := by
      refine Nat.lt_of_le_of_ne hk' fun h' => ?_
      subst h'; rw [ccap_94] at hc; omega
    have hcl := ccap_le hk (by omega)
    iintro #Hc K
    sl_step Hc; sl_step Hc; sl_step Hc
    have e15 : (x 15 <<< 1#6 : BitVec 64) = BitVec.ofNat 64 (ccap (k + 1)) := by
      rw [ccap_succ hk]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, h15, Nat.shiftLeft_eq]; omega
    have e14 : x 14 + 1#64 = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, h14] <;> omega
    rw [e15, e14]
    have hstep := bigCls_step (n := n) hc hk94
    rw [← ccap_succ hk] at hstep
    have hc1 := ccap_le (k := k + 1) (by omega) (by omega)
    by_cases hlt : ccap (k + 1) < n
    · rw [if_pos (by rw [BitVec.lt_def]; simp [h13]; omega)]
      have IH := free_loop f n hn Φ (94 - (k + 1)) (k + 1)
        (updX (updX x 15 (BitVec.ofNat 64 (ccap (k + 1)))) 14 (BitVec.ofNat 64 (k + 1))) rfl
        (by omega) (by omega) hlt (by simpa using hx0)
        (by simp; omega)
        (by simp; omega) (by simpa using h13)
      iapply IH $$ Hc
      iintro %x' ⟨%hcl', %hx'⟩
      iapply K
      ipureintro
      refine ⟨Clobbers.trans (by clobbers) hcl', by rw [hx', hstep]⟩
    · rw [if_neg (by rw [BitVec.lt_def]; simp [h13]; omega)]
      iapply K
      ipureintro
      refine ⟨by clobbers, ?_⟩
      sl_simp
      rw [hstep, bigCls_stop (by omega)]
termination_by d => d
decreasing_by omega

set_option maxHeartbeats 4000000 in
/-- `free`'s tail (`+0x2c`, duplicated at `+0x54`): push the block `p` of class `a4` onto
its free list. -/
theorem free_tail (x y f : Nat → BitVec 64) (Φ : Byte → IP) (o p : Addr) (n : Nat)
    (w : BitVec (8 * 8)) (ho : o = &free+0x2c#64 ∨ o = &free+0x54#64)
    (hcl : Clobbers x y callerSaved) (h10 : y 10 = p) (h14 : y 14 = BitVec.ofNat 64 (mclass n))
    (hn : n ≤ 2 ^ 40) (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + mcap n < 2 ^ 64) :
    ⊢ textCode -∗ binsFrom 0 95 -∗ ptsN (p - 16) (.own 1) rwPerm 8 w -∗ anyBytes (p - 8) 8 -∗
      anyBytes p (mcap n) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ binsFrom 0 95 -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨o, y, f⟩) {{ Φ }} := by
  obtain ⟨hk, -, -, -⟩ := mclass_spec hn
  iintro #Hc HB Hh H8 Hb K
  ihave ⟨Hbk, HBw⟩ := binsFrom_get 95 0 (mclass n) (by omega) (by omega) $$ HB
  unfold binAt
  icases Hbk with ⟨%h, %l, Hbin, Hfl⟩
  have hk8 : y 14 <<< 3#6 = BitVec.ofNat 64 (8 * mclass n) := by
    rw [h14]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hbA : (1073940360#64 : BitVec 64) = binsAddr := rfl
  have hy1 : y 1 = x 1 := hcl 1 (by decide)
  rcases ho with rfl | rfl
  all_goals
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    rw [hk8, hbA]
    sl_step Hc with Hbin
    all_goals try bv_omega
    sl_step Hc with Hbin
    all_goals try bv_omega
    sl_step Hc with Hh
    all_goals try (rw [h10]; bv_omega)
    sl_step Hc
    rw [hy1]
    iapply K $$ %_ [] [HBw Hbin Hh H8 Hb Hfl]
    · ipureintro; exact Clobbers.trans hcl (by unfold callerSaved; clobbers)
    · iapply HBw
      iexists p, (p :: l)
      rw [h10]
      iframe Hbin
      simp only [freeL]
      isplitl []; · ipureintro; exact ⟨by trivial, hp⟩
      iexists h
      rw [show ccap (mclass n) = mcap n from rfl]
      iframe Hh H8 Hb Hfl

set_option maxHeartbeats 4000000 in
/-- `free(p)` for a block `p` (or `p = 0`): push it onto the free list of its class. -/
theorem free_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) (n : Nat) (bs : List Byte) :
    ⊢ textCode -∗ allocInv -∗ (⌜x 10 = 0⌝ ∨ mblock (x 10) n bs) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ allocInv -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&free#64, x, f⟩) {{ Φ }} := by
  rw [show (~~~1#64 : BitVec 64) = 18446744073709551614#64 from rfl]
  iintro #Hc HA Hb K
  sl_step Hc
  by_cases hp0 : x 10 = 0
  · rw [if_pos hp0]
    sl_step Hc
    iapply K $$ %x [] HA
    ipureintro; intro _ _; rfl
  rw [if_neg hp0]
  icases Hb with (%h | Hb)
  · exact absurd h hp0
  ihave ⟨%hp, Hh, H8, Hb⟩ := mblock_open $$ Hb
  obtain ⟨hp16, hp1, hn, hpc⟩ := hp
  obtain ⟨hk, hnc, hcap, -⟩ := mclass_spec hn
  unfold allocInv
  icases HA with ⟨HAr, HB⟩
  sl_step Hc with Hh
  all_goals try bv_omega
  sl_step Hc; sl_step Hc
  by_cases hs : n ≤ 1024
  · rw [if_pos (by simp; bv_omega)]
    sl_step Hc; sl_step Hc
    iapply (free_tail x _ f Φ _ (x 10) n _ (.inr rfl) (by unfold callerSaved; clobbers) (by simp)
      ?_ hn ⟨hp16, hp1, hpc⟩) $$ Hc HB Hh H8 Hb
    · simp; rw [mclass, if_pos hs]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]; omega
    · iintro %x' %hc HB
      iapply K $$ %x' %hc [HAr HB]
      iframe HAr HB
  rw [if_neg (by simp; bv_omega)]
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  by_cases h2 : n ≤ 2048
  · rw [if_pos (by simp; bv_omega)]
    iapply (free_tail x _ f Φ _ (x 10) n _ (.inl rfl) (by unfold callerSaved; clobbers) (by simp)
      ?_ hn ⟨hp16, hp1, hpc⟩) $$ Hc HB Hh H8 Hb
    · simp; rw [mclass, if_neg hs, bigCls_stop h2]
    · iintro %x' %hc HB
      iapply K $$ %x' %hc [HAr HB]
      iframe HAr HB
  rw [if_neg (by simp; bv_omega)]
  have L := free_loop f n hn Φ _ 65
    (updX (updX (updX x 13 (BitVec.ofNat (8 * 8) n)) 15 2048#64) 14 65#64) rfl (by decide)
    (by decide) (by show 2048 < _; omega) (by simpa using hx0) (by simp; rfl) (by simp)
    (by simp; omega)
  iapply L $$ Hc
  iintro %x' ⟨%hcl, %hx'⟩
  iapply (free_tail x _ f Φ _ (x 10) n _ (.inl rfl) ?_ ?_ ?_ hn ⟨hp16, hp1, hpc⟩) $$ Hc HB Hh H8 Hb
  · exact Clobbers.trans (by unfold callerSaved; clobbers) (hcl.mono (by simp [callerSaved]))
  · rw [hcl 10 (by decide)]; simp
  · rw [hx', mclass, if_neg hs]; rfl
  · iintro %x' %hc HB
    iapply K $$ %x' %hc [HAr HB]
    iframe HAr HB

/-- Something `free` accepts at `p`. -/
abbrev freeable (p : Addr) : IP := iprop(∃ (n : Nat) (bs : List Byte), ⌜p = 0⌝ ∨ mblock p n bs)

theorem mblock_freeable {p : Addr} {n : Nat} {bs : List Byte} : mblock p n bs ⊢ freeable p := by
  iintro H; iexists n, bs; iright; iexact H

/-- `free(p)` for anything `freeable`. -/
theorem free_any {x f : Nat → BitVec 64} {Φ : Byte → IP} (hx0 : x 0 = 0) :
    ⊢ textCode -∗ allocInv -∗ freeable (x 10) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ allocInv -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&free#64, x, f⟩) {{ Φ }} := by
  iintro #Hc HA ⟨%n, %bs, Hb⟩ K
  iapply free_spec x f Φ hx0 n bs $$ Hc HA Hb
  iintro %x' %hc HA
  rw [show (~~~1#64 : BitVec 64) = 18446744073709551614#64 from rfl]
  iapply K $$ %x' %hc HA

theorem mblock_eq {p : Addr} {n : Nat} {bs : List Byte} : mblock p n bs ⊣⊢
    ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + n < 2 ^ 64 ∧ bs.length = n⌝ ∗
    ptsN (p - 16) (.own 1) rwPerm 8 (BitVec.ofNat _ n) ∗ mpad p n ∗ bytesAt p rwPerm bs :=
  .rfl

theorem bytesAt_zeros_split (a : Addr) {m n : Nat} (h : m ≤ n) :
    bytesAt a rwPerm (List.replicate n 0) ⊢
      bytesAt a rwPerm (List.replicate m 0) ∗
      bytesAt (a + BitVec.ofNat 64 m) rwPerm (List.replicate (n - m) 0) := by
  have := (bytesAt_replicate_add a m (n - m)).1
  rwa [Nat.add_sub_cancel' h] at this

/-- Reassemble `realloc`'s frame. -/
theorem realloc_frame (s : Addr) (w0 w1 w2 w3 : BitVec (8 * 8)) :
    slots (s - 80) 6 ∗ ptsN (s - 32) (.own 1) rwPerm 8 w0 ∗ ptsN (s - 32 + 8) (.own 1) rwPerm 8 w1 ∗
      ptsN (s - 32 + 8 + 8) (.own 1) rwPerm 8 w2 ∗ ptsN (s - 32 + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ⊢
      slots (s - 80) 10 := by
  iintro ⟨Hm, H0, H1, H2, H3⟩
  iapply (slots_split (a := s - 80) (b := s - 32) 6 4 (by bv_omega)).2
  isplitl [Hm]
  · iexact Hm
  · simp only [slots]; iframe H0 H1 H2 H3

set_option maxHeartbeats 8000000 in
/-- `realloc(p, n)` for a block `p` holding `bs` (or `p = 0`): returns `0` or `p` itself
if `n` fits (keeping the old block), or a fresh block holding `bs` padded with zeros (freeing
the old one). -/
theorem realloc_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (bs : List Byte) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ allocInv -∗ slots (x 2 - 80) 10 -∗
      (⌜x 10 = 0 ∧ bs = []⌝ ∨ mblock (x 10) bs.length bs) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        ((⌜x' 10 = 0⌝ ∨ ⌜x' 10 = x 10 ∧ (x 11).toNat ≤ bs.length⌝) ∗
            (⌜x 10 = 0 ∧ bs = []⌝ ∨ mblock (x 10) bs.length bs) ∨
          mblock (x' 10) (x 11).toNat (bs ++ List.replicate ((x 11).toNat - bs.length) 0)) -∗
        allocInv -∗ slots (x 2 - 80) 10 -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&realloc#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hos He HA Hs Hold K
  ihave Hs := (slots_split (a := x 2 - 80) (b := x 2 - 32) 6 4 (by bv_omega)).1 $$ Hs
  icases Hs with ⟨Hm, Hf⟩
  ihave Hf := slots_succ.1 $$ Hf
  icases Hf with ⟨⟨%w0, H0⟩, Hf⟩
  ihave Hf := slots_succ.1 $$ Hf
  icases Hf with ⟨⟨%w1, H1⟩, Hf⟩
  ihave Hf := slots_succ.1 $$ Hf
  icases Hf with ⟨⟨%w2, H2⟩, Hf⟩
  ihave Hf := slots_succ.1 $$ Hf
  icases Hf with ⟨⟨%w3, H3⟩, -⟩
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  by_cases hp : x 10 = 0
  · rw [if_pos hp]
    icases Hold with (⟨%hp', %hbs⟩ | Hb)
    rotate_left
    · ihave Hb := mblock_eq.1 $$ Hb
      icases Hb with ⟨%hb, -⟩
      exfalso; rw [hp] at hb; simp at hb
    subst hbs
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    ihave Hf : slots (x 2 - 32) 4 $$ [H0 H1 H2 H3]
    · simp only [slots]; iframe H0 H1 H2 H3
    ihave Hs : slots (x 2 - 80) 10 $$ [Hm Hf]
    · iapply (slots_split (a := x 2 - 80) (b := x 2 - 32) 6 4 (by bv_omega)).2
      isplitl [Hm]
      · iexact Hm
      · iexact Hf
    ihave Hs := (slots_split (a := x 2 - 80) (b := x 2 - 48) 4 6 (by bv_omega)).1 $$ Hs
    icases Hs with ⟨Hl, Hs⟩
    rw [show x 2 + 18446744073709551584#64 + 32#64 = x 2 by bv_omega]
    sl_regs y hy
    have M := malloc_spec y f os (by subst hy; sl_simp <;> exact hx0)
      (by subst hy; sl_simp <;> exact hgp) (by subst hy; sl_simp <;> exact hsp) Φ
    subst hy
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
    iapply M $$ Hc Hos He HA Hs
    iintro %x' %hcl Hr HA Hs Hos He
    iapply K $$ %x' [] [Hr] HA [Hl Hs] Hos He
    · ipureintro; exact Clobbers.trans (by unfold callerSaved; clobbers) hcl
    · simp only [List.nil_append, List.length_nil, Nat.sub_zero]
      icases Hr with (H | H)
      · ileft; isplitl [H]
        · ileft; iexact H
        · ileft; ipureintro; exact ⟨hp, trivial⟩
      · iright; iexact H
    · iapply (slots_split (a := x 2 - 80) (b := x 2 - 48) 4 6 (by bv_omega)).2
      isplitl [Hl]
      · iexact Hl
      · iexact Hs
  rw [if_neg hp]
  icases Hold with (⟨%hp', -⟩ | Hb)
  · exact absurd hp' hp
  ihave Hb := mblock_eq.1 $$ Hb
  icases Hb with ⟨%hb, Hh, Ha, Hd⟩
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases hn
  rotate_left
  · sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_step Hc; sl_step Hc; sl_step Hc
    rw [show x 2 + 18446744073709551584#64 + 32#64 = x 2 by bv_omega]
    iapply K $$ %_ [] [Hh Ha Hd] HA [Hm H0 H1 H2 H3] Hos He
    · ipureintro; (try unfold callerSaved); clobbers
    · ileft; isplitl []
      · iright; ipureintro; sl_simp; exact ⟨trivial, by bv_omega⟩
      · iright; iapply mblock_eq.2; iframe Hh Ha Hd; ipureintro; exact hb
    · iapply (realloc_frame (x 2) (x 18) (x 9) (x 8) (x 1))
      iframe Hm H0 H1 H2 H3
  sl_step Hc
  sl_regs y hy
  have M := malloc_spec y f os (by subst hy; sl_simp <;> exact hx0)
    (by subst hy; sl_simp <;> exact hgp) (by subst hy; sl_simp; bv_omega) Φ
  subst hy
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
  ihave Hm := slots_mv (b := x 2 + 18446744073709551584#64 - 48) (by bv_omega) $$ Hm
  iapply M $$ Hc Hos He HA Hm
  iintro %x' %hcl Hr HA Hm Hos He
  rw [clobbers_eq hcl (by decide)]
  simp only [List.foldl, callerSaved]
  sl_simp
  sl_step Hc; sl_step Hc
  sl_cases hr
  · sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_step Hc; sl_step Hc; sl_step Hc
    rw [show x 2 + 18446744073709551584#64 + 32#64 = x 2 by bv_omega]
    ihave Hm := slots_mv (b := x 2 - 80) (by bv_omega) $$ Hm
    iapply K $$ %_ [] [Hh Ha Hd] HA [Hm H0 H1 H2 H3] Hos He
    · ipureintro; (try unfold callerSaved); clobbers
    · ileft; isplitl []
      · ileft; ipureintro; sl_simp; exact hr
      · iright; iapply mblock_eq.2; iframe Hh Ha Hd; ipureintro; exact hb
    · iapply (realloc_frame (x 2) (x 18) (x 9) (x 8) (x 1))
      iframe Hm H0 H1 H2 H3
  icases Hr with (%h0 | Hn)
  · exact absurd h0 hr
  ihave Hn := mblock_eq.1 $$ Hn
  icases Hn with ⟨%hn', Hh', Ha', Hd'⟩
  ihave Hd' := bytesAt_zeros_split _ (m := bs.length) (by bv_omega) $$ Hd'
  icases Hd' with ⟨Hd1, Hd2⟩
  sl_step Hc; sl_step Hc; sl_step Hc
  sl_regs y hy
  have M := memcpy_spec y f (.own 1) rwPerm rwPerm rfl rfl rfl bs (List.replicate bs.length 0)
    (by simp) (by omega) (by subst hy; sl_simp) (by subst hy; sl_simp <;> exact hx0) Φ
  subst hy
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
  iapply M $$ Hc Hd Hd1
  iintro Hd Hd1 %x'' %hcl'
  rw [clobbers_eq hcl' (by decide)]
  simp only [List.foldl]
  sl_simp
  sl_step Hc; sl_step Hc
  sl_regs z hz
  have F := free_spec z f Φ (by subst hz; sl_simp <;> exact hx0) bs.length bs
  subst hz
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at F
  iapply F $$ Hc HA [Hh Ha Hd]
  · iright; iapply mblock_eq.2; iframe Hh Ha Hd; ipureintro; exact hb
  iintro %x3 %hcl3 HA
  rw [clobbers_eq hcl3 (by decide)]
  simp only [List.foldl, callerSaved]
  sl_simp
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_step Hc; sl_step Hc; sl_step Hc
  rw [show x 2 + 18446744073709551584#64 + 32#64 = x 2 by bv_omega]
  ihave Hm := slots_mv (b := x 2 - 80) (by bv_omega) $$ Hm
  iapply K $$ %_ [] [Hh' Ha' Hd1 Hd2] HA [Hm H0 H1 H2 H3] Hos He
  · ipureintro; (try unfold callerSaved); clobbers
  · iright; sl_simp
    iapply mblock_eq.2
    iframe Hh' Ha'
    isplitl []
    · ipureintro
      refine ⟨hn'.1, hn'.2.1, hn'.2.2.1, ?_⟩
      simp only [List.length_append, List.length_replicate]
      bv_omega
    iapply (bytesQ_append bs _ _).2
    isplitl [Hd1]
    · iexact Hd1
    · iexact Hd2
  · iapply (realloc_frame (x 2) (x 18) (x 9) (x 8) (x 1))
    iframe Hm H0 H1 H2 H3

end JuicySteak.Sep
