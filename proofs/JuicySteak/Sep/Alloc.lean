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

theorem slots_mv {a b : Addr} {k : Nat} (h : a = b) : slots a k ⊢ slots b k := h ▸ .rfl

theorem slots_add : ∀ (k j : Nat) (a : Addr),
    slots a (k + j) ⊣⊢ slots a k ∗ slots (a + BitVec.ofNat 64 (8 * k)) j
  | 0, j, a => by simp only [Nat.zero_add, slots, Nat.mul_zero, BitVec.add_zero]; exact emp_sep.symm
  | k + 1, j, a => by
    rw [Nat.add_right_comm]
    simp only [slots]
    rw [show a + BitVec.ofNat 64 (8 * (k + 1)) = a + 8 + BitVec.ofNat 64 (8 * k) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact (sep_congr .rfl (slots_add k j (a + 8))).trans sep_assoc.symm

/-- Split `k + j` slots at an address `b` given up to `bv_omega`. -/
theorem slots_split {a b : Addr} (k j : Nat) (hb : b = a + BitVec.ofNat 64 (8 * k)) :
    slots a (k + j) ⊣⊢ slots a k ∗ slots b j := hb ▸ slots_add k j a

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
      WP (AExpr.run ⟨0x4000c70c#64, x, f⟩) {{ Φ }} := by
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

/-- `free` is a no-op. -/
theorem free_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) :
    ⊢ textCode -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x, f⟩) {{ Φ }} -∗
      WP (AExpr.run ⟨0x4000c7b4#64, x, f⟩) {{ Φ }} := by
  iintro #Hc K
  sl_step Hc
  iexact K

theorem slots_succ {a : Addr} {k : Nat} :
    slots a (k + 1) ⊣⊢ (∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w) ∗ slots (a + 8) k := .rfl

theorem mblock_eq {p : Addr} {n : Nat} {bs : List Byte} : mblock p n bs ⊣⊢
    ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + n < 2 ^ 64 ∧ bs.length = n⌝ ∗
    ptsN (p - 16) (.own 1) rwPerm 8 (BitVec.ofNat _ n) ∗ anyBytes (p - 8) 8 ∗ bytesAt p rwPerm bs :=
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

set_option maxHeartbeats 4000000 in
/-- `realloc(p, n)` for a block `p` holding `bs` (or `p = 0`): returns `0`, `p` itself
if `n` fits, or a fresh block holding `bs` padded with zeros. -/
theorem realloc_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (bs : List Byte) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ allocInv -∗ slots (x 2 - 80) 10 -∗
      (⌜x 10 = 0 ∧ bs = []⌝ ∨ mblock (x 10) bs.length bs) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        (⌜x 10 = 0 ∧ bs = []⌝ ∨ mblock (x 10) bs.length bs) -∗
        (⌜x' 10 = 0⌝ ∨ ⌜x' 10 = x 10 ∧ (x 11).toNat ≤ bs.length⌝ ∨
          mblock (x' 10) (x 11).toNat (bs ++ List.replicate ((x 11).toNat - bs.length) 0)) -∗
        allocInv -∗ slots (x 2 - 80) 10 -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x4000c728#64, x, f⟩) {{ Φ }} := by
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
  sl_step Hc; sl_step Hc with H2; sl_step Hc with H3; sl_step Hc; sl_step Hc; sl_step Hc
  by_cases hp : x 10 = 0
  · rw [if_pos hp]
    icases Hold with (⟨%hp', %hbs⟩ | Hb)
    rotate_left
    · ihave Hb := mblock_eq.1 $$ Hb
      icases Hb with ⟨%hb, -⟩
      exfalso; rw [hp] at hb; simp at hb
    subst hbs
    sl_step Hc with H2; sl_step Hc with H3; sl_step Hc; sl_step Hc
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
    iapply K $$ %x' [] [] [Hr] HA [Hl Hs] Hos He
    · ipureintro; exact Clobbers.trans (by unfold callerSaved; clobbers) hcl
    · ileft; ipureintro; exact ⟨hp, trivial⟩
    · simp only [List.nil_append, List.length_nil, Nat.sub_zero]
      icases Hr with (H | H)
      · ileft; iexact H
      · iright; iright; iexact H
    · iapply (slots_split (a := x 2 - 80) (b := x 2 - 48) 4 6 (by bv_omega)).2
      isplitl [Hl]
      · iexact Hl
      · iexact Hs
  rw [if_neg hp]
  icases Hold with (⟨%hp', -⟩ | Hb)
  · exact absurd hp' hp
  ihave Hb := mblock_eq.1 $$ Hb
  icases Hb with ⟨%hb, Hh, Ha, Hd⟩
  sl_step Hc with H0; sl_step Hc with Hh; sl_step Hc with H1; sl_step Hc; sl_step Hc
  sl_cases hn
  rotate_left
  · sl_step Hc with H3; sl_step Hc with H2; sl_step Hc with H0; sl_step Hc
    sl_step Hc with H1; sl_step Hc; sl_step Hc
    rw [show x 2 + 18446744073709551584#64 + 32#64 = x 2 by bv_omega]
    iapply K $$ %_ [] [Hh Ha Hd] [] HA [Hm H0 H1 H2 H3] Hos He
    · ipureintro; (try unfold callerSaved); clobbers
    · iright; iapply mblock_eq.2; iframe Hh Ha Hd; ipureintro; exact hb
    · iright; ileft; ipureintro; sl_simp; exact ⟨trivial, by bv_omega⟩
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
  · sl_step Hc with H3; sl_step Hc with H2; sl_step Hc with H0; sl_step Hc
    sl_step Hc with H1; sl_step Hc; sl_step Hc
    rw [show x 2 + 18446744073709551584#64 + 32#64 = x 2 by bv_omega]
    ihave Hm := slots_mv (b := x 2 - 80) (by bv_omega) $$ Hm
    iapply K $$ %_ [] [Hh Ha Hd] [] HA [Hm H0 H1 H2 H3] Hos He
    · ipureintro; (try unfold callerSaved); clobbers
    · iright; iapply mblock_eq.2; iframe Hh Ha Hd; ipureintro; exact hb
    · ileft; ipureintro; sl_simp; exact hr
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
  sl_step Hc with H3; sl_step Hc with H2; sl_step Hc with H0; sl_step Hc
  sl_step Hc with H1; sl_step Hc; sl_step Hc
  rw [show x 2 + 18446744073709551584#64 + 32#64 = x 2 by bv_omega]
  ihave Hm := slots_mv (b := x 2 - 80) (by bv_omega) $$ Hm
  iapply K $$ %_ [] [Hh Ha Hd] [Hh' Ha' Hd1 Hd2] HA [Hm H0 H1 H2 H3] Hos He
  · ipureintro; (try unfold callerSaved); clobbers
  · iright; iapply mblock_eq.2; iframe Hh Ha Hd; ipureintro; exact hb
  · iright; iright; sl_simp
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
