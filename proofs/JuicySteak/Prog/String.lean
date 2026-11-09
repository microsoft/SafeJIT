/-
Specs for the string functions of `src/libc/string.c`, proven on the binary.
The comparisons are safety specs: the arguments are in data memory, and the
result is not described (callers only branch on it). `memmove` and `strcpy`
are functional.
-/
import JuicySteak.Prog.Spec

namespace JuicySteak.Image
open JuicySteak.Proc Mem

theorem cstring_pre {μ : Mem} {a : Addr} {s : List Byte} (hs : μ.cstring a s)
    (hr : DataRange a (s.length + 1)) {i : Nat} (hi : i ≤ s.length) {c : Cell}
    (hc : μ (a + BitVec.ofNat 64 i) = some c) :
    DataAddr (a + BitVec.ofNat 64 i) 1 ∧ (∃ v, μ.load (a + BitVec.ofNat 64 i) 1 = some v) ∧
      μ.readable (a + BitVec.ofNat 64 i) 1 :=
  ⟨hr.byte (by omega), load_one_some hc, cstring_readable hs i hi⟩

theorem setWidth_byte_inj {b c : BitVec 8} (h : b.setWidth 64 = c.setWidth 64) : b = c := by
  bv_decide

/-! ## `strcmp`

```
4000d77c: lbu  a4,0(a0)         4000d794: add  a3,a1,a5
          li   a5,0                       lbu  a3,0(a3)
          bnez a4,4000d794                addi a5,a5,1
          j    4000d7b8                   add  a2,a0,a5
4000d78c: lbu  a4,0(a2)                   beq  a3,a4,4000d78c
          beqz a4,4000d7b4                sext.w a0,a4; subw a0,a0,a3; ret
4000d7b4: add  a1,a1,a5
4000d7b8: lbu  a3,0(a1); li a0,0; subw a0,a0,a3; ret
```
-/

def strcmpAddr : Addr := &strcmp#64

theorem strcmp_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (a b : Addr)
    (sa sb : List Byte) (ha : μ.cstring a sa) (hra : DataRange a (sa.length + 1))
    (hb : μ.cstring b sb) (hrb : DataRange b (sb.length + 1)) :
    ∀ m i (x : Nat → BitVec 64) (c : Cell), sa.length - i = m → i < sa.length → i ≤ sb.length →
    x 0 = 0 → x 10 = a → x 11 = b → x 15 = BitVec.ofNat 64 i →
    μ (a + BitVec.ofNat 64 i) = some c → x 14 = c.val.setWidth 64 →
    (∀ x', Clobbers x x' [10, 11, 12, 13, 14, 15] → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) →
    Wp n ⟨&strcmp+0x18#64, x, f, μ, os⟩
  | 0, i, x, _, hm, hi, _, _, _, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, c, hm, hi, hib, hx0, h10, h11, h15, hc, h14, k => by
    obtain ⟨d, hd, hd0⟩ := cstring_byte hb i hib
    have hc0 := (cstring_byte ha i (by omega))
    wp_step; wp_step
    rotate_left
    · rw [h11, h15]; exact cstring_pre hb hrb hib hd
    rw [h11, h15, load_one hd]
    wp_step; wp_step; wp_step
    obtain ⟨c', hc', hc0⟩ := hc0
    rw [hc] at hc'; cases hc'
    have hcz : c.val ≠ 0 := fun h => by have := hc0.mp h; omega
    rw [h14, h10, h15, ofNat_add_one]
    by_cases heq : d.val.setWidth 64 = c.val.setWidth 64
    · rw [if_pos heq]
      have hdc := setWidth_byte_inj heq
      have hib' : i + 1 ≤ sb.length := by
        have : i ≠ sb.length := fun h => hcz (hdc ▸ hd0.mpr h)
        omega
      obtain ⟨c2, hc2, hc20⟩ := cstring_byte ha (i + 1) (by omega)
      wp_step; wp_step
      rotate_left
      · exact cstring_pre ha hra (by omega) hc2
      rw [load_one hc2]
      by_cases hz : c2.val = 0
      · rw [if_pos (by rw [setWidth_byte_eq_zero]; exact hz)]
        obtain ⟨d2, hd2, -⟩ := cstring_byte hb (i + 1) hib'
        wp_step; wp_step
        rotate_left
        · rw [h11]
          exact cstring_pre hb hrb hib' hd2
        wp_step; wp_step; wp_step
        exact k _ (by clobbers)
      · rw [if_neg (by rw [setWidth_byte_eq_zero]; exact hz)]
        have hi' : i + 1 < sa.length := by
          have := mt hc20.mpr hz; omega
        refine strcmp_loop n f μ os a b sa sb ha hra hb hrb m (i + 1) _ c2 (by omega) hi' hib'
          (by simpa using hx0) (by simpa using h10) (by simpa using h11) (by simp) hc2 (by simp)
          fun x' hx' => ?_
        simpa using k x' (Clobbers.trans (by clobbers) hx')
    · rw [if_neg heq]
      wp_step; wp_step; wp_step
      exact k _ (by clobbers)

theorem strcmp_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (sa sb : List Byte) (ha : μ.cstring (x 10) sa) (hra : DataRange (x 10) (sa.length + 1))
    (hb : μ.cstring (x 11) sb) (hrb : DataRange (x 11) (sb.length + 1))
    (k : ∀ x', Clobbers x x' [10, 11, 12, 13, 14, 15] → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) :
    Wp n ⟨strcmpAddr, x, f, μ, os⟩ := by
  unfold strcmpAddr
  obtain ⟨c, hc, hc0⟩ := cstring_byte ha 0 (by omega)
  wp_step
  rotate_left
  · simpa using cstring_pre ha hra (by omega) hc
  simp only [BitVec.add_zero] at hc ⊢
  rw [load_one hc]
  wp_step; wp_step
  by_cases hz : c.val = 0
  · rw [if_neg (by rw [Decidable.not_not, setWidth_byte_eq_zero]; exact hz)]
    obtain ⟨d, hd, -⟩ := cstring_byte hb 0 (by omega)
    simp only [BitVec.add_zero] at hd
    wp_step; wp_step
    rotate_left
    · simpa using cstring_pre (i := 0) hb hrb (Nat.zero_le _) (by simpa using hd)
    wp_step; wp_step; wp_step
    exact k _ (by clobbers)
  · rw [if_pos (by rw [setWidth_byte_eq_zero]; exact hz)]
    have hl : 0 < sa.length := by have := mt hc0.mpr hz; omega
    exact strcmp_loop n f μ os (x 10) (x 11) sa sb ha hra hb hrb _ 0 _ c rfl hl (Nat.zero_le _)
      (by simpa using hx0) (by simp) (by simp) (by simp) (by simpa using hc) (by simp)
      fun x' hx' => k x' (Clobbers.trans (by clobbers) hx')

/-! ## `strncmp`

```
4000d7c8: beqz a2,4000d7f8      4000d7dc: lbu  a5,0(a0)
          add  a2,a0,a2                   lbu  a4,0(a1)
          j    4000d7dc                   addi a0,a0,1
4000d7d4: beqz a5,4000d7f8                addi a1,a1,1
4000d7d8: beq  a0,a2,4000d7f8             beq  a5,a4,4000d7d4
                                          subw a0,a5,a4; ret
4000d7f8: li   a0,0; ret
```
-/

def strncmpAddr : Addr := &strncmp#64

theorem strncmp_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (a b : Addr)
    (sa sb : List Byte) (ha : μ.cstring a sa) (hra : DataRange a (sa.length + 1))
    (hb : μ.cstring b sb) (hrb : DataRange b (sb.length + 1)) (N : Nat) (hN : N < 2 ^ 64) :
    ∀ m i (x : Nat → BitVec 64), N - i = m → i < N → i ≤ sa.length → i ≤ sb.length →
    x 0 = 0 → x 10 = a + BitVec.ofNat 64 i → x 11 = b + BitVec.ofNat 64 i →
    x 12 = a + BitVec.ofNat 64 N →
    (∀ x', Clobbers x x' [10, 11, 12, 13, 14, 15] → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) →
    Wp n ⟨&strncmp+0x14#64, x, f, μ, os⟩
  | 0, i, x, hm, hi, _, _, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, hm, hi, hia, hib, hx0, h10, h11, h12, k => by
    obtain ⟨c, hc, hc0⟩ := cstring_byte ha i hia
    obtain ⟨d, hd, hd0⟩ := cstring_byte hb i hib
    wp_step
    rotate_left
    · rw [h10]; exact cstring_pre ha hra hia hc
    wp_step
    rotate_left
    · rw [h11]; exact cstring_pre hb hrb hib hd
    rw [h10, h11, load_one hc, load_one hd]
    wp_step; wp_step; wp_step
    by_cases heq : c.val.setWidth 64 = d.val.setWidth 64
    · rw [if_pos heq]
      have hdc := setWidth_byte_inj heq
      wp_step
      by_cases hz : c.val = 0
      · rw [if_pos (by rw [setWidth_byte_eq_zero]; exact hz)]
        wp_step; wp_step
        exact k _ (by clobbers)
      rw [if_neg (by rw [setWidth_byte_eq_zero]; exact hz)]
      have hia' : i < sa.length := by have := mt hc0.mpr hz; omega
      have hib' : i < sb.length := by have := mt hd0.mpr (hdc ▸ hz); omega
      wp_step
      rw [h10, h12, add_ofNat_add_one]
      by_cases hl : i + 1 = N
      · rw [if_pos ((add_ofNat_inj a (by omega) hN).mpr hl)]
        wp_step; wp_step
        exact k _ (by clobbers)
      rw [if_neg (mt (add_ofNat_inj a (by omega) hN).mp hl)]
      refine strncmp_loop n f μ os a b sa sb ha hra hb hrb N hN m (i + 1) _ (by omega) (by omega)
        (by omega) (by omega) (by simpa using hx0) (by simp)
        (by simp [h11, add_ofNat_add_one]) (by simpa using h12) fun x' hx' => ?_
      simpa using k x' (Clobbers.trans (by clobbers) hx')
    · rw [if_neg heq]
      wp_step; wp_step
      exact k _ (by clobbers)

theorem strncmp_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (sa sb : List Byte) (ha : μ.cstring (x 10) sa) (hra : DataRange (x 10) (sa.length + 1))
    (hb : μ.cstring (x 11) sb) (hrb : DataRange (x 11) (sb.length + 1))
    (k : ∀ x', Clobbers x x' [10, 11, 12, 13, 14, 15] → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) :
    Wp n ⟨strncmpAddr, x, f, μ, os⟩ := by
  unfold strncmpAddr
  wp_step
  by_cases h0 : x 12 = 0
  · rw [if_pos h0]
    wp_step; wp_step
    exact k _ (by clobbers)
  rw [if_neg h0]
  wp_step; wp_step
  have hpos : 0 < (x 12).toNat := by
    rcases Nat.eq_zero_or_pos (x 12).toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
    · exact h
  exact strncmp_loop n f μ os (x 10) (x 11) sa sb ha hra hb hrb (x 12).toNat (x 12).isLt _ 0 _ rfl
    hpos (Nat.zero_le _) (Nat.zero_le _) (by simpa using hx0) (by simp) (by simp)
    (by simp) fun x' hx' => k x' (Clobbers.trans (by clobbers) hx')

/-! ## `memmove`, `memcmp`, `strcpy`

`memmove` copies backwards when `d - s < n` (unsigned), else forwards; both
loops read each source byte before it can be overwritten. `memcmp` is a
safety spec; `strcpy` is functional (the compiler/runtime copy literals).
-/

theorem storeList_cons (μ : Mem) (a : Addr) (l : List Byte) (c : Byte) (w : BitVec (8 * 1))
    (hw : w = c) (h : l.length + 1 < 2 ^ 64) :
    (μ.storeList (a + 1#64) l).store a 1 w = μ.storeList a (c :: l) := by
  funext x
  simp only [store, storeList, inRange, List.length_cons, decide_eq_true_eq, toNat_sub_lt_one]
  by_cases ha : x = a
  · subst ha
    have : ¬ (x - (x + 1#64)).toNat < l.length := by bv_omega
    simp only [this, if_false, if_true, BitVec.sub_self]
    cases μ x <;> simp [hw]
  · have e : (x - (a + 1#64)).toNat = (x - a).toNat - 1 := by bv_omega
    have e0 : (x - a).toNat ≠ 0 := by bv_omega
    simp only [ha, if_false, e]
    generalize (x - a).toNat = t at *
    obtain ⟨t, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.add_lt_add_iff_right]
    split <;> cases μ x <;> simp

theorem ofNat_succ_sub_one (j : Nat) :
    BitVec.ofNat 64 (j + 1) + 18446744073709551615#64 = BitVec.ofNat 64 j := by
  bv_omega

theorem memmove_bwd (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (d s : Addr)
    (bs : List Byte) (hs : μ.loadList s bs.length = some bs) (hsr : DataRange s bs.length)
    (hsr' : μ.readable s bs.length) (hd : RW μ d bs.length) (hov : (d - s).toNat < bs.length) :
    ∀ j (x : Nat → BitVec 64), 0 < j → j ≤ bs.length → x 0 = 0 → x 10 = d → x 11 = s →
    x 12 = BitVec.ofNat 64 j →
    (∀ x', Clobbers x x' [12, 14, 15] → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ.storeList d bs, os⟩) →
    Wp n ⟨&memmove+0x30#64, x, f, μ.storeList (d + BitVec.ofNat 64 j) (bs.drop j), os⟩
  | 0, _, h0, _, _, _, _, _, _ => absurd h0 (by omega)
  | j + 1, x, _, hj, hx0, h10, h11, h12, k => by
    have hlen : bs.length < 2 ^ 64 := by have := hd.1.lt; omega
    obtain ⟨c, hc, hci⟩ := loadList_get hs j (by omega)
    have hout : ¬ ((s + BitVec.ofNat 64 j) - (d + BitVec.ofNat 64 (j + 1))).toNat <
        (bs.drop (j + 1)).length := by
      simp only [List.length_drop]; have := hsr.lt; have := hd.1.lt; bv_omega
    have hc' : (μ.storeList (d + BitVec.ofNat 64 (j + 1)) (bs.drop (j + 1)))
        (s + BitVec.ofNat 64 j) = some c := by rw [storeList_outside _ _ _ _ hout, hc]
    have hsp := samePerm_storeList μ (d + BitVec.ofNat 64 (j + 1)) (bs.drop (j + 1))
    have hst := storeList_cons μ (d + BitVec.ofNat 64 j) (bs.drop (j + 1)) c.val c.val rfl
      (by simp; omega)
    rw [add_ofNat_add_one] at hst
    have hdr : c.val :: bs.drop (j + 1) = bs.drop j := by
      rw [List.drop_eq_getElem_cons (show j < bs.length by omega)]; congr 1
      simpa [List.getElem?_eq_getElem (show j < bs.length by omega)] using hci.symm
    rw [hdr] at hst
    wp_step; wp_step; wp_step; wp_step; wp_step
    rotate_left
    · rw [h10, h12, ofNat_succ_sub_one]; exact (hd.samePerm hsp).byte (by omega)
    · rw [h11, h12, ofNat_succ_sub_one]
      exact ⟨hsr.byte (by omega), load_one_some hc', can_sub (hsp.can hsr') j 1 (by omega)⟩
    rw [h10, h11, h12, ofNat_succ_sub_one, load_one hc', extractLsb'_setWidth_byte, hst]
    wp_step
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_neg (by simp)]
      wp_step
      simpa using k _ (by clobbers)
    · rw [if_pos (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
      refine memmove_bwd n f μ os d s bs hs hsr hsr' hd hov j _ (by omega) (by omega)
        (by simpa using hx0) (by simpa using h10) (by simpa using h11) (by simp) fun x' hx' => ?_
      simpa using k x' (Clobbers.trans (by clobbers) hx')

theorem memmove_fwd (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (d s : Addr)
    (bs : List Byte) (hs : μ.loadList s bs.length = some bs) (hsr : DataRange s bs.length)
    (hsr' : μ.readable s bs.length) (hd : RW μ d bs.length) (hfw : bs.length ≤ (d - s).toNat) :
    ∀ m i (x : Nat → BitVec 64), bs.length - i = m → i < bs.length → x 0 = 0 →
    x 15 = s + BitVec.ofNat 64 i → x 14 = d + BitVec.ofNat 64 i →
    x 12 = s + BitVec.ofNat 64 bs.length →
    (∀ x', Clobbers x x' [13, 14, 15] → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ.storeList d bs, os⟩) →
    Wp n ⟨&memmove+0x18#64, x, f, μ.storeList d (bs.take i), os⟩
  | 0, i, x, hm, hi, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, hm, hi, hx0, h15, h14, h12, k => by
    have hlen : bs.length < 2 ^ 64 := by have := hd.1.lt; omega
    have hout : ¬ ((s + BitVec.ofNat 64 i) - d).toNat < (bs.take i).length := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
      have := hsr.lt; have := hd.1.lt; bv_omega
    obtain ⟨c, hc, hci⟩ := loadList_get hs i hi
    have hc' : (μ.storeList d (bs.take i)) (s + BitVec.ofNat 64 i) = some c := by
      rw [storeList_outside _ _ _ _ hout, hc]
    have hsp := samePerm_storeList μ d (bs.take i)
    have hst := storeList_snoc μ d (bs.take i) c.val c.val rfl (by simp; omega)
    have ht : bs.take i ++ [c.val] = bs.take (i + 1) := by rw [List.take_add_one, hci]; rfl
    rw [List.length_take, Nat.min_eq_left (by omega), ht] at hst
    wp_step; wp_step; wp_step; wp_step; wp_step
    rotate_left
    · rw [h14, add_one_sub_one]; exact (hd.samePerm hsp).byte hi
    · rw [h15]; exact ⟨hsr.byte hi, load_one_some hc', can_sub (hsp.can hsr') i 1 (by omega)⟩
    rw [h15, h14, add_one_sub_one, add_ofNat_add_one, load_one hc', extractLsb'_setWidth_byte, hst,
      h12, add_ofNat_add_one]
    by_cases hl : i + 1 = bs.length
    · rw [if_neg (by simp [hl])]
      wp_step
      rw [hl, List.take_length]
      exact k _ (by clobbers)
    · rw [if_pos (by rw [add_ofNat_inj s (by omega) hlen]; exact hl)]
      refine memmove_fwd n f μ os d s bs hs hsr hsr' hd hfw m (i + 1) _ (by omega) (by omega)
        (by simpa using hx0) (by simp [add_ofNat_add_one]) (by simp [add_ofNat_add_one])
        (by simpa using h12) fun x' hx' => ?_
      simpa using k x' (Clobbers.trans (by clobbers) hx')

def memmoveAddr : Addr := &memmove#64

theorem memmove_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (bs : List Byte) (hlen : bs.length = (x 12).toNat)
    (hs : μ.loadList (x 11) bs.length = some bs) (hsr : DataRange (x 11) bs.length)
    (hsr' : μ.readable (x 11) bs.length) (hd : RW μ (x 10) bs.length)
    (k : ∀ x', Clobbers x x' [12, 13, 14, 15] →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ.storeList (x 10) bs, os⟩) :
    Wp n ⟨memmoveAddr, x, f, μ, os⟩ := by
  unfold memmoveAddr
  wp_step; wp_step; wp_step; wp_step
  by_cases hb : (x 10 - x 11).toNat < bs.length
  · rw [if_pos (by rw [BitVec.lt_def, ← hlen]; exact hb)]
    have hpos : 0 < bs.length := by omega
    have := memmove_bwd n f μ os (x 10) (x 11) bs hs hsr hsr' hd hb bs.length
      (updX (updX (updX x 13 (x 10 - x 11)) 15 (x 11)) 14 (x 10)) hpos (Nat.le_refl _)
      (by simpa using hx0) (by simp) (by simp) (by simp [hlen]) fun x' hx' => k x' ?_
    · simpa [storeList_nil] using this
    · exact Clobbers.trans (by clobbers) (hx'.mono (by simp))
  · rw [if_neg (by rw [BitVec.lt_def, ← hlen]; exact hb)]
    wp_step
    by_cases h0 : x 12 = 0
    · rw [if_pos h0]
      wp_step
      have : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      subst this
      simpa [storeList_nil] using k _ (by clobbers)
    · rw [if_neg h0]
      wp_step
      have hpos : 0 < bs.length := by
        rw [hlen]; rcases Nat.eq_zero_or_pos (x 12).toNat with h | h
        · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
        · exact h
      rw [show μ = μ.storeList (x 10) (bs.take 0) by simp [storeList_nil]]
      refine memmove_fwd n f μ os (x 10) (x 11) bs hs hsr hsr' hd (by omega) _ 0 _ rfl hpos
        (by simpa using hx0) (by simp) (by simp) (by simp [hlen]) fun x' hx' => k x' ?_
      exact Clobbers.trans (by clobbers) (hx'.mono (by simp))

def memcmpAddr : Addr := &memcmp#64

theorem memcmp_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (a b : Addr) (len : Nat)
    (ha : DataRange a len) (ha' : μ.readable a len) (hb : DataRange b len) (hb' : μ.readable b len) :
    ∀ m i (x : Nat → BitVec 64), len - i = m → i < len → x 0 = 0 →
    x 10 = a + BitVec.ofNat 64 i → x 11 = b + BitVec.ofNat 64 i → x 12 = a + BitVec.ofNat 64 len →
    (∀ x', Clobbers x x' [10, 11, 12, 14, 15] → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) →
    Wp n ⟨&memcmp+0x10#64, x, f, μ, os⟩
  | 0, i, x, hm, hi, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, hm, hi, hx0, h10, h11, h12, k => by
    have hlen : len < 2 ^ 64 := by have := ha.lt; omega
    obtain ⟨c, hc, -⟩ := ha'.2 i hi
    obtain ⟨e, he, -⟩ := hb'.2 i hi
    wp_step; wp_step
    rotate_left
    · rw [h11]; exact ⟨hb.byte hi, load_one_some he, can_sub hb' i 1 (by omega)⟩
    · rw [h10]; exact ⟨ha.byte hi, load_one_some hc, can_sub ha' i 1 (by omega)⟩
    wp_step; wp_step; wp_step
    split
    · wp_step
      rw [h10, h12, add_ofNat_add_one]
      by_cases hl : i + 1 = len
      · rw [if_pos (by rw [hl])]
        wp_step; wp_step
        exact k _ (by clobbers)
      · rw [if_neg (by rw [add_ofNat_inj a (by omega) hlen]; exact hl)]
        refine memcmp_loop n f μ os a b len ha ha' hb hb' m (i + 1) _ (by omega) (by omega)
          (by simpa using hx0) (by simp) (by simp [h11, add_ofNat_add_one]) (by simpa using h12)
          fun x' hx' => ?_
        simpa using k x' (Clobbers.trans (by clobbers) hx')
    · wp_step; wp_step
      split
      · wp_step; exact k _ (by clobbers)
      · wp_step; wp_step; exact k _ (by clobbers)

theorem memcmp_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (ha : DataRange (x 10) (x 12).toNat) (ha' : μ.readable (x 10) (x 12).toNat)
    (hb : DataRange (x 11) (x 12).toNat) (hb' : μ.readable (x 11) (x 12).toNat)
    (k : ∀ x', Clobbers x x' [10, 11, 12, 14, 15] → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) :
    Wp n ⟨memcmpAddr, x, f, μ, os⟩ := by
  unfold memcmpAddr
  wp_step
  by_cases h0 : x 12 = 0
  · rw [if_pos h0]
    wp_step; wp_step
    exact k _ (by clobbers)
  · rw [if_neg h0]
    wp_step; wp_step
    have hpos : 0 < (x 12).toNat := by
      rcases Nat.eq_zero_or_pos (x 12).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
      · exact h
    refine memcmp_loop n f μ os (x 10) (x 11) (x 12).toNat ha ha' hb hb' _ 0 _ rfl hpos
      (by simpa using hx0) (by simp) (by simp) (by simp [BitVec.add_comm]) fun x' hx' => k x' ?_
    exact Clobbers.trans (by clobbers) (hx'.mono (by simp))

def strcpyAddr : Addr := &strcpy#64

theorem strcpy_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (d a : Addr)
    (s : List Byte) (hs : μ.cstring a s) (hra : DataRange a (s.length + 1))
    (hd : RW μ d (s.length + 1)) (hdis : Disjoint d (s.length + 1) a (s.length + 1)) :
    ∀ m i (x : Nat → BitVec 64), s.length - i = m → i < s.length → x 0 = 0 →
    x 10 = d → x 11 = a → x 15 = BitVec.ofNat 64 i → x 14 = (s.getD i 0).setWidth 64 →
    (∀ x', Clobbers x x' [12, 13, 14, 15] →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ.storeList d (s ++ [0]), os⟩) →
    Wp n ⟨&strcpy+0xc#64, x, f, μ.storeList d (s.take i), os⟩
  | 0, i, x, hm, hi, _, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, hm, hi, hx0, h10, h11, h15, h14, k => by
    have hlen : s.length + 1 < 2 ^ 64 := by have := hd.1.lt; omega
    obtain ⟨c, hc, hci⟩ := loadList_get hs.2.1 (i + 1) (by omega)
    have hsp := samePerm_storeList μ d (s.take i)
    have hst := storeList_snoc μ d (s.take i) (s.getD i 0) (s.getD i 0) rfl (by simp; omega)
    have ht : s.take i ++ [s.getD i 0] = s.take (i + 1) := by
      rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [List.length_take, Nat.min_eq_left (by omega), ht] at hst
    have hout : ¬ ((a + BitVec.ofNat 64 (i + 1)) - d).toNat < (s.take (i + 1)).length := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
      unfold Disjoint at hdis; have := hra.lt; have := hd.1.lt
      rcases hdis with h | h <;> bv_omega
    have hc' : (μ.storeList d (s.take (i + 1))) (a + BitVec.ofNat 64 (i + 1)) = some c := by
      rw [storeList_outside _ _ _ _ hout, hc]
    wp_step; wp_step; wp_step; wp_step; wp_step
    rotate_left
    · rw [h11, h15, ofNat_add_one, h10, h14, extractLsb'_setWidth_byte, hst]
      exact ⟨hra.byte (by omega), load_one_some hc',
        can_sub ((samePerm_storeList μ d _).can hs.1) (i + 1) 1 (by omega)⟩
    · rw [h10, h15]; exact (hd.samePerm hsp).byte (by omega)
    rw [h10, h11, h15, h14, ofNat_add_one, extractLsb'_setWidth_byte, hst, load_one hc']
    wp_step
    by_cases hl : i + 1 = s.length
    · have hc0 : c.val = 0 := by
        rw [List.getElem?_append_right (by omega), hl, Nat.sub_self] at hci
        simpa using hci.symm
      rw [if_neg (by rw [Decidable.not_not, hc0]; rfl)]
      wp_step; wp_step; wp_step
      rotate_left
      · rw [h10]; exact (hd.samePerm (samePerm_storeList μ d _)).byte (by omega)
      have hst2 := storeList_snoc μ d (s.take (i + 1)) 0 (BitVec.extractLsb' 0 8 (x 0)) (by rw [hx0]; rfl)
        (by simp; omega)
      rw [List.length_take, Nat.min_eq_left (by omega)] at hst2
      rw [hx0, show BitVec.extractLsb' 0 8 (0 : BitVec 64) = 0#8 from rfl] at hst2
      rw [h10, hst2, hl, List.take_length]
      exact k _ (by clobbers)
    · have hcv : c.val = s.getD (i + 1) 0 := by
        rw [List.getElem?_append_left (by omega)] at hci
        rw [List.getD_eq_getElem?_getD, hci]; rfl
      have hcz : c.val ≠ 0 := by
        rw [hcv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i + 1 < s.length by omega)]
        intro h; exact hs.2.2 (h ▸ List.getElem_mem _)
      rw [if_pos (by rw [setWidth_byte_eq_zero]; exact hcz)]
      refine strcpy_loop n f μ os d a s hs hra hd hdis m (i + 1) _ (by omega) (by omega)
        (by simpa using hx0) (by simpa using h10) (by simpa using h11) (by simp [ofNat_add_one])
        (by simp [hcv]) fun x' hx' => ?_
      simpa using k x' (Clobbers.trans (by clobbers) hx')

theorem strcpy_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (s : List Byte) (hs : μ.cstring (x 11) s) (hra : DataRange (x 11) (s.length + 1))
    (hd : RW μ (x 10) (s.length + 1))
    (hdis : Disjoint (x 10) (s.length + 1) (x 11) (s.length + 1))
    (k : ∀ x', Clobbers x x' [12, 13, 14, 15] →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ.storeList (x 10) (s ++ [0]), os⟩) :
    Wp n ⟨strcpyAddr, x, f, μ, os⟩ := by
  unfold strcpyAddr
  obtain ⟨c, hc, hci⟩ := loadList_get hs.2.1 0 (by omega)
  simp only [BitVec.add_zero] at hc
  wp_step; wp_step
  rotate_left
  · have := hra.byte (i := 0) (by omega); have := cstring_readable hs 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at *
    exact ⟨‹_›, load_one_some hc, ‹_›⟩
  rw [load_one hc]
  by_cases hl : s.length = 0
  · have hs0 : s = [] := List.eq_nil_of_length_eq_zero hl
    subst hs0
    have hc0 : c.val = 0 := by simpa using hci.symm
    rw [if_pos (by rw [hc0]; rfl)]
    wp_step; wp_step
    rotate_left
    · simpa using (hd.byte (i := 0) (by omega))
    have hst := storeList_snoc μ (x 10) [] 0 (BitVec.extractLsb' 0 8 (0 : BitVec 64)) rfl
      (by simp)
    simp only [storeList_nil, List.length_nil, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
      List.nil_append] at hst
    erw [hst]
    wp_step
    simpa using k _ (by clobbers)
  · have hcv : c.val = s.getD 0 0 := by
      rw [List.getElem?_append_left (by omega)] at hci
      rw [List.getD_eq_getElem?_getD, hci]; rfl
    have hcz : c.val ≠ 0 := by
      rw [hcv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 0 < s.length by omega)]
      intro h; exact hs.2.2 (h ▸ List.getElem_mem _)
    rw [if_neg (by rw [setWidth_byte_eq_zero]; exact hcz)]
    wp_step
    rw [show μ = μ.storeList (x 10) (s.take 0) by simp [storeList_nil]]
    refine strcpy_loop n f μ os (x 10) (x 11) s hs hra hd hdis _ 0 _ rfl (by omega)
      (by simpa using hx0) (by simp) (by simp) (by simp) (by simp [hcv]) fun x' hx' => k x' ?_
    exact Clobbers.trans (by clobbers) (hx'.mono (by simp))

end JuicySteak.Image
