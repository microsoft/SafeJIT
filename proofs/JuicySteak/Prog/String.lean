/-
Specs for the string comparisons of `src/libc/string.c`, proven on the binary.
They are safety specs: both arguments are C strings in data memory, and the
result is not described (callers only branch on it).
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

def strcmpAddr : Addr := 0x4000d77c#64

theorem strcmp_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (a b : Addr)
    (sa sb : List Byte) (ha : μ.cstring a sa) (hra : DataRange a (sa.length + 1))
    (hb : μ.cstring b sb) (hrb : DataRange b (sb.length + 1)) :
    ∀ m i (x : Nat → BitVec 64) (c : Cell), sa.length - i = m → i < sa.length → i ≤ sb.length →
    x 0 = 0 → x 10 = a → x 11 = b → x 15 = BitVec.ofNat 64 i →
    μ (a + BitVec.ofNat 64 i) = some c → x 14 = c.val.setWidth 64 →
    (∀ x', Clobbers x x' [10, 11, 12, 13, 14, 15] → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) →
    Wp n ⟨0x4000d794#64, x, f, μ, os⟩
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

def strncmpAddr : Addr := 0x4000d7c8#64

theorem strncmp_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (a b : Addr)
    (sa sb : List Byte) (ha : μ.cstring a sa) (hra : DataRange a (sa.length + 1))
    (hb : μ.cstring b sb) (hrb : DataRange b (sb.length + 1)) (N : Nat) (hN : N < 2 ^ 64) :
    ∀ m i (x : Nat → BitVec 64), N - i = m → i < N → i ≤ sa.length → i ≤ sb.length →
    x 0 = 0 → x 10 = a + BitVec.ofNat 64 i → x 11 = b + BitVec.ofNat 64 i →
    x 12 = a + BitVec.ofNat 64 N →
    (∀ x', Clobbers x x' [10, 11, 12, 13, 14, 15] → Wp n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) →
    Wp n ⟨0x4000d7dc#64, x, f, μ, os⟩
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

end JuicySteak.Image
