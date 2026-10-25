/-
Function specifications for code in the `juicy` image.

A function is specified CPS-style: `Wp n post → Wp n pre`, where `pre` is the
entry state and `post` the (literal) return state.  The precondition's facts
are hypotheses of the theorem.
-/
import JuicySteak.Prog.Tactic

namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-- `[a, a+n)` lies in the data address range of the bridge (`DataAddr`). -/
def DataRange (a : Addr) (n : Nat) : Prop :=
  0x40000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x00F0000000000000

/-- `[a, a+n)` is ordinary readable and writable data memory. -/
def RW (μ : Mem) (a : Addr) (n : Nat) : Prop :=
  DataRange a n ∧ μ.readable a n ∧ μ.writable a n

theorem DataRange.byte {a : Addr} {n : Nat} (h : DataRange a n) {i : Nat} (hi : i < n) :
    DataAddr (a + BitVec.ofNat 64 i) 1 := by
  unfold DataRange at h; unfold DataAddr
  refine ⟨by simp, ?_, ?_⟩ <;> bv_omega

theorem RW.samePerm {μ μ' : Mem} {a : Addr} {n : Nat} (h : SamePerm μ μ') (hr : RW μ a n) :
    RW μ' a n := ⟨hr.1, h.can hr.2.1, h.can hr.2.2⟩

theorem RW.byte {μ : Mem} {a : Addr} {n : Nat} (h : RW μ a n) {i : Nat} (hi : i < n) :
    DataAddr (a + BitVec.ofNat 64 i) 1 ∧ μ.readable (a + BitVec.ofNat 64 i) 1 ∧
      μ.writable (a + BitVec.ofNat 64 i) 1 :=
  ⟨h.1.byte hi, can_sub h.2.1 i 1 (by omega), can_sub h.2.2 i 1 (by omega)⟩

theorem add_ofNat_add_one (d : Addr) (i : Nat) :
    d + BitVec.ofNat 64 i + 1#64 = d + BitVec.ofNat 64 (i + 1) := ofNat_add_ofNat d i 1

theorem add_ofNat_inj (d : Addr) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    d + BitVec.ofNat 64 i = d + BitVec.ofNat 64 j ↔ i = j := by
  constructor
  · intro h; have := congrArg BitVec.toNat h
    simp [BitVec.toNat_add] at this; omega
  · rintro rfl; rfl

/-! ## `memset` (`src/libc/string.c`)

```
4000d6f8: andi a1,a1,255      4000d708: sb   a1,0(a5)
          addi a5,a0,0                  addi a5,a5,1
          add  a4,a2,a0                 bne  a5,a4,4000d708
          beq  a2,zero,4000d714 4000d714: jalr zero,0(ra)
```
-/

def memsetAddr : Addr := 0x4000d6f8#64

theorem memset_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (d : Addr) (len : Nat)
    (hd : RW μ d len) : ∀ m i (x : Nat → BitVec 64), len - i = m → i < len → x 0 = 0 →
    x 15 = d + BitVec.ofNat 64 i → x 14 = d + BitVec.ofNat 64 len →
    Wp n ⟨x 1 &&& ~~~1#64, updX x 15 (d + BitVec.ofNat 64 len), f,
      μ.storeList d (List.replicate len ((x 11).extractLsb' 0 8)), os⟩ →
    Wp n ⟨0x4000d708#64, x, f, μ.storeList d (List.replicate i ((x 11).extractLsb' 0 8)), os⟩
  | 0, i, x, hm, hi, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, hm, hi, hx0, h15, h14, k => by
    have hlen : len < 2 ^ 64 := by have := hd.1.2; omega
    wp_step; wp_step; wp_step
    rotate_left
    · rw [h15]; exact (hd.samePerm (samePerm_storeList _ _ _)).byte hi
    rw [h15, h14, add_ofNat_add_one, storeList_replicate_succ _ _ _ _ _ rfl (by omega)]
    by_cases hl : i + 1 = len
    · rw [if_neg (by simp [hl])]
      wp_step
      subst hl; simpa [updX_updX_same] using k
    · rw [if_pos (by rw [add_ofNat_inj d (by omega) hlen]; exact hl)]
      have := memset_loop n f μ os d len hd m (i + 1) (updX x 15 (d + BitVec.ofNat 64 (i + 1)))
        (by omega) (by omega) (by simpa using hx0) (by simp) (by simpa using h14)
        (by simpa [updX_updX_same] using k)
      simpa using this

theorem memset_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hd : RW μ (x 10) (x 12).toNat)
    (k : Wp n ⟨x 1 &&& ~~~1#64,
      updX (updX (updX x 11 (x 11 &&& 255#64)) 15 (x 12 + x 10)) 14 (x 12 + x 10), f,
      μ.storeList (x 10) (List.replicate (x 12).toNat ((x 11).extractLsb' 0 8)), os⟩) :
    Wp n ⟨memsetAddr, x, f, μ, os⟩ := by
  unfold memsetAddr
  wp_step; wp_step; wp_step; wp_step
  by_cases h0 : x 12 = 0
  · rw [if_pos h0]
    wp_step
    rw [h0, show (0 : BitVec 64).toNat = 0 from rfl, List.replicate_zero, storeList_nil] at k
    simpa [h0] using k
  · rw [if_neg h0]
    have hlen : 0 < (x 12).toNat := by
      rcases Nat.eq_zero_or_pos (x 12).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
      · exact h
    have hc : (x 11 &&& 255#64).extractLsb' 0 8 = (x 11).extractLsb' 0 8 := by bv_decide
    have hx : updX (updX (updX (updX x 11 (x 11 &&& 255#64)) 15 (x 10)) 14 (x 12 + x 10)) 15
        (x 10 + x 12) =
        updX (updX (updX x 11 (x 11 &&& 255#64)) 15 (x 12 + x 10)) 14 (x 12 + x 10) := by
      funext j; simp only [updX]
      by_cases j15 : j = 15
      · subst j15; simp [BitVec.add_comm]
      · simp [j15]
    have := memset_loop n f μ os (x 10) (x 12).toNat hd _ 0
      (updX (updX (updX x 11 (x 11 &&& 255#64)) 15 (x 10)) 14 (x 12 + x 10)) rfl hlen
      (by simpa using hx0) (by simp) (by simp [BitVec.add_comm])
      (by simpa [hx, hc] using k)
    rw [List.replicate_zero, storeList_nil] at this
    exact this

end JuicySteak.Image
