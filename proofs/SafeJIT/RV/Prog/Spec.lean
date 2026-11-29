/-
Function specifications for code in the `safejit` image.

A function is specified CPS-style: `Wp n post → Wp n pre`, where `pre` is the
entry state and `post` the (literal) return state.  The precondition's facts
are hypotheses of the theorem.
-/
import SafeJIT.RV.Prog.Tactic
import SafeJIT.Proc.MemFacts

namespace SafeJIT.Image

variable {ok : List Proc.Byte → Prop}
open SafeJIT.Proc Mem

/-- `x'` agrees with `x` outside the registers `rs`: the calling convention's
view of a call that may clobber `rs`. -/
def Clobbers (x x' : Nat → BitVec 64) (rs : List Nat) : Prop := ∀ j, j ∉ rs → x' j = x j

theorem ite_eq_of {α : Sort _} {c : Prop} [Decidable c] {a b r : α} (h1 : c → a = r)
    (h2 : ¬c → b = r) : (if c then a else b) = r := by
  by_cases hc : c
  · rw [if_pos hc]; exact h1 hc
  · rw [if_neg hc]; exact h2 hc

/-- Prove `Clobbers x (updX … x …) rs` by evaluating the updates. -/
macro "clobbers" : tactic => `(tactic| (
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  simp [updX, hj, BitVec.add_assoc]
  all_goals repeat' (first
    | contradiction
    | with_reducible rfl
    | (refine ite_eq_of (fun h => ?_) (fun h => ?_); try subst h))))

theorem Clobbers.trans {x y z : Nat → BitVec 64} {rs : List Nat} (h₁ : Clobbers x y rs)
    (h₂ : Clobbers y z rs) : Clobbers x z rs := fun j hj => (h₂ j hj).trans (h₁ j hj)

theorem Clobbers.mono {x y : Nat → BitVec 64} {rs rs' : List Nat} (h : Clobbers x y rs)
    (hs : ∀ j, j ∈ rs → j ∈ rs') : Clobbers x y rs' := fun j hj => h j fun h' => hj (hs j h')

theorem setWidth_byte_eq_zero (b : BitVec 8) : b.setWidth 64 = 0 ↔ b = 0 := by
  constructor <;> intro h <;> bv_decide

/-- `[a, a+n)` lies in one main-memory region of the bridge (`DataAddr`). -/
def DataRange (a : Addr) (n : Nat) : Prop :=
  a.toNat + n ≤ 0x2000000 ∨ (0x20C0000 ≤ a.toNat ∧ a.toNat + n ≤ 0x00F0000000000000)

theorem DataRange.lt {a : Addr} {n : Nat} (h : DataRange a n) : a.toNat + n < 2 ^ 64 := by
  rcases h with h | h <;> omega

/-- `[a, a+n)` is ordinary readable and writable data memory. -/
def RW (μ : Mem) (a : Addr) (n : Nat) : Prop :=
  DataRange a n ∧ μ.readable a n ∧ μ.writable a n

theorem DataRange.byte {a : Addr} {n : Nat} (h : DataRange a n) {i : Nat} (hi : i < n) :
    DataAddr (a + BitVec.ofNat 64 i) 1 := by
  unfold DataAddr
  refine ⟨by simp, ?_⟩
  rcases h with h | h
  · exact .inl ⟨by bv_omega, by bv_omega⟩
  · exact .inr ⟨by bv_omega, by bv_omega⟩

theorem RW.samePerm {μ μ' : Mem} {a : Addr} {n : Nat} (h : SamePerm μ μ') (hr : RW μ a n) :
    RW μ' a n := ⟨hr.1, h.can hr.2.1, h.can hr.2.2⟩

theorem RW.byte {μ : Mem} {a : Addr} {n : Nat} (h : RW μ a n) {i : Nat} (hi : i < n) :
    DataAddr (a + BitVec.ofNat 64 i) 1 ∧ μ.readable (a + BitVec.ofNat 64 i) 1 ∧
      μ.writable (a + BitVec.ofNat 64 i) 1 :=
  ⟨h.1.byte hi, can_sub h.2.1 i 1 (by omega), can_sub h.2.2 i 1 (by omega)⟩

theorem ofNat_add_one (i : Nat) : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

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

def memsetAddr : Addr := &memset#64

theorem memset_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (d : Addr) (len : Nat)
    (hd : RW μ d len) : ∀ m i (x : Nat → BitVec 64), len - i = m → i < len → x 0 = 0 →
    x 15 = d + BitVec.ofNat 64 i → x 14 = d + BitVec.ofNat 64 len →
    Wp ok n ⟨x 1 &&& ~~~1#64, updX x 15 (d + BitVec.ofNat 64 len), f,
      μ.storeList d (List.replicate len ((x 11).extractLsb' 0 8)), os⟩ →
    Wp ok n ⟨&memset+0x10#64, x, f, μ.storeList d (List.replicate i ((x 11).extractLsb' 0 8)), os⟩
  | 0, i, x, hm, hi, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, hm, hi, hx0, h15, h14, k => by
    have hlen : len < 2 ^ 64 := by have := hd.1.lt; omega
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
    (k : Wp ok n ⟨x 1 &&& ~~~1#64,
      updX (updX (updX x 11 (x 11 &&& 255#64)) 15 (x 12 + x 10)) 14 (x 12 + x 10), f,
      μ.storeList (x 10) (List.replicate (x 12).toNat ((x 11).extractLsb' 0 8)), os⟩) :
    Wp ok n ⟨memsetAddr, x, f, μ, os⟩ := by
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

/-- `memset` in calling-convention form. -/
theorem memset_spec' (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hd : RW μ (x 10) (x 12).toNat)
    (k : ∀ x', Clobbers x x' [11, 14, 15] →
      Wp ok n ⟨x 1 &&& ~~~1#64, x', f,
        μ.storeList (x 10) (List.replicate (x 12).toNat ((x 11).extractLsb' 0 8)), os⟩) :
    Wp ok n ⟨memsetAddr, x, f, μ, os⟩ :=
  memset_spec n x f μ os hx0 hd (k _ (by clobbers))

/-! ## `strlen` (`src/libc/string.c`)

```
4000d754: lbu  a5,0(a0)       4000d764: addi a0,a0,1
          addi a4,a0,0                  add  a5,a4,a0
          addi a0,zero,0                lbu  a5,0(a5)
          beq  a5,zero,4000d778         bne  a5,zero,4000d764
                                        jalr zero,0(ra)
                              4000d778: jalr zero,0(ra)
```
-/

def strlenAddr : Addr := &strlen#64

theorem strlen_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (a : Addr)
    (s : List Byte) (hs : μ.cstring a s) (hr : DataRange a (s.length + 1)) :
    ∀ m i (x : Nat → BitVec 64), s.length - i = m → i < s.length → x 0 = 0 → x 14 = a →
    x 10 = BitVec.ofNat 64 i →
    (∀ x', Clobbers x x' [10, 15] → x' 10 = BitVec.ofNat 64 s.length →
      Wp ok n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) →
    Wp ok n ⟨&strlen+0x10#64, x, f, μ, os⟩
  | 0, i, x, hm, hi, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, hm, hi, hx0, h14, h10, k => by
    obtain ⟨c, hc, hc0⟩ := cstring_byte hs (i + 1) (by omega)
    have haddr : x 14 + (x 10 + 1#64) = a + BitVec.ofNat 64 (i + 1) := by
      rw [h14, h10, ← ofNat_add_ofNat, BitVec.add_assoc]
    wp_step; wp_step; wp_step; wp_step
    rotate_left
    · rw [haddr]
      exact ⟨hr.byte (by omega), load_one_some hc, cstring_readable hs _ (by omega)⟩
    rw [haddr, load_one hc]
    by_cases hl : i + 1 = s.length
    · rw [if_neg (by rw [Decidable.not_not, setWidth_byte_eq_zero]; exact hc0.mpr hl)]
      wp_step
      refine k _ (by clobbers) ?_
      simp [h10, ← hl, ofNat_add_one]
    · rw [if_pos (by rw [setWidth_byte_eq_zero]; exact fun h => hl (hc0.mp h))]
      refine strlen_loop n f μ os a s hs hr m (i + 1) _ (by omega) (by omega) (by simpa using hx0)
        (by simpa using h14) (by simp [h10, ofNat_add_one]) fun x' hx' h10' => ?_
      simpa using k x' (Clobbers.trans (by clobbers) hx') h10'

theorem strlen_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (s : List Byte) (hs : μ.cstring (x 10) s) (hr : DataRange (x 10) (s.length + 1))
    (k : ∀ x', Clobbers x x' [10, 14, 15] → x' 10 = BitVec.ofNat 64 s.length →
      Wp ok n ⟨x 1 &&& ~~~1#64, x', f, μ, os⟩) :
    Wp ok n ⟨strlenAddr, x, f, μ, os⟩ := by
  unfold strlenAddr
  obtain ⟨c, hc, hc0⟩ := cstring_byte hs 0 (by omega)
  simp only [BitVec.add_zero] at hc
  wp_step; wp_step; wp_step; wp_step
  rotate_left
  · have := hr.byte (i := 0) (by omega); have := cstring_readable hs 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at *
    exact ⟨‹_›, load_one_some hc, ‹_›⟩
  rw [load_one hc]
  by_cases hl : s.length = 0
  · rw [if_pos (by rw [setWidth_byte_eq_zero]; exact hc0.mpr hl.symm)]
    wp_step
    exact k _ (by clobbers) (by simp [hl])
  · rw [if_neg (by rw [setWidth_byte_eq_zero]; exact fun h => hl (hc0.mp h).symm)]
    refine strlen_loop n f μ os (x 10) s hs hr _ 0 _ rfl (by omega) (by simpa using hx0)
      (by simp) (by simp) fun x' hx' h10' => ?_
    refine k x' (Clobbers.trans ?_ (hx'.mono (by simp))) h10'
    clobbers

theorem add_one_sub_one (a : Addr) : a + 1#64 + 18446744073709551615#64 = a := by bv_decide

theorem extractLsb'_setWidth_byte (b : BitVec 8) : (b.setWidth 64).extractLsb' 0 8 = b := by
  bv_decide

/-- `[a, a+n)` and `[b, b+n)` do not overlap. -/
def Disjoint (a : Addr) (m : Nat) (b : Addr) (n : Nat) : Prop :=
  a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat

/-! ## `memcpy` (`src/libc/string.c`)

```
4000d688: beq  a2,zero,4000d6a8   4000d694: lbu  a4,0(a1)
          addi a5,a0,0                      addi a1,a1,1
          add  a2,a1,a2                     addi a5,a5,1
                                            sb   a4,-1(a5)
                                            bne  a1,a2,4000d694
                                  4000d6a8: jalr zero,0(ra)
```
-/

def memcpyAddr : Addr := &memcpy#64

theorem memcpy_loop (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (d s : Addr)
    (bs : List Byte) (hs : μ.loadList s bs.length = some bs) (hsr : DataRange s bs.length)
    (hsr' : μ.readable s bs.length) (hd : RW μ d bs.length) (hdis : Disjoint d bs.length s bs.length) :
    ∀ m i (x : Nat → BitVec 64), bs.length - i = m → i < bs.length → x 0 = 0 →
    x 11 = s + BitVec.ofNat 64 i → x 15 = d + BitVec.ofNat 64 i →
    x 12 = s + BitVec.ofNat 64 bs.length →
    (∀ x', Clobbers x x' [11, 14, 15] → Wp ok n ⟨x 1 &&& ~~~1#64, x', f, μ.storeList d bs, os⟩) →
    Wp ok n ⟨&memcpy+0xc#64, x, f, μ.storeList d (bs.take i), os⟩
  | 0, i, x, hm, hi, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, i, x, hm, hi, hx0, h11, h15, h12, k => by
    have hlen : bs.length < 2 ^ 64 := by have := hd.1.lt; omega
    have hout : ¬ ((s + BitVec.ofNat 64 i) - d).toNat < (bs.take i).length := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
      unfold Disjoint at hdis; have := hsr.lt; have := hd.1.lt
      rcases hdis with h | h <;> bv_omega
    obtain ⟨c, hc, hci⟩ := loadList_get hs i hi
    have hc' : (μ.storeList d (bs.take i)) (s + BitVec.ofNat 64 i) = some c := by
      rw [storeList_outside _ _ _ _ hout, hc]
    have hsp := samePerm_storeList μ d (bs.take i)
    have hst := storeList_snoc μ d (bs.take i) c.val c.val rfl (by simp; omega)
    have ht : bs.take i ++ [c.val] = bs.take (i + 1) := by rw [List.take_add_one, hci]; rfl
    rw [List.length_take, Nat.min_eq_left (by omega), ht] at hst
    wp_step; wp_step; wp_step; wp_step; wp_step
    rotate_left
    · rw [h15, add_one_sub_one]; exact (hd.samePerm hsp).byte hi
    · rw [h11]; exact ⟨hsr.byte hi, load_one_some hc', can_sub (hsp.can hsr') i 1 (by omega)⟩
    rw [h11, h15, add_one_sub_one, load_one hc', extractLsb'_setWidth_byte, hst,
      h12, add_ofNat_add_one]
    by_cases hl : i + 1 = bs.length
    · rw [if_neg (by simp [hl])]
      wp_step
      rw [hl, List.take_length]
      exact k _ (by clobbers)
    · rw [if_pos (by rw [add_ofNat_inj s (by omega) hlen]; exact hl)]
      refine memcpy_loop n f μ os d s bs hs hsr hsr' hd hdis m (i + 1) _ (by omega) (by omega)
        (by simpa using hx0) (by simp [add_ofNat_add_one]) (by simp [add_ofNat_add_one])
        (by simpa using h12) fun x' hx' => ?_
      simpa using k x' (Clobbers.trans (by clobbers) hx')

theorem memcpy_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (bs : List Byte) (hlen : bs.length = (x 12).toNat)
    (hs : μ.loadList (x 11) bs.length = some bs) (hsr : DataRange (x 11) bs.length)
    (hsr' : μ.readable (x 11) bs.length) (hd : RW μ (x 10) bs.length)
    (hdis : Disjoint (x 10) bs.length (x 11) bs.length)
    (k : ∀ x', Clobbers x x' [11, 12, 14, 15] →
      Wp ok n ⟨x 1 &&& ~~~1#64, x', f, μ.storeList (x 10) bs, os⟩) :
    Wp ok n ⟨memcpyAddr, x, f, μ, os⟩ := by
  unfold memcpyAddr
  wp_step
  by_cases h0 : x 12 = 0
  · rw [if_pos h0]
    wp_step
    have : bs = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
    subst this
    simpa [storeList_nil] using k _ (by clobbers)
  · rw [if_neg h0]
    wp_step; wp_step
    have hpos : 0 < bs.length := by
      rw [hlen]; rcases Nat.eq_zero_or_pos (x 12).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
      · exact h
    rw [show μ = μ.storeList (x 10) (bs.take 0) by simp [storeList_nil]]
    refine memcpy_loop n f μ os (x 10) (x 11) bs hs hsr hsr' hd hdis _ 0 _ rfl hpos
      (by simpa using hx0) (by simp) (by simp) (by simp [hlen]) fun x' hx' => k x' ?_
    exact Clobbers.trans (by clobbers) (hx'.mono (by simp))

/-! ## `_Exit` (`src/libc/syscall.c`)

`exit_group(a0)` in a loop; the kernel never returns.
-/

def exitAddr : Addr := &_Exit#64

theorem exit_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0) :
    Wp ok n ⟨exitAddr, x, f, μ, os⟩ := by
  unfold exitAddr
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wp_step
  · exact ⟨_, by simp [sysStep, Sys.nr_exit_group]; rfl⟩
  · intro r μ' os' h; simp [sysStep, Sys.nr_exit_group] at h

end SafeJIT.Image
