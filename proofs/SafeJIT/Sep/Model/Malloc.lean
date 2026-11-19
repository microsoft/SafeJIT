/-
The allocator's model (`src/libc/malloc.c`), shared by the architectures: size
classes, the free lists and bump arena (`allocInv`), and `malloc` blocks
(`mblock`).  The specifications of the code are per architecture
(`Sep/Intf/Malloc` for RV64).
-/
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-! ## Size classes -/

/-- The capacity of class `k`. -/
def ccap (k : Nat) : Nat := if k ≤ 64 then 16 * k else 2048 * 2 ^ (k - 65)
/-- `size_class`'s loop: from class `k` of capacity `c`, double until `n` fits. -/
def bigCls (n c k : Nat) : Nat := if c < n ∧ k < 94 then bigCls n (2 * c) (k + 1) else k
termination_by 94 - k
/-- The class of an `n`-byte request. -/
def mclass (n : Nat) : Nat := if n ≤ 1024 then (n + 15) / 16 else bigCls n 2048 65
/-- The capacity of an `n`-byte request's block. -/
abbrev mcap (n : Nat) : Nat := ccap (mclass n)
omit G in
theorem ccap_big {k : Nat} (h : 64 < k) : ccap k = 2048 * 2 ^ (k - 65) := by
  simp [ccap, show ¬ k ≤ 64 by omega]
omit G in
theorem ccap_succ {k : Nat} (h : 64 < k) : ccap (k + 1) = 2 * ccap k := by
  rw [ccap_big h, ccap_big (by omega), show k + 1 - 65 = (k - 65) + 1 by omega, Nat.pow_succ]
  omega
omit G in
theorem ccap_le {k : Nat} (h : 64 < k) (h' : k ≤ 94) : ccap k ≤ 2 ^ 40 := by
  rw [ccap_big h]
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k - 65 ≤ 29 by omega)
  have e : (2 : Nat) ^ 40 = 2048 * 2 ^ 29 := by decide
  omega
omit G in
theorem ccap_94 : ccap 94 = 2 ^ 40 := by decide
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
omit G in
theorem bigCls_spec (n : Nat) (hn : n ≤ 2 ^ 40) :
    ∀ c k, 64 < k → k ≤ 94 → c = ccap k →
      k ≤ bigCls n c k ∧ bigCls n c k ≤ 94 ∧ n ≤ ccap (bigCls n c k) := by
  intro c k
  induction c, k using bigCls.induct n with
  | case1 c k h ih =>
    intro hk hk' hc
    rw [bigCls, if_pos h]
    have := ih (by omega) (by omega) (by rw [ccap_succ hk, hc])
    omega
  | case2 c k h =>
    intro hk hk' hc
    rw [bigCls, if_neg h]
    refine ⟨Nat.le_refl _, hk', ?_⟩
    by_cases h94 : k = 94
    · subst h94; rw [ccap_94]; exact hn
    · omega
omit G in
theorem bigCls_step {n c k : Nat} (h : c < n) (hk : k < 94) :
    bigCls n c k = bigCls n (2 * c) (k + 1) := by
  rw [bigCls, if_pos ⟨h, hk⟩]
omit G in
theorem bigCls_stop {n c k : Nat} (h : n ≤ c) : bigCls n c k = k := by
  rw [bigCls, if_neg (by omega)]
omit G in
/-- The facts about classes the allocator needs. -/
theorem mclass_spec {n : Nat} (hn : n ≤ 2 ^ 40) :
    mclass n ≤ 94 ∧ n ≤ mcap n ∧ mcap n ≤ 2 ^ 40 ∧ mcap n % 16 = 0 := by
  unfold mcap mclass
  split
  · simp only [ccap]; rw [if_pos (by omega)]; omega
  · obtain ⟨h1, h2, h3⟩ := bigCls_spec n hn 2048 65 (by decide) (by decide) rfl
    refine ⟨h2, h3, ccap_le (by omega) h2, ?_⟩
    rw [ccap_big (by omega), show ∀ m, 2048 * m = 16 * (128 * m) by intro m; omega]
    exact Nat.mul_mod_right _ _
/-! ## `size_class_out`

```
4000c5e0: li   a5,1024           4000c5fc: slli a5,a5,1
          mv   a4,a0                       addi a0,a0,1
          bgeu a5,a0,+0x2c                 bltu a5,a4,4000c5fc
          lui  a5,1; addi a5,a5,-2048      ret
          li   a0,65             4000c60c: addi a4,a0,15
          bgeu a5,a4,+0x38                 srli a0,a4,4; ret
```
-/

/-! ## Bytes -/

omit G in
theorem ofProt_rw : Perm.ofProt 3#64 = rwPerm := rfl
theorem bytesAt_mv {a b : Addr} {p : Perm} {bs : List Byte} (h : a = b) :
    bytesAt a p bs ⊢ bytesAt b p bs := h ▸ .rfl
theorem anyB_cast {a b : Addr} {n m : Nat} (h : a = b) (hn : n = m) :
    anyBytes a n ⊢ anyBytes b m := h ▸ hn ▸ .rfl
theorem bytesAt_replicate_add (a : Addr) (m k : Nat) :
    bytesAt a rwPerm (List.replicate (m + k) 0) ⊣⊢
      bytesAt a rwPerm (List.replicate m 0) ∗
      bytesAt (a + BitVec.ofNat 64 m) rwPerm (List.replicate k 0) := by
  rw [← List.replicate_append_replicate]
  have := bytesQ_append (dq := .own 1) (p := rwPerm) (List.replicate m 0) (List.replicate k 0) a
  simp only [List.length_replicate] at this
  exact this
theorem anyB_of {a : Addr} {n : Nat} {bs : List Byte} (h : bs.length = n) :
    bytesAt a rwPerm bs ⊢ anyBytes a n := by
  iintro H; unfold anyBytes; iexists bs; isplitr; · ipureintro; exact h
  iexact H
theorem anyB_app (a : Addr) (m k : Nat) :
    anyBytes a m ∗ anyBytes (a + BitVec.ofNat 64 m) k ⊢ anyBytes a (m + k) := by
  unfold anyBytes
  iintro ⟨⟨%b1, %h1, H1⟩, ⟨%b2, %h2, H2⟩⟩
  iexists b1 ++ b2
  isplitr; · ipureintro; simp [h1, h2]
  iapply (bytesQ_append b1 b2 a).2
  rw [h1]; iframe H1 H2
theorem word_zero (a : Addr) : bytesAt a rwPerm (List.replicate 8 0) ⊢
    ptsN a (.own 1) rwPerm 8 (0#64 : BitVec (8 * 8)) := by
  rw [ptsN_eq_bytes]; exact .rfl
theorem zeros_any {a : Addr} (n : Nat) : bytesAt a rwPerm (List.replicate n 0) ⊢ anyBytes a n :=
  anyB_of (by simp)
theorem anyB_mv {a b : Addr} {n : Nat} (h : a = b) : anyBytes a n ⊢ anyBytes b n := h ▸ .rfl

theorem anyB_split (a : Addr) (m k : Nat) :
    anyBytes a (m + k) ⊢ anyBytes a m ∗ anyBytes (a + BitVec.ofNat 64 m) k := by
  unfold anyBytes
  iintro ⟨%bs, %h, H⟩
  ihave ⟨H1, H2⟩ := (bytesQ_split bs m a).1 $$ H
  isplitl [H1]
  · iexists bs.take m; isplitr; · ipureintro; simp; omega
    iexact H1
  · iexists bs.drop m; isplitr; · ipureintro; simp; omega
    rw [show min m bs.length = m by omega]; iexact H2

theorem anyB_word (a : Addr) (k : Nat) :
    anyBytes a (8 + k) ⊢ (∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w) ∗
      anyBytes (a + 8#64) k := by
  iintro H
  ihave ⟨H1, H2⟩ := anyB_split a 8 k $$ H
  isplitl [H1]
  · unfold anyBytes
    icases H1 with ⟨%bs, %h, H1⟩
    obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) h
    iexists w; rw [ptsN_eq_bytes, hw]; iexact H1
  · iexact H2

theorem zero_word (a : Addr) {w : BitVec (8 * 8)} (hw : w = 0) : ptsN a (.own 1) rwPerm 8 w ⊢
    bytesAt a rwPerm (List.replicate 8 0) := by
  subst hw; rw [ptsN_eq_bytes]; exact .rfl

/-- Carve a block of capacity `r ≥ n` (plus its header) off the front of `L ≥ r + 16`
zero bytes. -/
theorem carve (c : Addr) (n r L : Nat) (hn : n ≤ r) (hL : r + 16 ≤ L) :
    bytesAt c rwPerm (List.replicate L 0) ⊢
      ptsN c (.own 1) rwPerm 8 0 ∗ anyBytes (c + 8) 8 ∗
      bytesAt (c + 16) rwPerm (List.replicate n 0) ∗
      anyBytes (c + 16 + BitVec.ofNat 64 n) (r - n) ∗
      bytesAt (c + BitVec.ofNat 64 (r + 16)) rwPerm (List.replicate (L - (r + 16)) 0) := by
  rw [show L = 8 + (8 + (n + ((r - n) + (L - (r + 16))))) by omega]
  refine (bytesAt_replicate_add _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; exact .rfl
  refine (bytesAt_replicate_add _ _ _).1.trans (sep_mono ?_ ?_)
  · exact zeros_any _
  refine (bytesAt_replicate_add _ _ _).1.trans (sep_mono ?_ ?_)
  · exact bytesAt_mv (by bv_omega)
  refine (bytesAt_replicate_add _ _ _).1.trans (sep_mono ?_ ?_)
  · exact (zeros_any _).trans (anyB_mv (by bv_omega))
  rw [show 8 + (8 + (n + (r - n + (L - (r + 16))))) - (r + 16) = L - (r + 16) by omega]
  refine bytesAt_mv ?_
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-! ## The allocator's state -/

variable [Ly : Layout]


/-- The allocator's globals. -/
abbrev curAddr : Addr := Ly.cur
abbrev endAddr : Addr := Ly.end_
abbrev binsAddr : Addr := Ly.bins
/-- The free list of class `k` from `h`: blocks `p` with their header (the link) and
`ccap k` bytes. -/
def freeL (k : Nat) : Addr → List Addr → IP
  | h, [] => iprop(⌜h = 0⌝)
  | h, p :: l => iprop(⌜h = p ∧ p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + ccap k < 2 ^ 64⌝ ∗
      ∃ nx : Addr, ptsN (p - 16) (.own 1) rwPerm 8 nx ∗ anyBytes (p - 8) 8 ∗
        anyBytes p (ccap k) ∗ freeL k nx l)
/-- `bins[k]` and its free list. -/
def binAt (k : Nat) : IP := iprop(∃ (h : Addr) (l : List Addr),
  ptsN (binsAddr + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 h ∗ freeL k h l)
/-- `bins[k]`, …, `bins[k + m - 1]`. -/
def binsFrom (k : Nat) : Nat → IP
  | 0 => iprop(emp)
  | m + 1 => iprop(binAt k ∗ binsFrom (k + 1) m)
/-- The bump arena: globals `cur = c`, `end = e` and the free zero bytes `[c, e)`. -/
def arenaInv : IP := iprop(∃ c e : Addr,
  ptsN curAddr (.own 1) rwPerm 8 c ∗ ptsN endAddr (.own 1) rwPerm 8 e ∗
  ⌜c.toNat ≤ e.toNat ∧ c.toNat % 16 = 0⌝ ∗
  bytesAt c rwPerm (List.replicate (e.toNat - c.toNat) 0))
/-- The allocator: the arena and the 95 free lists. -/
def allocInv : IP := iprop(arenaInv ∗ binsFrom 0 95)
/-- The padding of an `n`-byte block at `p`: the header's second word and the bytes
past `n` up to the class capacity. -/
def mpad (p : Addr) (n : Nat) : IP :=
  iprop(⌜n ≤ 2 ^ 40 ∧ p.toNat + mcap n < 2 ^ 64⌝ ∗ anyBytes (p - 8) 8 ∗
    anyBytes (p + BitVec.ofNat 64 n) (mcap n - n))
/-- A `malloc` block at `p` of `n` bytes holding `bs`, with its header and padding. -/
def mblock (p : Addr) (n : Nat) (bs : List Byte) : IP :=
  iprop(⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + n < 2 ^ 64 ∧ bs.length = n⌝ ∗
    ptsN (p - 16) (.own 1) rwPerm 8 (BitVec.ofNat _ n) ∗ mpad p n ∗ bytesAt p rwPerm bs)
theorem binsFrom_get : ∀ (m j k : Nat), j ≤ k → k < j + m →
    binsFrom j m ⊢ binAt k ∗ (binAt k -∗ binsFrom j m)
  | 0, _, _, _, h => absurd h (by omega)
  | m + 1, j, k, h1, h2 => by
    simp only [binsFrom]
    by_cases hk : k = j
    · subst hk
      iintro ⟨Hb, Hr⟩
      iframe Hb
      iintro Hb; iframe Hb Hr
    · iintro ⟨Hb, Hr⟩
      ihave ⟨Hk, Hw⟩ := binsFrom_get m (j + 1) k (by omega) (by omega) $$ Hr
      iframe Hk
      iintro Hk
      iframe Hb
      iapply Hw $$ Hk
theorem binsFrom_zero : ∀ (m j : Nat),
    bytesAt (binsAddr + BitVec.ofNat 64 (8 * j)) rwPerm (List.replicate (8 * m) 0) ⊢ binsFrom j m
  | 0, _ => by simp only [binsFrom]; iintro -; iempintro
  | m + 1, j => by
    simp only [binsFrom]
    rw [show 8 * (m + 1) = 8 + 8 * m by omega]
    iintro H
    ihave ⟨H1, H2⟩ := (bytesAt_replicate_add _ 8 (8 * m)).1 $$ H
    isplitl [H1]
    · unfold binAt; iexists 0, []
      isplitl [H1]; · iapply word_zero $$ H1
      simp only [freeL]; ipureintro; first | rfl | trivial
    · iapply binsFrom_zero m (j + 1)
      iapply bytesAt_mv _ $$ H2
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
/-- The allocator's initial state, from the zeroed `.bss`. -/
theorem allocInv_boot :
    ptsN curAddr (.own 1) rwPerm 8 (0#64 : BitVec (8 * 8)) ∗ ptsN endAddr (.own 1) rwPerm 8 (0#64 : BitVec (8 * 8)) ∗
      bytesAt binsAddr rwPerm (List.replicate 760 0) ⊢ allocInv := by
  iintro ⟨Hc, He, Hb⟩
  unfold allocInv arenaInv
  isplitl [Hc He]
  · iexists 0, 0
    iframe Hc He
    isplitl []; · ipureintro; decide
    simp only [Nat.sub_self, List.replicate_zero, bytesQ_nil]; iempintro
  · iapply binsFrom_zero 95 0
    iapply bytesAt_mv _ $$ Hb
    simp

/-- Assemble a block from its header, padding and contents. -/
theorem mblock_mk (p : Addr) (n : Nat) (w : BitVec (8 * 8)) (hw : w = BitVec.ofNat _ n)
    (h : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ n ≤ 2 ^ 40 ∧ p.toNat + mcap n < 2 ^ 64) :
    ptsN (p - 16) (.own 1) rwPerm 8 w ∗ anyBytes (p - 8) 8 ∗
      bytesAt p rwPerm (List.replicate n 0) ∗ anyBytes (p + BitVec.ofNat 64 n) (mcap n - n) ⊢
      mblock p n (List.replicate n 0) := by
  have := (mclass_spec h.2.2.1).2.1
  subst hw
  iintro ⟨Hh, H8, Hb, Hp⟩
  unfold mblock mpad
  iframe Hh Hb
  isplitr; · ipureintro; simp; omega
  iframe H8 Hp; ipureintro; exact ⟨h.2.2.1, h.2.2.2⟩

/-- `cap` zero bytes as an `n`-byte block's contents and padding. -/
theorem zeros_mblock (p : Addr) (n : Nat) (hn : n ≤ 2 ^ 40) :
    bytesAt p rwPerm (List.replicate (mcap n) 0) ⊢
      bytesAt p rwPerm (List.replicate n 0) ∗ anyBytes (p + BitVec.ofNat 64 n) (mcap n - n) := by
  have := (mclass_spec hn).2.1
  rw [show mcap n = n + (mcap n - n) by omega]
  refine (bytesAt_replicate_add _ _ _).1.trans (sep_mono .rfl ?_)
  rw [show n + (mcap n - n) - n = mcap n - n by omega]
  exact zeros_any _

theorem arenaInv_open : arenaInv ⊢ ∃ c e : Addr,
    ptsN curAddr (.own 1) rwPerm 8 c ∗ ptsN endAddr (.own 1) rwPerm 8 e ∗
    ⌜c.toNat ≤ e.toNat ∧ c.toNat % 16 = 0⌝ ∗
    bytesAt c rwPerm (List.replicate (e.toNat - c.toNat) 0) := .rfl

theorem arenaInv_intro {c e a : Addr} {L : Nat} (ha : a = c) (hL : L = e.toNat - c.toNat)
    (hle : c.toNat ≤ e.toNat) (hal : c.toNat % 16 = 0) :
    ptsN curAddr (.own 1) rwPerm 8 c ∗ ptsN endAddr (.own 1) rwPerm 8 e ∗
      bytesAt a rwPerm (List.replicate L 0) ⊢ arenaInv := by
  rw [ha, hL]
  iintro ⟨Hc, He, Hb⟩
  unfold arenaInv
  iexists c, e
  iframe Hc He Hb
  ipureintro; exact ⟨hle, hal⟩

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

end SafeJIT.Sep
