/-
The size-class allocator of `src/libc/malloc.c` in separation logic.

`malloc(n)` hands out a 16-byte-aligned block whose 16-byte header holds `n`.
The block's capacity is that of `n`'s class (`mcap n`: `n` rounded up to 16
bytes up to 1 KiB, the next power of two above).  `free` pushes the block on
its class's list in `bins` (linked through the header); `malloc` pops from that
list (zeroing the block) or carves from an arena `[cur, end)` obtained by
`mmap` (requests above 64 MiB get their own mapping).

`allocInv` owns `cur`, `end`, the zero-filled arena and every free list; an
allocated block `mblock` owns its header, its contents and its padding up to the
class capacity (`mpad`), which is exactly what `free` gives back.
-/
import SafeJIT.Sep.LibcSys

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Registers a call may change. -/
def callerSaved : List Nat := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

omit G in
/-- After a call that clobbers `rs`, the register file as updates of the old one. -/
theorem clobbers_eq {x x' : Nat → BitVec 64} {rs : List Nat} (h : Clobbers x x' rs) (h0 : 0 ∉ rs) :
    x' = rs.foldl (fun y j => updX y j (x' j)) x := by
  have key : ∀ (l : List Nat) (y : Nat → BitVec 64) i, 0 ∉ l →
      l.foldl (fun y j => updX y j (x' j)) y i = if i ∈ l then x' i else y i := by
    intro l; induction l with
    | nil => intro y i _; simp
    | cons j l ih =>
      intro y i hl
      simp only [List.mem_cons, not_or] at hl
      simp only [List.foldl, ih _ _ hl.2, List.mem_cons]
      by_cases hi : i ∈ l
      · simp [hi]
      · by_cases hj : i = j
        · subst hj; simp [updX, Ne.symm hl.1]
        · simp [hi, hj, updX]
  funext i
  rw [key _ _ _ h0]
  split
  · rfl
  · exact h i ‹_›

abbrev curAddr : Addr := &cur#64
abbrev endAddr : Addr := &«end»#64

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

set_option maxHeartbeats 2000000 in
theorem sc_loop (f : Nat → BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 40) (Φ : Byte → IP) :
    ∀ (d k : Nat) (x : Nat → BitVec 64), d = 94 - k → 64 < k → k ≤ 94 → ccap k < n → x 0 = 0 →
    (x 15).toNat = ccap k → (x 10).toNat = k → (x 14).toNat = n →
    ⊢ textCode -∗ (∀ x', ⌜Clobbers x x' [10, 15] ∧ x' 10 = BitVec.ofNat 64 (bigCls n (ccap k) k)⌝ -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&size_class_out+0x1c#64, x, f⟩) {{ Φ }}
  | d, k, x, hd, hk, hk', hc, hx0, h15, h10, h14 => by
    have hk94 : k < 94 := by
      refine Nat.lt_of_le_of_ne hk' fun h' => ?_
      subst h'; rw [ccap_94] at hc; omega
    have hcl := ccap_le hk (by omega)
    iintro #Hc K
    sl_step Hc; sl_step Hc; sl_step Hc
    have e15 : (x 15 <<< 1#6 : BitVec 64) = BitVec.ofNat 64 (ccap (k + 1)) := by
      rw [ccap_succ hk]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, h15, Nat.shiftLeft_eq]; omega
    have e10 : x 10 + 1#64 = BitVec.ofNat 64 (k + 1) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, h10] <;> omega
    rw [e15, e10]
    have hstep := bigCls_step (n := n) hc hk94
    rw [← ccap_succ hk] at hstep
    have hc1 := ccap_le (k := k + 1) (by omega) (by omega)
    by_cases hlt : ccap (k + 1) < n
    · rw [if_pos (by rw [BitVec.lt_def]; simp [h14]; omega)]
      have IH := sc_loop f n hn Φ (94 - (k + 1)) (k + 1)
        (updX (updX x 15 (BitVec.ofNat 64 (ccap (k + 1)))) 10 (BitVec.ofNat 64 (k + 1))) rfl
        (by omega) (by omega) hlt (by simpa using hx0)
        (by simp; omega)
        (by simp; omega) (by simpa using h14)
      simp (disch := decide) only [updX_ne] at IH
      iapply IH $$ Hc
      iintro %x' ⟨%hcl', %hx'⟩
      iapply K
      ipureintro
      refine ⟨Clobbers.trans (by clobbers) hcl', by rw [hx', hstep]⟩
    · rw [if_neg (by rw [BitVec.lt_def]; simp [h14]; omega)]
      sl_step Hc
      iapply K
      ipureintro
      refine ⟨by clobbers, ?_⟩
      sl_simp
      rw [hstep, bigCls_stop (by omega)]
termination_by d => d
decreasing_by omega

set_option maxHeartbeats 2000000 in
/-- `size_class_out(n)` returns `n`'s class. -/
theorem size_class_spec (x f : Nat → BitVec 64) (hx0 : x 0 = 0) (hn : (x 10).toNat ≤ 2 ^ 40)
    (Φ : Byte → IP) :
    ⊢ textCode -∗ (∀ x', ⌜Clobbers x x' [10, 14, 15] ∧ x' 10 = BitVec.ofNat 64 (mclass (x 10).toNat)⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&size_class_out#64, x, f⟩) {{ Φ }} := by
  rw [show (~~~1#64 : BitVec 64) = 18446744073709551614#64 from rfl]
  iintro #Hc K
  sl_step Hc; sl_step Hc; sl_step Hc
  by_cases hs : (x 10).toNat ≤ 1024
  · rw [if_pos (by bv_omega)]
    sl_step Hc; sl_step Hc; sl_step Hc
    iapply K
    ipureintro
    refine ⟨by clobbers, ?_⟩
    sl_simp
    rw [mclass, if_pos hs]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
    omega
  rw [if_neg (by bv_omega)]
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  by_cases h2 : (x 10).toNat ≤ 2048
  · rw [if_pos (by bv_omega)]
    sl_step Hc
    iapply K
    ipureintro
    refine ⟨by clobbers, ?_⟩
    sl_simp
    rw [mclass, if_neg hs, bigCls_stop h2]
  rw [if_neg (by bv_omega)]
  have L := sc_loop f (x 10).toNat hn Φ _ 65
    (updX (updX (updX (updX x 15 1024#64) 14 (x 10)) 15 2048#64) 10 65#64) rfl (by decide) (by decide) (by
      show 2048 < _; omega) (by simpa using hx0) (by simp; rfl) (by simp) (by simp)
  simp (disch := decide) only [updX_ne] at L
  iapply L $$ Hc
  iintro %x' ⟨%hcl, %hx'⟩
  iapply K
  ipureintro
  refine ⟨Clobbers.trans (by clobbers) (hcl.mono (by simp)), ?_⟩
  rw [hx', mclass, if_neg hs]; rfl

/-! ## Bytes -/

omit G in
theorem ofProt_rw : Perm.ofProt 3#64 = rwPerm := rfl

theorem bytesAt_mv {a b : Addr} {p : Perm} {bs : List Byte} (h : a = b) :
    bytesAt a p bs ⊢ bytesAt b p bs := h ▸ .rfl

theorem anyB_mv {a b : Addr} {n : Nat} (h : a = b) : anyBytes a n ⊢ anyBytes b n := h ▸ .rfl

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

theorem word_zero (a : Addr) : bytesAt a rwPerm (List.replicate 8 0) ⊢
    ptsN a (.own 1) rwPerm 8 (0#64 : BitVec (8 * 8)) := by
  rw [ptsN_eq_bytes]; exact .rfl

theorem zeros_any {a : Addr} (n : Nat) : bytesAt a rwPerm (List.replicate n 0) ⊢ anyBytes a n :=
  anyB_of (by simp)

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

abbrev binsAddr : Addr := &bins#64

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
    rfl

/-! ## `malloc` -/

set_option maxHeartbeats 2000000 in
/-- The zeroing loop of a reused block (`+0xcc`): `a4` the block, `a5` the offset,
`a1` the capacity. -/
theorem mz_loop (f : Nat → BitVec 64) (Φ : Byte → IP) :
    ∀ (k : Nat) (x : Nat → BitVec 64), 0 < k → x 0 = 0 → (x 15).toNat + 8 * k < 2 ^ 64 →
    x 11 = x 15 + BitVec.ofNat 64 (8 * k) → (x 14 + x 15).toNat % 8 = 0 →
    ⊢ textCode -∗ anyBytes (x 14 + x 15) (8 * k) -∗
      (bytesAt (x 14 + x 15) rwPerm (List.replicate (8 * k) 0) -∗ ∀ x', ⌜Clobbers x x' [13, 15]⌝ -∗
        WP (AExpr.run ⟨&malloc+0xdc#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&malloc+0xcc#64, x, f⟩) {{ Φ }}
  | 0, _, hk, _, _, _, _ => absurd hk (by decide)
  | 1, x, _, hx0, hlen, h11, hal => by
    iintro #Hc Hb K
    ihave ⟨⟨%w, H0⟩, -⟩ := anyB_word _ 0 $$ Hb
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [if_neg (by rw [h11]; bv_omega)]
    iapply K $$ [H0] %_ []
    · iapply zero_word _ rfl $$ H0
    · ipureintro; clobbers
  | k + 2, x, _, hx0, hlen, h11, hal => by
    iintro #Hc Hb K
    rw [show 8 * (k + 2) = 8 + 8 * (k + 1) by omega]
    ihave ⟨⟨%w, H0⟩, Hb⟩ := anyB_word _ (8 * (k + 1)) $$ Hb
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [if_pos (by rw [h11]; bv_omega)]
    have IH := mz_loop f Φ (k + 1) (updX (updX x 13 (x 14 + x 15)) 15 (x 15 + 8#64)) (by omega)
      (by simpa using hx0) (by simp; bv_omega) (by simp [h11]; bv_omega) (by simp; bv_omega)
    simp (disch := decide) only [updX_same, updX_ne] at IH
    ihave Hb := anyB_mv (b := x 14 + (x 15 + 8#64)) (by bv_omega) $$ Hb
    iapply IH $$ Hc Hb
    iintro Hb %x' %hcl
    iapply K $$ [H0 Hb] %x' []
    · iapply (bytesAt_replicate_add _ 8 (8 * (k + 1))).2
      isplitl [H0]; · iapply zero_word _ rfl $$ H0
      iapply bytesAt_mv _ $$ Hb; bv_omega
    · ipureintro; exact Clobbers.trans (by clobbers) hcl

omit G in
/-- Returning restores `ra`, `s0` and `sp`. -/
theorem clob_ret {x y : Nat → BitVec 64} {rs : List Nat} (hcl : Clobbers x y (1 :: 2 :: 8 :: rs))
    {a b c d : BitVec 64} (h1 : a = x 1) (h8 : b = x 8) (h2 : d = x 2) (h10 : 10 ∈ rs) :
    Clobbers x (updX (updX (updX (updX y 1 a) 8 b) 10 c) 2 d) rs := by
  intro j hj
  have := hcl j
  simp only [List.mem_cons, not_or] at this
  simp only [updX]
  by_cases e2 : j = 2; · subst e2; simp [h2]
  by_cases e10 : j = 10; · subst e10; exact absurd h10 hj
  by_cases e8 : j = 8; · subst e8; simp [h8]
  by_cases e1 : j = 1; · subst e1; simp [h1]
  simp [e1, e2, e8, e10, this ⟨e1, e2, e8, hj⟩]

set_option maxHeartbeats 2000000 in
/-- `malloc`'s epilogue (`+0x80`): store the size `s0` in the header `a0`, restore
`ra`/`s0`, return `a4`. -/
theorem m_exit (x y f : Nat → BitVec 64) (Φ : Byte → IP) (w : BitVec (8 * 8)) (a : Addr)
    (hcl : Clobbers x y (1 :: 2 :: 8 :: callerSaved)) (h2 : y 2 = x 2 - 48) (h8 : y 8 = x 10)
    (hsp : (x 2).toNat % 16 = 0) (ha : y 10 = a) (h10 : a.toNat % 8 = 0) :
    ⊢ textCode -∗ ptsN a (.own 1) rwPerm 8 w -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
      (∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = y 14⌝ -∗ ptsN a (.own 1) rwPerm 8 (x 10) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&malloc+0x80#64, y, f⟩) {{ Φ }} := by
  subst ha
  iintro #Hc Hh H4 H5 K
  sl_step Hc with Hh
  sl_step Hc with H5
  all_goals try bv_omega
  sl_step Hc with H4
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [h8]
  iapply K $$ %_ [] Hh H4 H5
  ipureintro
  exact ⟨clob_ret hcl rfl rfl (by rw [h2]; bv_omega) (by decide), by simp⟩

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

set_option maxHeartbeats 4000000 in
/-- Reusing the head `p` of the free list of class `k` (`+0xb4`): unlink it, zero its
capacity, store the size in its header and return it. -/
theorem m_reuse (x y f : Nat → BitVec 64) (Φ : Byte → IP) (p nx : Addr)
    (hy0 : y 0 = 0) (hcl : Clobbers x y (1 :: 2 :: 8 :: callerSaved)) (h2 : y 2 = x 2 - 48)
    (h8 : y 8 = x 10) (hsp : (x 2).toNat % 16 = 0) (hn : (x 10).toNat ≤ 2 ^ 40)
    (h14 : y 14 = p) (h13 : y 13 = binsAddr)
    (h12 : y 12 = BitVec.ofNat 64 (8 * mclass (x 10).toNat))
    (h11 : y 11 = BitVec.ofNat 64 (mcap (x 10).toNat))
    (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat + mcap (x 10).toNat < 2 ^ 64) :
    ⊢ textCode -∗
      ptsN (binsAddr + BitVec.ofNat 64 (8 * mclass (x 10).toNat)) (.own 1) rwPerm 8 p -∗
      ptsN (p - 16) (.own 1) rwPerm 8 nx -∗ anyBytes (p - 8) 8 -∗
      anyBytes p (mcap (x 10).toNat) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
      (∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = p⌝ -∗
        mblock p (x 10).toNat (List.replicate (x 10).toNat 0) -∗
        ptsN (binsAddr + BitVec.ofNat 64 (8 * mclass (x 10).toNat)) (.own 1) rwPerm 8 nx -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&malloc+0xb4#64, y, f⟩) {{ Φ }} := by
  obtain ⟨hk, -, hcap, hc16⟩ := mclass_spec hn
  iintro #Hc Hbk Hh H8 Hb H4 H5 K
  sl_step Hc with Hh
  all_goals try (rw [h14]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hbk
  all_goals try (rw [h13, h12]; bv_omega)
  have hcl1 : Clobbers x (updX (updX (updX y 15 nx) 13 (y 13 + y 12)) 10
      (y 14 + 18446744073709551600#64)) (1 :: 2 :: 8 :: callerSaved) :=
    Clobbers.trans hcl (by unfold callerSaved; clobbers)
  have hpm : p - 16 = p + 18446744073709551600#64 := by bv_omega
  sl_step Hc
  by_cases hz : mcap (x 10).toNat = 0
  · rw [if_pos (by rw [h11, hz]; rfl)]
    iapply (m_exit x _ f Φ nx (p - 16) hcl1 (by simp [updX, h2]) (by simp [updX, h8]) hsp
      (by simp [updX, h14]; bv_omega) (by bv_omega)) $$ Hc Hh H4 H5
    iintro %x' %⟨hc, h10⟩ Hh H4 H5
    simp only [updX, h14] at h10; simp at h10
    have hn0 : (x 10).toNat = 0 := by have := (mclass_spec hn).2.1; omega
    iapply K $$ %x' %⟨hc, h10⟩ [Hh H8 Hb] Hbk H4 H5
    rw [hn0]
    iapply (mblock_mk p 0 (x 10) (by bv_omega) ⟨hp.1, hp.2.1, by omega, by rw [← hn0]; omega⟩)
    iframe Hh H8
    isplitl []; · simp; iempintro
    rw [hn0] at hz; rw [hz]; iapply anyB_mv _ $$ Hb; simp
  rw [if_neg (by rw [h11]; intro h; apply hz; have := congrArg BitVec.toNat h; simp at this; omega)]
  sl_step Hc
  generalize hY : updX (updX (updX (updX y 15 nx) 13 (y 13 + y 12)) 10
    (y 14 + 18446744073709551600#64)) 15 0 = Y
  have hY0 : Y 0 = 0 := by rw [← hY]; simp [updX, hy0]
  have hY15 : Y 15 = 0 := by rw [← hY]; simp [updX]
  have hY14 : Y 14 = p := by rw [← hY]; simp [updX, h14]
  have hY11 : Y 11 = BitVec.ofNat 64 (mcap (x 10).toNat) := by rw [← hY]; simp [updX, h11]
  have hY10 : Y 10 = p - 16 := by rw [← hY]; simp [updX, h14]; bv_omega
  have hY2 : Y 2 = x 2 - 48 := by rw [← hY]; simp [updX, h2]
  have hY8 : Y 8 = x 10 := by rw [← hY]; simp [updX, h8]
  have hclY : Clobbers x Y (1 :: 2 :: 8 :: callerSaved) := by
    rw [← hY]; exact Clobbers.trans hcl1 (by unfold callerSaved; clobbers)
  have h8k : 8 * (mcap (x 10).toNat / 8) = mcap (x 10).toNat := by omega
  ihave Hb := anyB_cast (b := Y 14 + Y 15) (m := 8 * (mcap (x 10).toNat / 8))
    (by rw [hY14, hY15]; simp) h8k.symm $$ Hb
  iapply (mz_loop f Φ (mcap (x 10).toNat / 8) Y (by omega) hY0 (by rw [hY15]; simp; omega)
    (by rw [hY11, hY15, h8k]; simp) (by rw [hY14, hY15]; simp; omega)) $$ Hc Hb
  iintro Hb %x' %hc'
  have e : ∀ j, j ∉ [13, 15] → x' j = Y j := hc'
  sl_step Hc
  iapply (m_exit x x' f Φ nx (p - 16) (Clobbers.trans hclY (Clobbers.mono hc' (by
      intro j hj; simp at hj; rcases hj with rfl | rfl <;> decide)))
    (by rw [e 2 (by decide), hY2]) (by rw [e 8 (by decide), hY8]) hsp
    (by rw [e 10 (by decide), hY10]) (by bv_omega)) $$ Hc Hh H4 H5
  iintro %x'' %⟨hc, h10⟩ Hh H4 H5
  rw [e 14 (by decide), hY14] at h10
  iapply K $$ %x'' %⟨hc, h10⟩ [Hh H8 Hb] Hbk H4 H5
  iapply (mblock_mk p _ (x 10) (by simp) ⟨hp.1, hp.2.1, hn, hp.2.2⟩)
  iframe Hh H8
  rw [hY14, hY15, h8k]
  iapply zeros_mblock p _ hn $$ [Hb]
  iapply bytesAt_mv _ $$ Hb; simp

omit G in
theorem clob_restore {x y : Nat → BitVec 64} {rs : List Nat} {r : Nat} {v : BitVec 64}
    (hcl : Clobbers x y rs) (h : v = x r) : Clobbers x (updX y r v) rs := by
  intro j hj; simp only [updX]; split
  · next e => rw [e.1, h]
  · exact hcl j hj

omit G in
theorem clob_set {x y : Nat → BitVec 64} {rs : List Nat} {r : Nat} {v : BitVec 64}
    (hcl : Clobbers x y rs) (h : r ∈ rs) : Clobbers x (updX y r v) rs := by
  intro j hj; simp only [updX]; split
  · next e => exact absurd (e.1 ▸ h) hj
  · exact hcl j hj

/-- Prove `Clobbers x (updX … ) rs` from a hypothesis about the base registers: each update
writes a register in `rs` or restores its value from `x`. -/
macro "clob_auto" : tactic => `(tactic| repeat (first
  | assumption
  | refine clob_set ?_ (by decide)
  | refine clob_restore ?_ rfl))

omit G in
/-- Drop a restored register from a clobber list. -/
theorem clob_drop {x y : Nat → BitVec 64} {rs rs' : List Nat} (r : Nat) (hcl : Clobbers x y rs)
    (h : y r = x r) (hs : ∀ j ∈ rs, j ≠ r → j ∈ rs') : Clobbers x y rs' := by
  intro j hj
  by_cases e : j = r
  · subst e; exact h
  · exact hcl j (fun hm => hj (hs j hm e))

set_option maxHeartbeats 4000000 in
/-- Carving a block off the zeros at `c` (`+0x68`): bump `cur` to `c + need` and return
`c + 16`. -/
theorem m_carve (x y f : Nat → BitVec 64) (Φ : Byte → IP) (c : Addr) (L : Nat) (w : BitVec (8 * 8))
    (hgp : y 3 = gpAddr) (hcl : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved))
    (h2 : y 2 = x 2 - 48) (h8 : y 8 = x 10) (hsp : (x 2).toNat % 16 = 0)
    (hn : (x 10).toNat ≤ 2 ^ 40) (h9 : y 9 = BitVec.ofNat 64 (mcap (x 10).toNat + 16))
    (h14 : y 14 = c) (h10 : y 10 = c) (hc : c.toNat % 16 = 0) (hL : mcap (x 10).toNat + 16 ≤ L)
    (hcL : c.toNat + L < 2 ^ 64) :
    ⊢ textCode -∗ ptsN curAddr (.own 1) rwPerm 8 w -∗ bytesAt c rwPerm (List.replicate L 0) -∗
      ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 (x 19) -∗
      ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
      (∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = c + 16⌝ -∗
        mblock (c + 16) (x 10).toNat (List.replicate (x 10).toNat 0) -∗
        ptsN curAddr (.own 1) rwPerm 8 (c + BitVec.ofNat 64 (mcap (x 10).toNat + 16)) -∗
        bytesAt (c + BitVec.ofNat 64 (mcap (x 10).toNat + 16)) rwPerm
          (List.replicate (L - (mcap (x 10).toNat + 16)) 0) -∗
        ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 (x 19) -∗
        ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&malloc+0x68#64, y, f⟩) {{ Φ }} := by
  obtain ⟨-, hnc, hcap, hc16⟩ := mclass_spec hn
  iintro #Hc Hcur Hb H1 H2 H3 H4 H5 K
  ihave ⟨Hh, H8, Hb, Hp, Hr⟩ := carve c (x 10).toNat (mcap (x 10).toNat) L hnc hL $$ Hb
  sl_step Hc
  sl_step Hc with Hcur
  all_goals try (rw [hgp]; decide)
  sl_step Hc with H1
  all_goals try bv_omega
  sl_step Hc with H2
  all_goals try bv_omega
  sl_step Hc with H3
  all_goals try bv_omega
  sl_step Hc
  generalize hY : updX (updX (updX (updX (updX y 9 (y 9 + y 14)) 19 (x 19)) 18 (x 18)) 9 (x 9)) 14
    (y 14 + 16#64) = Y
  have hclY : Clobbers x Y (1 :: 2 :: 8 :: callerSaved) := by
    refine clob_drop 9 (by rw [← hY]; exact clob_set (clob_restore (clob_restore (clob_restore
      (clob_set hcl (by decide)) rfl) rfl) rfl) (by decide)) (by rw [← hY]; simp [updX]) (by decide)
  iapply (m_exit x Y f Φ 0 c hclY (by rw [← hY]; simp [updX, h2]) (by rw [← hY]; simp [updX, h8])
    hsp (by rw [← hY]; simp [updX, h10]) (by omega)) $$ Hc Hh H4 H5
  iintro %x' %⟨hc', h10'⟩ Hh H4 H5
  rw [← hY] at h10'; simp [updX, h14] at h10'
  rw [show y 9 + y 14 = c + BitVec.ofNat 64 (mcap (x 10).toNat + 16) by rw [h9, h14, BitVec.add_comm]]
  iapply K $$ %x' %⟨hc', h10'⟩ [Hh H8 Hb Hp] Hcur Hr H1 H2 H3 H4 H5
  · iapply (mblock_mk (c + 16) _ (x 10) (by simp) ⟨by bv_omega, by bv_omega, hn, by bv_omega⟩)
    rw [show c + 16 - 16 = c by bv_omega, show c + 16 - 8 = c + 8 by bv_omega]
    iframe Hh H8 Hb Hp

set_option maxHeartbeats 2000000 in
/-- `malloc`'s failure exit (`+0x12c`): restore `ra`, `s0`, `s1` and return `0`. -/
theorem m_fail (x y f : Nat → BitVec 64) (Φ : Byte → IP) (hy0 : y 0 = 0)
    (hcl : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved)) (h2 : y 2 = x 2 - 48)
    (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
      (∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = 0⌝ -∗
        ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&malloc+0x12c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc H3 H4 H5 K
  sl_step Hc with H5
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with H4
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with H3
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply K $$ %_ %⟨?_, by simp [updX]⟩ H3 H4 H5
  have hZ := clob_restore (r := 2) (v := y 2 + 48#64) (clob_set (r := 10) (v := 0)
    (clob_restore (r := 9) (v := x 9) (clob_restore (r := 8) (v := x 8)
      (clob_restore (r := 1) (v := x 1) hcl rfl) rfl) rfl) (by decide)) (by rw [h2]; bv_omega)
  refine clob_drop 9 (rs := 9 :: callerSaved) (clob_drop 8 (rs := 8 :: 9 :: callerSaved)
    (clob_drop 2 (rs := 2 :: 8 :: 9 :: callerSaved) (clob_drop 1 hZ ?_ (by decide)) ?_ (by decide))
    ?_ (by decide)) ?_ (by decide) <;> simp [updX, h2] <;> bv_omega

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

set_option maxHeartbeats 8000000 in
/-- A fresh block of at most a chunk (`+0x54`): carve it off the arena, after mapping a
new chunk if it doesn't fit. -/
theorem m_bump (x y f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (hy0 : y 0 = 0)
    (hgp : y 3 = gpAddr) (hcl : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved))
    (h2 : y 2 = x 2 - 48) (h8 : y 8 = x 10) (hsp : (x 2).toNat % 16 = 0)
    (hn : (x 10).toNat ≤ 2 ^ 40) (h9 : y 9 = BitVec.ofNat 64 (mcap (x 10).toNat + 16))
    (hsm : mcap (x 10).toNat + 16 ≤ 67108864) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ arenaInv -∗
      ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 (x 19) -∗
      ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        (⌜x' 10 = 0⌝ ∨ mblock (x' 10) (x 10).toNat (List.replicate (x 10).toNat 0)) -∗
        arenaInv -∗
        ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 (x 19) -∗
        ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
        osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&malloc+0x54#64, y, f⟩) {{ Φ }} := by
  obtain ⟨-, hnc, hcap, hc16⟩ := mclass_spec hn
  iintro #Hc Hos He HA H1 H2 H3 H4 H5 K
  ihave HA := arenaInv_open $$ HA
  icases HA with ⟨%c, %e, Hcur, Hend, %hce, Har⟩
  sl_step Hc with Hcur
  all_goals try (rw [hgp]; decide)
  sl_step Hc with Hend
  all_goals try (rw [hgp]; decide)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have hY : Clobbers x (updX (updX (updX (updX y 14 c) 15 e) 10 c) 15 (e - c))
      (1 :: 2 :: 8 :: 9 :: callerSaved) := Clobbers.trans hcl (by unfold callerSaved; clobbers)
  by_cases hfit : mcap (x 10).toNat + 16 ≤ e.toNat - c.toNat
  · rw [if_neg (by rw [h9]; bv_omega)]
    iapply (m_carve x _ f Φ c (e.toNat - c.toNat) c (by simp [updX, hgp]) hY (by simp [updX, h2])
      (by simp [updX, h8]) hsp hn (by simp [updX, h9]) (by simp [updX]) (by simp [updX]) hce.2 hfit
      (by omega)) $$ Hc Hcur Har H1 H2 H3 H4 H5
    iintro %x' %⟨hc', h10⟩ Hm Hcur Har H1 H2 H3 H4 H5
    iapply K $$ %x' %hc' [Hm] [Hcur Hend Har] H1 H2 H3 H4 H5 Hos He
    · iright; rw [h10]; iexact Hm
    · iapply (arenaInv_intro rfl (c := c + BitVec.ofNat 64 (mcap (x 10).toNat + 16)) (e := e)
        (L := e.toNat - c.toNat - (mcap (x 10).toNat + 16))
        (by bv_omega) (by bv_omega) (by bv_omega))
      iframe Hcur Hend Har
  rw [if_pos (by rw [h9]; bv_omega)]
  iterate 7 sl_step Hc
  iapply (mmap_spec _ f os (by sl_simp) (by sl_simp; exact hgp) (by sl_simp) (by sl_simp; decide)
    (by sl_simp; rfl) (by sl_simp; rfl) (by sl_simp)) $$ Hc Hos He
  iintro %v %L %x' %hv Hm Hos He
  obtain ⟨hcl', h10, hv⟩ := hv
  rw [clobbers_eq hcl' (by decide)]
  simp only [List.foldl, h10]
  sl_simp at hv
  sl_simp
  rcases hv with ⟨rfl, rfl⟩ | ⟨hok, hL⟩
  · sl_step Hc; sl_step Hc
    rw [if_pos (by decide)]
    sl_step Hc with H2
    all_goals try bv_omega
    sl_step Hc with H1
    all_goals try bv_omega
    sl_step Hc
    iapply (m_fail x _ f Φ ?_ ?_ ?_ hsp) $$ Hc H3 H4 H5
    · simp [updX, hy0]
    · clob_auto
    · simp [updX, h2]
    iintro %x'' %⟨hc, h0⟩ H3 H4 H5
    iapply K $$ %x'' %hc [] [Hcur Hend Har] H1 H2 H3 H4 H5 Hos He
    · ileft; ipureintro; exact h0
    · iapply (arenaInv_intro rfl rfl hce.1 hce.2)
      iframe Hcur Hend Har
  have hL' : L = 67108864 := by rw [hL]; rfl
  subst hL'
  have hvt := hok.2.1
  have hva : v.toNat % 4096 = 0 := by have := hok.1; simpa [Sys.pageAligned, pageSize] using this
  simp only [Sys.userTop] at hvt
  sl_step Hc; sl_step Hc
  rw [if_neg (by intro h; subst h; simp at hvt)]
  sl_step Hc; sl_step Hc
  by_cases hv0 : v = 0
  · subst hv0
    rw [if_pos rfl]
    iclear Hm
    sl_step Hc with H2
    all_goals try bv_omega
    sl_step Hc with H1
    all_goals try bv_omega
    sl_step Hc
    iapply (m_fail x _ f Φ ?_ ?_ ?_ hsp) $$ Hc H3 H4 H5
    · simp [updX, hy0]
    · clob_auto
    · simp [updX, h2]
    iintro %x'' %⟨hc, h0⟩ H3 H4 H5
    iapply K $$ %x'' %hc [] [Hcur Hend Har] H1 H2 H3 H4 H5 Hos He
    · ileft; ipureintro; exact h0
    · iapply (arenaInv_intro rfl rfl hce.1 hce.2)
      iframe Hcur Hend Har
  have hva' : v.toNat % 16 = 0 := by omega
  rw [if_neg hv0, ofProt_rw]
  sl_step Hc; sl_step Hc
  sl_step Hc with Hend
  sl_step Hc
  iclear Har
  iapply (m_carve x _ f Φ v 67108864 c ?_ ?_ ?_ ?_ hsp hn ?_ ?_ ?_ hva' (by omega) (by omega))
    $$ Hc Hcur Hm H1 H2 H3 H4 H5
  · simp [updX, hgp]
  · iterate 20 refine clob_set ?_ (by decide)
    exact hcl
  · simp [updX, h2]
  · simp [updX, h8]
  · simp [updX, h9]
  · simp [updX]
  · simp [updX]
  iintro %x'' %hx Hb Hcur Hr H1 H2 H3 H4 H5
  iapply K $$ %x'' %hx.1 [Hb] [Hcur Hend Hr] H1 H2 H3 H4 H5 Hos He
  · iright; rw [hx.2]; iexact Hb
  · iapply (arenaInv_intro (c := v + BitVec.ofNat 64 (mcap (x 10).toNat + 16))
      (e := v + 67108864#64) (L := 67108864 - (mcap (x 10).toNat + 16)) rfl
      (by bv_omega) (by bv_omega) (by bv_omega))
    iframe Hcur Hend Hr

set_option maxHeartbeats 4000000 in
/-- A fresh block bigger than a chunk (`+0xe0` with `s1 = cap + 16 > 64 MiB`): map it on
its own. -/
theorem m_huge (x y f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (hy0 : y 0 = 0)
    (hgp : y 3 = gpAddr) (hcl : Clobbers x y (1 :: 2 :: 8 :: 9 :: callerSaved))
    (h2 : y 2 = x 2 - 48) (h8 : y 8 = x 10) (h9 : y 9 = x 9) (hsp : (x 2).toNat % 16 = 0)
    (hn : (x 10).toNat ≤ 2 ^ 40) (h11 : y 11 = BitVec.ofNat 64 (mcap (x 10).toNat))
    (hbig : 67108864 < mcap (x 10).toNat + 16) (w : BitVec (8 * 8)) :
    ⊢ textCode -∗ osIs os -∗ errno -∗
      ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 w -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        (⌜x' 10 = 0⌝ ∨ mblock (x' 10) (x 10).toNat (List.replicate (x 10).toNat 0)) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) -∗
        ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1) -∗
        osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&malloc+0xe0#64, y, f⟩) {{ Φ }} := by
  obtain ⟨-, hnc, hcap, hc16⟩ := mclass_spec hn
  iintro #Hc Hos He H3 H4 H5 K
  sl_step Hc with H3
  all_goals try bv_omega
  rw [h9]
  sl_step Hc; sl_step Hc; sl_step Hc
  rw [if_neg (by rw [h11]; bv_omega)]
  iterate 11 sl_step Hc
  have ha1 : ∀ r : BitVec 64, r ≤ 1099511627776#64 → 0#64 < (r + 4111#64 &&& 18446744073709547520#64) ∧
      r + 16#64 ≤ (r + 4111#64 &&& 18446744073709547520#64) ∧
      (r + 4111#64 &&& 18446744073709547520#64) ≤ r + 4111#64 ∧
      (r + 4111#64 &&& 18446744073709547520#64) % 4096#64 = 0 := by intro r; bv_decide
  obtain ⟨ha0, ha16, haub, ha4⟩ := ha1 (y 11) (by rw [h11]; bv_omega)
  generalize y 11 + 4111#64 &&& 18446744073709547520#64 = a1 at *
  have ha1' : a1.toNat % 4096 = 0 := by have h := congrArg BitVec.toNat ha4; simpa using h
  iapply (mmap_spec _ f os (by sl_simp) (by sl_simp; exact hgp) (by sl_simp)
    (by sl_simp; exact ha0) (by sl_simp; rfl) (by sl_simp; rfl) (by sl_simp)) $$ Hc Hos He
  iintro %v %L %x' %hv Hm Hos He
  obtain ⟨hcl', h10, hv⟩ := hv
  rw [clobbers_eq hcl' (by decide)]
  simp only [List.foldl, h10]
  sl_simp at hv
  sl_simp
  rcases hv with ⟨rfl, rfl⟩ | ⟨hok, hL⟩
  · sl_step Hc; sl_step Hc
    rw [if_pos (by decide)]
    iapply (m_fail x _ f Φ ?_ ?_ ?_ hsp) $$ Hc H3 H4 H5
    · simp [updX, hy0]
    · iterate 20 (first | refine clob_set ?_ (by decide) | skip)
      exact hcl
    · simp [updX, h2]
    iintro %x'' %⟨hc, h0⟩ H3 H4 H5
    iapply K $$ %x'' %hc [] H3 H4 H5 Hos He
    · ileft; ipureintro; exact h0
  rw [pageUp_of_aligned (by simpa [pageSize] using ha1')] at hL
  subst hL
  rw [h11] at ha16 haub
  have hvt := hok.2.1
  have hva : v.toNat % 4096 = 0 := by have := hok.1; simpa [Sys.pageAligned, pageSize] using this
  simp only [Sys.userTop] at hvt
  have hcL : mcap (x 10).toNat + 16 ≤ a1.toNat := by bv_omega
  sl_step Hc; sl_step Hc
  rw [if_neg (by intro h; subst h; simp at hvt; omega)]
  sl_step Hc; sl_step Hc
  by_cases hv0 : v = 0
  · subst hv0
    rw [if_neg (by simp)]
    iapply (m_fail x _ f Φ ?_ ?_ ?_ hsp) $$ Hc H3 H4 H5
    · simp [updX, hy0]
    · iterate 22 (first | refine clob_set ?_ (by decide) | skip)
      exact hcl
    · simp [updX, h2]
    iintro %x'' %⟨hc, h0⟩ H3 H4 H5
    iapply K $$ %x'' %hc [] H3 H4 H5 Hos He
    · ileft; ipureintro; exact h0
  rw [if_pos hv0, ofProt_rw]
  ihave ⟨Hh, H8, Hb, Hp, -⟩ := carve v (x 10).toNat (mcap (x 10).toNat) a1.toNat hnc hcL $$ Hm
  sl_step Hc with H3
  all_goals try bv_omega
  sl_step Hc
  generalize hY : updX (updX (updX (updX (updX (updX (updX (updX (updX (updX (updX (updX (updX
    (updX (updX (updX (updX (updX (updX (updX (updX (updX (updX y 15 67108864#64) 9 (y 11 + 16#64))
    15 4111#64) 11 (y 11 + 4111#64)) 10 18446744073709547520#64) 15 0) 11 a1) 14
    18446744073709551615#64) 13 34#64) 12 3#64) 10 0) 1 &malloc+0x11c#64) 10 v) 12 (x' 12)) 13
    (x' 13)) 14 (x' 14)) 15 (x' 15)) 16 (x' 16)) 17 (x' 17)) 15
    18446744073709551615#64) 14 v) 9 (x 9)) 14 (v + 16#64) = Y
  have hclY : Clobbers x Y (1 :: 2 :: 8 :: callerSaved) := by
    refine clob_drop (rs := 1 :: 2 :: 8 :: 9 :: callerSaved) 9 ?_ (by rw [← hY]; simp [updX]) (by decide)
    rw [← hY]
    refine clob_set (clob_restore ?_ rfl) (by decide)
    iterate 21 refine clob_set ?_ (by decide)
    exact hcl
  iapply (m_exit x Y f Φ 0 v hclY (by rw [← hY]; simp [updX, h2]) (by rw [← hY]; simp [updX, h8])
    hsp (by rw [← hY]; simp [updX]) (by omega)) $$ Hc Hh H4 H5
  iintro %x'' %⟨hc', h10'⟩ Hh H4 H5
  rw [← hY] at h10'; simp [updX] at h10'
  iapply K $$ %x'' %hc' [Hh H8 Hb Hp] H3 H4 H5 Hos He
  iright; rw [h10']
  iapply (mblock_mk (v + 16) _ (x 10) (by simp) ⟨by bv_omega, by bv_omega, hn, by bv_omega⟩)
  rw [show v + 16 - 16 = v by bv_omega, show v + 16 - 8 = v + 8 by bv_omega]
  iframe Hh H8 Hb Hp

omit G in
theorem big_shift_all : ∀ i, i < 30 →
    (2048#64 <<< BitVec.extractLsb' 0 6 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.ofNat 64 (i + 65) + 18446744073709551551#64))) : BitVec 64) =
      BitVec.ofNat 64 (ccap (i + 65)) := by
  decide

omit G in
/-- The capacity of a big class, as `malloc` computes it: `2048 << (k - 65)`. -/
theorem big_shift {k : Nat} (h1 : 64 < k) (h2 : k ≤ 94) :
    (2048#64 <<< BitVec.extractLsb' 0 6 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.ofNat 64 k + 18446744073709551551#64))) : BitVec 64) = BitVec.ofNat 64 (ccap k) := by
  have := big_shift_all (k - 65) (by omega)
  rwa [show k - 65 + 65 = k by omega] at this

theorem slots6_open {a : Addr} : slots a 6 ⊢
    (∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (a + 8) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (a + 8 + 8) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (a + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (a + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w) ∗ emp := by
  simp only [slots]; exact .rfl

theorem slots6_mk {a : Addr} {w0 w1 w2 w3 w4 w5 : BitVec (8 * 8)} :
    ⊢ ptsN a (.own 1) rwPerm 8 w0 -∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 -∗
      ptsN (a + 8 + 8) (.own 1) rwPerm 8 w2 -∗ ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w3 -∗
      ptsN (a + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 -∗
      ptsN (a + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 -∗ slots a 6 := by
  simp only [slots]
  iintro H0 H1 H2 H3 H4 H5
  isplitl [H0]; · iexists w0; iexact H0
  isplitl [H1]; · iexists w1; iexact H1
  isplitl [H2]; · iexists w2; iexact H2
  isplitl [H3]; · iexists w3; iexact H3
  isplitl [H4]; · iexists w4; iexact H4
  isplitl [H5]; · iexists w5; iexact H5
  iempintro

set_option maxHeartbeats 4000000 in
/-- `malloc(n)`: `0`, or a fresh zero-filled block of `n` bytes. -/
theorem malloc_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ allocInv -∗ slots (x 2 - 48) 6 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        (⌜x' 10 = 0⌝ ∨ mblock (x' 10) (x 10).toNat (List.replicate (x 10).toNat 0)) -∗
        allocInv -∗ slots (x 2 - 48) 6 -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&malloc#64, x, f⟩) {{ Φ }} := by
  rw [show (~~~1#64 : BitVec 64) = 18446744073709551614#64 from rfl]
  iintro #Hc Hos He HA Hs K
  sl_step Hc; sl_step Hc; sl_step Hc
  by_cases hbig : 1099511627776 < (x 10).toNat
  · rw [if_pos (by rw [show (1#64 <<< 40#6 : BitVec 64) = 1099511627776#64 from rfl]; bv_omega)]
    sl_step Hc; sl_step Hc
    iapply K $$ %_ [] [] HA Hs Hos He
    · ipureintro; unfold callerSaved; clobbers
    · ileft; ipureintro; simp
  rw [if_neg (by rw [show (1#64 <<< 40#6 : BitVec 64) = 1099511627776#64 from rfl]; bv_omega)]
  have hn : (x 10).toNat ≤ 2 ^ 40 := by omega
  obtain ⟨hk, hnc, hcap, hc16⟩ := mclass_spec hn
  ihave Hs := slots6_open $$ Hs
  icases Hs with ⟨⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, -⟩
  sl_step Hc
  sl_step Hc with H4
  all_goals try bv_omega
  sl_step Hc with H5
  all_goals try bv_omega
  sl_step Hc; sl_step Hc
  iapply (size_class_spec _ f (by simp [updX, hx0]) (by simp [updX]; exact hn)) $$ Hc
  iintro %x1 %⟨hcl1, hk1⟩
  have hX : Clobbers x x1 (1 :: 2 :: 8 :: callerSaved) :=
    Clobbers.trans (by unfold callerSaved; clobbers) (hcl1.mono (by simp [callerSaved]))
  have hx10 : x1 0 = 0 := by rw [hX 0 (by decide), hx0]
  have hx12 : x1 2 = x 2 - 48 := by rw [hcl1 2 (by decide)]; simp [updX]; bv_omega
  have hx18 : x1 8 = x 10 := by rw [hcl1 8 (by decide)]; simp [updX]
  have hx1r : x1 1 = &malloc+0x20#64 := by rw [hcl1 1 (by decide)]; simp [updX]
  simp [updX] at hk1
  sl_simp
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  have hk8 : x1 10 <<< 3#6 = BitVec.ofNat 64 (8 * mclass (x 10).toNat) := by
    rw [hk1]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hbA : (&bins#64 : BitVec 64) = binsAddr := rfl
  rw [hk8, hbA]
  unfold allocInv
  icases HA with ⟨HAr, HB⟩
  ihave ⟨Hbk, HBw⟩ := binsFrom_get 95 0 (mclass (x 10).toNat) (by omega) (by omega) $$ HB
  unfold binAt
  icases Hbk with ⟨%h, %l, Hbin, Hfl⟩
  sl_step Hc
  rcases l with _ | ⟨p, l⟩
  · simp only [freeL]
    icases Hfl with %hh
    subst hh
    by_cases hsm : mclass (x 10).toNat ≤ 64
    · rw [if_neg (by rw [hk1]; bv_omega)]
      sl_step Hc
      sl_step Hc with Hbin
      all_goals try bv_omega
      sl_step Hc; sl_step Hc
      rw [if_neg (by simp)]
      sl_step Hc with H3
      all_goals try bv_omega
      sl_step Hc with H2
      all_goals try bv_omega
      sl_step Hc with H1
      all_goals try bv_omega
      sl_step Hc
      rw [hX 9 (by decide), hX 18 (by decide), hX 19 (by decide)]
      iapply (m_bump x _ f os Φ ?_ ?_ ?_ ?_ ?_ hsp hn ?_ ?_) $$ Hc Hos He HAr H1 H2 H3 H4 H5
      · simp [updX, hx10]
      · simp [updX]; rw [hX 3 (by decide), hgp]
      · have hX' : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: callerSaved) :=
          hX.mono (by intro j hj; simp [callerSaved] at hj ⊢; omega)
        clob_auto
      · simp [updX, hx12]
      · simp [updX, hx18]
      · simp [updX]; rw [hk1]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, mcap, ccap, hsm]; omega
      · simp [mcap, ccap, hsm]; omega
      iintro %x' %hc Hm HAr H1 H2 H3 H4 H5 Hos He
      iapply K $$ %x' %hc Hm [HAr HBw Hbin] [H0 H1 H2 H3 H4 H5] Hos He
      · iframe HAr; iapply HBw; iexists 0, []; iframe Hbin; simp only [freeL]; ipureintro; trivial
      · iapply slots6_mk $$ H0 H1 H2 H3 H4 H5
    rw [if_pos (by rw [hk1]; bv_omega)]
    sl_step Hc
    sl_step Hc with Hbin
    all_goals try bv_omega
    iterate 4 sl_step Hc
    rw [hk1, big_shift (by omega) hk]
    sl_step Hc
    rw [if_pos (by simp)]
    by_cases hch : mcap (x 10).toNat + 16 ≤ 67108864
    · sl_step Hc with H3
      all_goals try bv_omega
      sl_step Hc; sl_step Hc; sl_step Hc
      rw [if_pos (by simp; have : ccap (mclass (x 10).toNat) + 16 ≤ 67108864 := hch; bv_omega)]
      sl_step Hc with H2
      all_goals try bv_omega
      sl_step Hc with H1
      all_goals try bv_omega
      sl_step Hc
      rw [hX 9 (by decide), hX 18 (by decide), hX 19 (by decide)]
      iapply (m_bump x _ f os Φ ?_ ?_ ?_ ?_ ?_ hsp hn ?_ hch) $$ Hc Hos He HAr H1 H2 H3 H4 H5
      · simp [updX, hx10]
      · simp [updX]; rw [hX 3 (by decide), hgp]
      · have hX' : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: callerSaved) :=
          hX.mono (by intro j hj; simp [callerSaved] at hj ⊢; omega)
        clob_auto
      · simp [updX, hx12]
      · simp [updX, hx18]
      · simp [updX, mcap]; have : ccap (mclass (x 10).toNat) ≤ 2 ^ 40 := hcap; bv_omega
      iintro %x' %hc Hm HAr H1 H2 H3 H4 H5 Hos He
      iapply K $$ %x' %hc Hm [HAr HBw Hbin] [H0 H1 H2 H3 H4 H5] Hos He
      · iframe HAr; iapply HBw; iexists 0, []; iframe Hbin; simp only [freeL]; ipureintro; trivial
      · iapply slots6_mk $$ H0 H1 H2 H3 H4 H5
    iapply (m_huge x _ f os Φ ?_ ?_ ?_ ?_ ?_ ?_ hsp hn ?_ (by omega)) $$ Hc Hos He H3 H4 H5
    · simp [updX, hx10]
    · simp [updX]; rw [hX 3 (by decide), hgp]
    · have hX' : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: callerSaved) :=
        hX.mono (by intro j hj; simp [callerSaved] at hj ⊢; omega)
      clob_auto
    · simp [updX, hx12]
    · simp [updX, hx18]
    · simp [updX]; exact hX 9 (by decide)
    · simp [updX]
    iintro %x' %hc Hm H3 H4 H5 Hos He
    iapply K $$ %x' %hc Hm [HAr HBw Hbin] [H0 H1 H2 H3 H4 H5] Hos He
    · iframe HAr; iapply HBw; iexists 0, []; iframe Hbin; simp only [freeL]; ipureintro; trivial
    · iapply slots6_mk $$ H0 H1 H2 H3 H4 H5
  simp only [freeL]
  icases Hfl with ⟨%hp, %nx, Hh, H8, Hb, Hfl⟩
  obtain ⟨rfl, hp16, hp1, hpc⟩ := hp
  have hp0 : h ≠ 0 := by intro e; subst e; simp at hp1
  by_cases hsm : mclass (x 10).toNat ≤ 64
  · rw [if_neg (by rw [hk1]; bv_omega)]
    sl_step Hc
    sl_step Hc with Hbin
    all_goals try bv_omega
    sl_step Hc; sl_step Hc
    rw [if_pos (by simpa using hp0)]
    iapply (m_reuse x _ f Φ h nx ?_ ?_ ?_ ?_ hsp hn ?_ ?_ ?_ ?_ ⟨hp16, hp1, hpc⟩) $$ Hc Hbin Hh H8 Hb H4 H5
    · simp [updX, hx10]
    · clob_auto
    · simp [updX, hx12]
    · simp [updX, hx18]
    · simp [updX]
    · simp [updX]
    · simp [updX]
    · simp [updX]; rw [hk1]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, mcap, ccap, hsm]; omega
    iintro %x' %⟨hc, h10⟩ Hm Hbin H4 H5
    iapply K $$ %x' %hc [Hm] [HAr HBw Hbin Hfl] [H0 H1 H2 H3 H4 H5] Hos He
    · iright; rw [h10]; iexact Hm
    · iframe HAr; iapply HBw; iexists nx, l; iframe Hbin Hfl
    · iapply slots6_mk $$ H0 H1 H2 H3 H4 H5
  rw [if_pos (by rw [hk1]; bv_omega)]
  sl_step Hc
  sl_step Hc with Hbin
  all_goals try bv_omega
  iterate 4 sl_step Hc
  rw [hk1, big_shift (by omega) hk]
  sl_step Hc
  rw [if_neg (by simpa using hp0)]
  iapply (m_reuse x _ f Φ h nx ?_ ?_ ?_ ?_ hsp hn ?_ ?_ ?_ ?_ ⟨hp16, hp1, hpc⟩) $$ Hc Hbin Hh H8 Hb H4 H5
  · simp [updX, hx10]
  · clob_auto
  · simp [updX, hx12]
  · simp [updX, hx18]
  · simp [updX]
  · simp [updX]
  · simp [updX]
  · simp [updX]
  iintro %x' %⟨hc, h10⟩ Hm Hbin H4 H5
  iapply K $$ %x' %hc [Hm] [HAr HBw Hbin Hfl] [H0 H1 H2 H3 H4 H5] Hos He
  · iright; rw [h10]; iexact Hm
  · iframe HAr; iapply HBw; iexists nx, l; iframe Hbin Hfl
  · iapply slots6_mk $$ H0 H1 H2 H3 H4 H5

end SafeJIT.Sep
