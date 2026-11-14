import SafeJIT.Holds
import SafeJIT.Sep.Intf.LibcSys

/-! The interface of `SafeJIT.Sep.Malloc`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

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
/-- `malloc(n)`: `0`, or a fresh zero-filled block of `n` bytes. -/
spec_theorem malloc_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ allocInv -∗ slots (x 2 - 48) 6 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        (⌜x' 10 = 0⌝ ∨ mblock (x' 10) (x 10).toNat (List.replicate (x 10).toNat 0)) -∗
        allocInv -∗ slots (x 2 - 48) 6 -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&malloc#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
