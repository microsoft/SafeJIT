import SafeJIT.Holds
import SafeJIT.Sep.Intf.Malloc
import SafeJIT.Sep.Intf.Spec

/-! The interface of `SafeJIT.Sep.Alloc`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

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
/-- Something `free` accepts at `p`. -/
abbrev freeable (p : Addr) : IP := iprop(∃ (n : Nat) (bs : List Byte), ⌜p = 0⌝ ∨ mblock p n bs)
theorem mblock_freeable {p : Addr} {n : Nat} {bs : List Byte} : mblock p n bs ⊢ freeable p := by
  iintro H; iexists n, bs; iright; iexact H
/-- `free(p)` for anything `freeable`. -/
spec_theorem free_any {x f : Nat → BitVec 64} {Φ : Byte → IP} (hx0 : x 0 = 0) :
    ⊢ textCode -∗ allocInv -∗ freeable (x 10) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ allocInv -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&free#64, x, f⟩) {{ Φ }}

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
/-- `realloc(p, n)` for a block `p` holding `bs` (or `p = 0`): returns `0` or `p` itself
if `n` fits (keeping the old block), or a fresh block holding `bs` padded with zeros (freeing
the old one). -/
spec_theorem realloc_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (bs : List Byte) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ allocInv -∗ slots (x 2 - 80) 10 -∗
      (⌜x 10 = 0 ∧ bs = []⌝ ∨ mblock (x 10) bs.length bs) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        ((⌜x' 10 = 0⌝ ∨ ⌜x' 10 = x 10 ∧ (x 11).toNat ≤ bs.length⌝) ∗
            (⌜x 10 = 0 ∧ bs = []⌝ ∨ mblock (x 10) bs.length bs) ∨
          mblock (x' 10) (x 11).toNat (bs ++ List.replicate ((x 11).toNat - bs.length) 0)) -∗
        allocInv -∗ slots (x 2 - 80) 10 -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&realloc#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
