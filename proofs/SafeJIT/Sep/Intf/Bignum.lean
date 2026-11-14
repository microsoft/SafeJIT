import SafeJIT.Holds
import SafeJIT.Sep.Intf.Stdio

/-! The interface of `SafeJIT.Sep.Bignum`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

/-- A well-formed `bn` at `a`. -/
abbrev bnAt (a : Addr) : IP :=
  iprop(⌜a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64⌝ ∗
    (∃ ds : List Byte, ⌜ds.length = 512⌝ ∗ bytesAt a rwPerm ds) ∗
    ∃ k : BitVec (8 * 4), ⌜k.toNat ≤ 128⌝ ∗ ptsN (a + 512) (.own 1) rwPerm 4 k)
theorem cnt_pack {a : Addr} {k : BitVec (8 * 4)} (h : k.toNat ≤ 128) :
    ptsN a (.own 1) rwPerm 4 k ⊢ ∃ k : BitVec (8 * 4), ⌜k.toNat ≤ 128⌝ ∗ ptsN a (.own 1) rwPerm 4 k := by
  iintro H; iexists k; isplitr; · ipureintro; exact h
  iexact H
omit G in
theorem sext32_le128 {k : BitVec 32} (h : k.toNat ≤ 128) :
    BitVec.signExtend 64 k = BitVec.ofNat 64 k.toNat := by
  have : k ≤ 128#32 := by rw [BitVec.le_def]; simpa using h
  have e : BitVec.ofNat 64 k.toNat = k.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]; bv_decide
/-- The continuation of a `bn` routine on `a`. -/
abbrev bnK (x f : Nat → BitVec 64) (a : Addr) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ bnAt a -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
set_option hygiene false in
/-- Reassemble `bnAt` from `ha`, `HD` (limbs) and `HN` (count). -/
macro "bn_close" : tactic => `(tactic| (
  try unfold bnAt
  isplitr; · ipureintro; exact ha
  isplitl [HD]; · first | iexact HD | (iexists _; isplitr; (· ipureintro; simp [*]); iexact HD)
  iapply cnt_pack (by first | assumption | decide | (split <;> decide) | (simp; omega) | bv_decide) $$ HN))
/-- `__bn_set(a, v)` (`4000abd4`). -/
spec_theorem bn_set_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_set#64, x, f⟩) {{ Φ }}

section muladd
variable (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0)
  (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
include hx0 ha

end muladd

/-- `__bn_muladd(a, m, add)` (`4000abf8`): `a = a*m + add`, or `-1` on overflow. -/
spec_theorem bn_muladd_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_muladd#64, x, f⟩) {{ Φ }}

section mulpow
variable (x f : Nat → BitVec 64) (Φ : Byte → IP)

/-- The return continuation of `__bn_mulpow`. -/
abbrev mpK : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 48) 6 -∗ bnAt (x 10) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
variable {x f Φ}

variable (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0)
include hx0 hsp

/-- `__bn_mulpow(a, base, k)` (`4000acc0`): `a *= base^k`, or `-1` on overflow. -/
spec_theorem bn_mulpow_spec :
    ⊢ textCode -∗ slots (x 2 - 48) 6 -∗ bnAt (x 10) -∗ mpK x f Φ -∗
      WP (AExpr.run ⟨&__bn_mulpow#64, x, f⟩) {{ Φ }}

end mulpow

section shl
variable (x f : Nat → BitVec 64) (Φ : Byte → IP)

variable {x f Φ}

variable (hx0 : x 0 = 0) (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
include hx0 ha

end shl

omit G in
theorem slt_ofNat {c p : Nat} (hc : c < 2 ^ 63) (h : p ≤ 1000) :
    BitVec.slt (BitVec.ofNat 64 c) (BitVec.ofNat 64 p) = decide (c < p) := by
  simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases h0 : c < p <;> simp [h0] <;> omega
/-- `__bn_shl(a, s)` (`4000ad94`): `a <<= s`, or `-1` on overflow. -/
spec_theorem bn_shl_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_shl#64, x, f⟩) {{ Φ }}

section divsmall
variable (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0)
  (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
include hx0 ha

end divsmall

/-- `__bn_divsmall(a, d)` (`4000af34`): `a /= d`, returning the remainder. -/
spec_theorem bn_divsmall_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_divsmall#64, x, f⟩) {{ Φ }}

/-- Continuation for a routine that preserves two (separate) bignums `a` and `b`. -/
abbrev bn2K (x f : Nat → BitVec 64) (a b : Addr) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ bnAt a -∗ bnAt b -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
section cmp
variable (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0)
  (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
  (hb : (x 11).toNat % 4 = 0 ∧ (x 11).toNat + 516 < 2 ^ 64)
include hx0 ha hb

end cmp

/-- `__bn_cmp(a, b)` (`4000afc0`): three-way comparison of two separate bignums. -/
spec_theorem bn_cmp_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnAt (x 11) -∗ bn2K x f (x 10) (x 11) Φ -∗
      WP (AExpr.run ⟨&__bn_cmp#64, x, f⟩) {{ Φ }}

/-- `__bn_bitlen(a)` (`4000b0b0`): the bit length of `a`. -/
spec_theorem bn_bitlen_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_bitlen#64, x, f⟩) {{ Φ }}

section shr1
variable (x f : Nat → BitVec 64) (Φ : Byte → IP)

variable {x f Φ}

variable (hx0 : x 0 = 0) (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
include hx0 ha

end shr1

/-- `__bn_shr1(a)` (`4000aec4`): `a >>= 1`. -/
spec_theorem bn_shr1_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnK x f (x 10) Φ -∗ WP (AExpr.run ⟨&__bn_shr1#64, x, f⟩) {{ Φ }}

section sub
variable (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0)
  (ha : (x 10).toNat % 4 = 0 ∧ (x 10).toNat + 516 < 2 ^ 64)
  (hb : (x 11).toNat % 4 = 0 ∧ (x 11).toNat + 516 < 2 ^ 64)
include hx0 ha hb

end sub

/-- `__bn_sub(a, b)` (`4000b034`): `a -= b` for separate bignums. -/
spec_theorem bn_sub_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ bnAt (x 10) -∗ bnAt (x 11) -∗ bn2K x f (x 10) (x 11) Φ -∗
      WP (AExpr.run ⟨&__bn_sub#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
