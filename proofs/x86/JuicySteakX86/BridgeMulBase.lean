import JuicySteakX86.BridgeCcBase
namespace JuicySteak.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-! Helpers for `BridgeMul`: the model multiplies as `Int` and truncates. -/

theorem get_slice_int0 (l : Nat) (n : Int) : get_slice_int l n 0 = BitVec.ofInt l n := by
  apply BitVec.eq_of_toNat_eq
  simp only [get_slice_int, BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero, Nat.zero_add]
  have hd : ((2 ^ l : Nat) : Int) ∣ ((2 ^ (l + 1) : Nat) : Int) :=
    Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (Nat.le_succ l))
  have hp : (0 : Int) < ((2 ^ (l + 1) : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos _
  rw [← Int.emod_emod_of_dvd n hd, Int.toNat_emod (Int.emod_nonneg _ (by omega)) (by omega)]
  simp only [Int.toNat_natCast]
theorem to_bits_truncate_mul {l : Nat} (x y : BitVec l) :
    Functions.to_bits_truncate (l := l) (x.toInt * y.toInt) = x * y := by
  simp only [Functions.to_bits_truncate, get_slice_int0]
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_mul, BitVec.toInt_ofInt]

theorem access_extract {n : Nat} (x : BitVec n) (i : Nat) (hi : i < n) :
    BitVec.access x i = x.extractLsb' i 1 := by
  ext j hj; simp at hj; subst hj; simp [BitVec.access, hi]

end JuicySteak.X86
