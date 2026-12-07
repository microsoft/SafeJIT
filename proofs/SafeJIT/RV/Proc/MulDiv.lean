import SafeJIT.RV.Proc.Bridge

/-! # Bridging lemmas for the M extension

Sail specifies multiplication, division and remainder through `Int` arithmetic
(`toInt`/`toNatInt`, `Int.tdiv`/`Int.tmod`, `to_bits_truncate`, the signed-overflow clamp).
These lemmas restate each result as the corresponding `BitVec` operation (`*`, `sdiv`,
`/`, `srem`, `%`, and the high half of the double-width product). `md_leaf` uses them to
close the leaves of the `BridgeMul` walks. -/

namespace SafeJIT.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

theorem to_bits_truncate_eq (w : Nat) (n : Int) : to_bits_truncate (l := w) n = BitVec.ofInt w n := by
  unfold to_bits_truncate get_slice_int
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_zero]
  rw [Nat.zero_add, Nat.pow_succ]
  generalize hp : 2 ^ w = p
  have hp0 : 0 < p := hp ▸ Nat.pow_pos (by decide)
  have hd : ((p : Nat) : Int) ∣ ((p * 2 : Nat) : Int) := ⟨2, by simp⟩
  have h1 : 0 ≤ n % ((p * 2 : Nat) : Int) := Int.emod_nonneg _ (by omega)
  rw [← Int.emod_emod_of_dvd n hd, Int.toNat_emod h1 (by omega), Int.toNat_natCast]

theorem ofInt_toInt_mul {w : Nat} (a b : BitVec w) : BitVec.ofInt w (a.toInt * b.toInt) = a * b := by
  simp [BitVec.ofInt_mul]

theorem ofInt_tmod {w : Nat} (a b : BitVec w) : BitVec.ofInt w (a.toInt.tmod b.toInt) = a.srem b := by
  rw [← BitVec.toInt_srem, BitVec.ofInt_toInt]

theorem ofInt_tdiv {w : Nat} (a b : BitVec w) : BitVec.ofInt w (a.toInt.tdiv b.toInt) = a.sdiv b := by
  apply BitVec.eq_of_toInt_eq
  simp [BitVec.toInt_ofInt, BitVec.toInt_sdiv]

theorem natCast_tdiv (m n : Nat) : (m : Int).tdiv n = ((m / n : Nat) : Int) := rfl
theorem natCast_tmod (m n : Nat) : (m : Int).tmod n = ((m % n : Nat) : Int) := rfl

theorem ofInt_natCast_div {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w ((a.toNat : Int).tdiv (b.toNat : Int)) = a / b := by
  rw [natCast_tdiv, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_udiv]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)

theorem ofInt_natCast_mod {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w ((a.toNat : Int).tmod (b.toNat : Int)) = a % b := by
  rw [natCast_tmod, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_umod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)

theorem ofInt_toInt_ext {w v : Nat} (a : BitVec w) : BitVec.ofInt v a.toInt = a.signExtend v := rfl
theorem ofInt_toNat_ext {w v : Nat} (a : BitVec w) : BitVec.ofInt v (a.toNat : Int) = a.setWidth v := by
  simp

theorem ofInt_ofNat_toNat {w v : Nat} (a : BitVec w) : BitVec.ofInt v (Int.ofNat a.toNat) = a.setWidth v :=
  ofInt_toNat_ext a

theorem toInt_eq_zero_iff' {w : Nat} (b : BitVec w) : b.toInt = 0 ↔ b = 0 := by
  constructor
  · intro h; rw [← BitVec.ofInt_toInt (x := b), h]; rfl
  · rintro rfl; simp

theorem tdiv_clamp {w : Nat} (hw : 0 < w) (a b : BitVec w) (q : Int)
    (hq : q = a.toInt.tdiv b.toInt) (h : q ≥ 2 ^ (w - 1)) :
    BitVec.ofInt w (-(2 ^ (w - 1))) = BitVec.ofInt w q := by
  have h1 := Int.natAbs_tdiv_le_natAbs a.toInt b.toInt
  have h2 := BitVec.le_toInt a
  have h3 := BitVec.toInt_lt (x := a)
  have hw2 : (2:Int) ^ w = 2 ^ (w - 1) * 2 := by
    rw [← Int.pow_succ]; congr 1; omega
  rw [← hq] at h1
  generalize hp : (2:Int) ^ (w - 1) = p at *
  have hq2 : q = p := by
    rcases Int.natAbs_eq q with e | e <;> rcases Int.natAbs_eq a.toInt with e2 | e2 <;> omega
  subst hq2
  apply BitVec.eq_of_toInt_eq
  simp only [BitVec.toInt_ofInt]
  have hn : ((2 ^ w : Nat) : Int) = q * 2 := by rw [Int.natCast_pow]; exact hw2
  have : -q = q + ((2 ^ w : Nat) : Int) * (-1) := by omega
  rw [this, Int.add_mul_bmod_self_left]

theorem setWidth_signExtend_self {w v : Nat} (a : BitVec w) (h : w ≤ v) :
    (a.signExtend v).setWidth w = a := by
  ext i hi; simp [BitVec.getLsbD_signExtend, hi]; omega

theorem setWidth_setWidth_self {w v : Nat} (a : BitVec w) (h : w ≤ v) :
    (a.setWidth v).setWidth w = a := by
  ext i hi; simp [show i < v by omega, hi]

theorem mth_ss_low (a b : BitVec 64) :
    mult_to_bits_half .Signed .Signed a b .Low = a * b := by
  simp only [mult_to_bits_half, to_bits_truncate_eq, BitVec.ofInt_mul]
  show BitVec.setWidth 64 (BitVec.extractLsb' 0 64 (a.signExtend 128 * b.signExtend 128)) = _
  rw [BitVec.setWidth_eq, ← BitVec.setWidth_eq_extractLsb' (by decide), BitVec.setWidth_mul _ _ (by decide),
    setWidth_signExtend_self _ (by decide), setWidth_signExtend_self _ (by decide)]

theorem mth_ss_high (a b : BitVec 64) :
    mult_to_bits_half .Signed .Signed a b .High = (a.signExtend 128 * b.signExtend 128).extractLsb' 64 64 := by
  simp only [mult_to_bits_half, to_bits_truncate_eq, BitVec.ofInt_mul]
  show BitVec.setWidth 64 (BitVec.extractLsb' 64 64 (a.signExtend 128 * b.signExtend 128)) = _
  exact BitVec.setWidth_eq _

theorem mth_su_high (a b : BitVec 64) :
    mult_to_bits_half .Signed .Unsigned a b .High = (a.signExtend 128 * b.setWidth 128).extractLsb' 64 64 := by
  simp only [mult_to_bits_half, to_bits_truncate_eq, BitVec.ofInt_mul, BitVec.toNatInt, ofInt_ofNat_toNat]
  exact BitVec.setWidth_eq (BitVec.extractLsb' 64 64 _)

theorem mth_uu_high (a b : BitVec 64) :
    mult_to_bits_half .Unsigned .Unsigned a b .High = (a.setWidth 128 * b.setWidth 128).extractLsb' 64 64 := by
  simp only [mult_to_bits_half, to_bits_truncate_eq, BitVec.ofInt_mul, BitVec.toNatInt, ofInt_ofNat_toNat]
  exact BitVec.setWidth_eq (BitVec.extractLsb' 64 64 _)

/-! The model instantiates `mult_to_bits_half` at `l := xlen`, a plain `def`, so the
lemmas above don't match syntactically; these restate them at `xlen`. -/
theorem mth_ss_low_x (a b : BitVec 64) :
    mult_to_bits_half (l := Functions.xlen) .Signed .Signed a b .Low = a * b := mth_ss_low a b
theorem mth_ss_high_x (a b : BitVec 64) : mult_to_bits_half (l := Functions.xlen) .Signed .Signed a b .High =
    (a.signExtend 128 * b.signExtend 128).extractLsb' 64 64 := mth_ss_high a b
theorem mth_su_high_x (a b : BitVec 64) : mult_to_bits_half (l := Functions.xlen) .Signed .Unsigned a b .High =
    (a.signExtend 128 * b.setWidth 128).extractLsb' 64 64 := mth_su_high a b
theorem mth_uu_high_x (a b : BitVec 64) : mult_to_bits_half (l := Functions.xlen) .Unsigned .Unsigned a b .High =
    (a.setWidth 128 * b.setWidth 128).extractLsb' 64 64 := mth_uu_high a b

theorem div_eq64 (a b : BitVec 64) :
    BitVec.ofInt 64 (if (if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt) ≥ 9223372036854775808 then
      -9223372036854775808 else if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt) =
    if b = 0 then 18446744073709551615#64 else a.sdiv b := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb' : b.toInt ≠ 0 := fun h => hb ((toInt_eq_zero_iff' b).1 h)
    simp only [hb, hb', if_false]
    split
    · rw [← ofInt_tdiv]; exact tdiv_clamp (by decide) a b _ rfl (by assumption)
    · exact ofInt_tdiv a b

theorem div_eq32 (a b : BitVec 32) :
    BitVec.ofInt 32 (if (if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt) ≥ 2147483648 then
      -2147483648 else if b.toInt = 0 then -1 else a.toInt.tdiv b.toInt) =
    if b = 0 then 4294967295#32 else a.sdiv b := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb' : b.toInt ≠ 0 := fun h => hb ((toInt_eq_zero_iff' b).1 h)
    simp only [hb, hb', if_false]
    split
    · rw [← ofInt_tdiv]; exact tdiv_clamp (by decide) a b _ rfl (by assumption)
    · exact ofInt_tdiv a b

theorem divu_eq {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w (if (b.toNat : Int) = 0 then -1 else (a.toNat : Int).tdiv (b.toNat : Int)) =
    if b = 0 then BitVec.ofInt w (-1) else a / b := by
  by_cases hb : b = 0
  · subst hb; simp
  · have : (b.toNat : Int) ≠ 0 := by
      intro h; apply hb; apply BitVec.eq_of_toNat_eq; simp; omega
    simp only [this, hb, if_false, ofInt_natCast_div]

theorem rem_eq {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w (if b.toInt = 0 then a.toInt else a.toInt.tmod b.toInt) = a.srem b := by
  split
  · rename_i h; rw [← ofInt_tmod, h, Int.tmod_zero]
  · exact ofInt_tmod a b

theorem remu_eq {w : Nat} (a b : BitVec w) :
    BitVec.ofInt w (if (b.toNat : Int) = 0 then (a.toNat : Int) else ((a.toNat % b.toNat : Nat) : Int)) =
    a % b := by
  rw [← natCast_tmod, ← ofInt_natCast_mod a b]
  split
  · rename_i h; rw [h, Int.tmod_zero]
  · rfl


/-- Close the leaves of an M-extension walk; like `alu_leaf`, plus the `Int` to `BitVec`
lemmas above. -/
macro "md_leaf" rd:term : tactic => `(tactic| (
  all_goals (try twalk_fold)
  all_goals (try twalk_norm)
  all_goals (try twalk_fold)
  all_goals (try simp only [ridx_Regidx])
  all_goals (try simp (disch := first | decide | bv_omega) only [mth_ss_low_x, mth_ss_high_x,
    mth_su_high_x, mth_uu_high_x, to_bits_truncate_eq, ofInt_toInt_mul, div_eq64, div_eq32,
    divu_eq, rem_eq, remu_eq])
  all_goals (
    refine ⟨by simp only [BitVec.add_zero, Sail.ArchSem.Mem_request.toArchSem, Sail.ArchSem.MemRequest.pa, MachCSL.akFetch], by cfg_post,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]; rfl,
      by simp (disch := decide) only [BootRegs.set, setGpr_apply_notGpr, reduceCtorEq,
        dite_false, dite_true]; rfl, fun j => ?_, fun j => by fpr_pres⟩
    simp (disch := first | decide | bv_omega) only [gpr_set_notGpr, gpr_setGpr,
      extractLsb'_extractLsb'_zero, true_and, Bool.true_eq_false, false_and, ↓reduceIte,
      mth_ss_low_x, mth_ss_high_x, mth_su_high_x, mth_uu_high_x, to_bits_truncate_eq,
      ofInt_toInt_mul, div_eq64, div_eq32, divu_eq, rem_eq, remu_eq] <;>
    first
      | rfl
      | (split <;> simp_all <;> done)
      | (have hrd : $rd = 0#5 := by bv_decide
         subst hrd; simp))))

end SafeJIT.Proc
