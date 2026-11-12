import JuicySteakX86.BridgeMemBase

/-! Helpers for the bridge lemmas of shift instructions. -/
namespace JuicySteak.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-! The model computes shift counts as `Nat`s (`(count.toNatInt.tmod 64).toNat`)
and tests them through `to_bits`/`is_zero`; these rewrite them to masked
`BitVec` counts, which `bv_decide` handles. -/

@[twalk_simp] theorem is_nonzero6 (v : BitVec 6) : Functions.is_nonzero v = BitVec.ofBool (v != 0) := by
  revert v; decide +kernel
@[twalk_simp] theorem is_zero6 (v : BitVec 6) : Functions.is_zero v = BitVec.ofBool (v == 0) := by
  revert v; decide +kernel
@[twalk_simp] theorem to_bits_eq (l n : Nat) : Functions.to_bits (l := l) n = BitVec.ofNat l n := by
  simp only [Functions.to_bits, get_slice_int]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.zero_add]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ l))]
@[twalk_simp] theorem tmod_toNatInt {n : Nat} (y : BitVec n) (k : Nat) :
    ((BitVec.toNatInt y).tmod k).toNat = y.toNat % k := by
  simp only [BitVec.toNatInt]
  rw [show ((Int.ofNat y.toNat).tmod (k : Int)) = ((y.toNat % k : Nat) : Int) from rfl]
  exact Int.toNat_natCast _
@[twalk_simp] theorem tmod_natCast (a k : Nat) : ((a : Int).tmod k).toNat = a % k := by
  rw [show ((a : Int).tmod (k : Int)) = ((a % k : Nat) : Int) from rfl]
  exact Int.toNat_natCast _
@[twalk_simp] theorem tmod64_ofNat (a : Nat) : ((Int.ofNat a).tmod 64).toNat = a % 64 := by
  rw [show ((Int.ofNat a).tmod 64) = ((a % 64 : Nat) : Int) from rfl]; exact Int.toNat_natCast _
@[twalk_simp] theorem tmod64_cast (a : Nat) : (((a : Int)).tmod 64).toNat = a % 64 := by
  rw [show (((a : Int)).tmod 64) = ((a % 64 : Nat) : Int) from rfl]; exact Int.toNat_natCast _
@[twalk_simp] theorem tmod32_ofNat (a : Nat) : ((Int.ofNat a).tmod 32).toNat = a % 32 := by
  rw [show ((Int.ofNat a).tmod 32) = ((a % 32 : Nat) : Int) from rfl]; exact Int.toNat_natCast _
@[twalk_simp] theorem tmod32_cast (a : Nat) : (((a : Int)).tmod 32).toNat = a % 32 := by
  rw [show (((a : Int)).tmod 32) = ((a % 32 : Nat) : Int) from rfl]; exact Int.toNat_natCast _
/-- `exec_sar` asserts that its CF bit index `min_u (count - 1) (size - 1)` is in range. -/
@[twalk_simp] theorem min_u_lt64 (a : BitVec 7) :
    (((Functions.min_u a (BitVec.ofNat 7 (((64 : Nat) : Int) - 1).toNat)).toNat : Int) < 64) = True := by
  rw [show BitVec.ofNat 7 (((64 : Nat) : Int) - 1).toNat = 63#7 by decide]
  simp only [eq_iff_iff, iff_true]; revert a; decide +kernel
@[twalk_simp] theorem min_u_lt32 (a : BitVec 7) :
    (((Functions.min_u a (BitVec.ofNat 7 (((32 : Nat) : Int) - 1).toNat)).toNat : Int) < 32) = True := by
  rw [show BitVec.ofNat 7 (((32 : Nat) : Int) - 1).toNat = 31#7 by decide]
  simp only [eq_iff_iff, iff_true]; revert a; decide +kernel

@[twalk_simp] theorem RCX_eq : Functions.RCX = (1 : Nat) := rfl

theorem toNat_and63 (y : BitVec 8) : (y &&& 63#8).toNat = y.toNat % 64 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
theorem toNat_and31 (y : BitVec 8) : (y &&& 31#8).toNat = y.toNat % 32 := by
  rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 5
@[twalk_simp] theorem shl_mod64 {w : Nat} (a : BitVec w) (y : BitVec 8) :
    a <<< (y.toNat % 64) = a <<< (y &&& 63#8) := by rw [BitVec.shiftLeft_eq', toNat_and63]
@[twalk_simp] theorem shl_mod32 {w : Nat} (a : BitVec w) (y : BitVec 8) :
    a <<< (y.toNat % 32) = a <<< (y &&& 31#8) := by rw [BitVec.shiftLeft_eq', toNat_and31]
@[twalk_simp] theorem shr_mod64 {w : Nat} (a : BitVec w) (y : BitVec 8) :
    a >>> (y.toNat % 64) = a >>> (y &&& 63#8) := by rw [BitVec.ushiftRight_eq', toNat_and63]
@[twalk_simp] theorem shr_mod32 {w : Nat} (a : BitVec w) (y : BitVec 8) :
    a >>> (y.toNat % 32) = a >>> (y &&& 31#8) := by rw [BitVec.ushiftRight_eq', toNat_and31]
@[twalk_simp] theorem shiftr_eq' {n : Nat} (v : BitVec n) (k : Nat) : Sail.shiftr v k = v >>> k := rfl

/-- `exec_shr`/`exec_sar` assert `count + is_zero count ≥ 1`. -/
@[twalk_simp] theorem cf_count_pos (j : Nat) :
    (((j : Int) + ((BitVec.ofBool (BitVec.ofNat 6 j == 0)).toNat : Int)).toNat ≥ 1) = True := by
  cases j <;> simp <;> omega

@[twalk_simp] theorem blend_ofBool {n : Nat} (a b : BitVec n) (c : Bool) :
    Functions.blend a b (BitVec.ofBool c) = bif c then b else a := by
  cases c <;> ext i hi <;> simp [Functions.blend, Functions.sign_extend, Sail.BitVec.signExtend,
    Sail.BitVec.length, BitVec.getElem_signExtend]
@[twalk_simp] theorem ofNat6_mod64 (y : BitVec 8) :
    BitVec.ofNat 6 (y.toNat % 64) = (y &&& 63#8).setWidth 6 := by revert y; decide +kernel
@[twalk_simp] theorem ofNat6_mod32 (y : BitVec 8) :
    BitVec.ofNat 6 (y.toNat % 32) = (y &&& 31#8).setWidth 6 := by revert y; decide +kernel
@[twalk_simp] theorem cf_count_pos64 (y : BitVec 8) :
    (((y.toNat % 64 : Nat) : Int) + ((BitVec.ofBool ((y &&& 63#8).setWidth 6 == 0)).toNat : Int)).toNat ≥ 1 := by
  rw [← ofNat6_mod64]; have := cf_count_pos (y.toNat % 64); simp_all
@[twalk_simp] theorem cf_count_pos32 (y : BitVec 8) :
    (((y.toNat % 32 : Nat) : Int) + ((BitVec.ofBool ((y &&& 31#8).setWidth 6 == 0)).toNat : Int)).toNat ≥ 1 := by
  rw [← ofNat6_mod32]; have := cf_count_pos (y.toNat % 32); simp_all

/-- One conjunct: a `bif` from `blend` is split first; the `compute_PF`
arguments may differ in form, hence `congr 1`. -/
macro "shift_leaf" : tactic => `(tactic|
  first | trivial | exact HEq.rfl | bv_decide | (congr 1 <;> bv_decide) |
    (split <;> first | bv_decide | (congr 1 <;> bv_decide)) |
    (rw [Bool.cond_eq_ite]; split <;> first | bv_decide | (congr 1 <;> bv_decide)))

/-- Close a shift leaf goal (result, flag, or event list). -/
macro "shift_close" : tactic => `(tactic| (
  (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
    Functions.juicy_access_kind, blend_ofBool, Functions.zopz0zKzKzK, List.cons.injEq, MemEv.read.injEq, Sail.BitVec.length] at *)
  (try twalk_fold)
  (try twalk_norm)
  (try twalk_fold)
  (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'] at *)
  all_goals first | trivial | exact HEq.rfl | (and_intros <;> shift_leaf)))

end JuicySteak.X86
