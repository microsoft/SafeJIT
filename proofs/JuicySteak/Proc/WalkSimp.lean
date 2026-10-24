import LeanRV64D
import JuicySteak.Proc.WalkSimpAttr

/-! Rewrites that put Sail bit-vector idioms into a form `bv_decide` handles.
Used by the `twalk` discharger. -/

namespace JuicySteak.Proc
open LeanRV64D LeanRV64D.Functions

@[twalk_simp] theorem access_eq_extractLsb' {w : Nat} (x : BitVec w) (i : Nat) :
    Sail.BitVec.access x i = x.extractLsb' i 1 := by
  ext j hj
  have : j = 0 := by omega
  subst this
  simp [Sail.BitVec.access, BitVec.getElem_extractLsb']
  by_cases h : i < w
  · simp [getElem!_pos, h, BitVec.getLsbD_eq_getElem]
  · simp [getElem!_neg, h, BitVec.getLsbD_of_ge, Nat.le_of_not_lt h]

@[twalk_simp] theorem is_aligned_vaddr_eq (a : BitVec 64) (w : Nat) :
    is_aligned_vaddr (.Virtaddr a) w = decide (a.toNat % w = 0) := by
  simp [is_aligned_vaddr, Sail.BitVec.toNatInt]
  rw [Int.tmod_eq_emod_of_nonneg (by omega), Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  omega

@[twalk_simp] theorem is_aligned_paddr_eq (a : BitVec 64) (w : Nat) :
    is_aligned_paddr (.Physaddr a) w = decide (a.toNat % w = 0) := by
  simp [is_aligned_paddr, Sail.BitVec.toNatInt]
  rw [Int.tmod_eq_emod_of_nonneg (by omega), Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  omega

@[twalk_simp] theorem bits_of_virtaddr_Virtaddr (a : BitVec 64) :
    bits_of_virtaddr (.Virtaddr a) = a := rfl

@[twalk_simp] theorem bits_of_physaddr_Physaddr (a : BitVec 64) :
    bits_of_physaddr (.Physaddr a) = a := rfl

@[twalk_simp] theorem zero_extend_self {w : Nat} (a : BitVec w) :
    zero_extend (m := w) a = a := by
  simp [zero_extend, Sail.BitVec.zeroExtend]

@[twalk_simp] theorem zopz0zIzJ_u_eq {k : Nat} (x y : BitVec k) :
    zopz0zIzJ_u x y = decide (x ≤ y) := by
  simp [zopz0zIzJ_u, Sail.BitVec.toNatInt, BitVec.le_def]

@[twalk_simp] theorem to_bits_eq {l : Nat} (n : Nat) : to_bits (l := l) n = BitVec.ofNat l n := by
  apply BitVec.eq_of_toNat_eq
  simp [to_bits, Sail.get_slice_int]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ l))

@[twalk_simp] theorem toNatInt_eq {w : Nat} (x : BitVec w) :
    Sail.BitVec.toNatInt x = (x.toNat : Int) := rfl

@[twalk_simp] theorem natCast_tmod_natCast (a b : Nat) :
    (a : Int).tmod (b : Int) = ((a % b : Nat) : Int) := by
  rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega

@[twalk_simp] theorem regval_from_reg_eq (x : BitVec 64) : regval_from_reg x = x := rfl
@[twalk_simp] theorem regval_into_reg_eq (x : BitVec 64) : regval_into_reg x = x := rfl
@[twalk_simp] theorem not_eq (b : Bool) : Functions.not b = !b := rfl

@[twalk_simp] theorem sign_extend_eq {k m : Nat} (v : BitVec k) :
    sign_extend (m := m) v = v.signExtend m := rfl

@[twalk_simp] theorem pm_transform_PA_zero (a : BitVec 64) :
    pm_transform_PA (.Virtaddr a) 0 = .Virtaddr a := by
  simp only [pm_transform_PA, zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb,
    virtaddr.Virtaddr.injEq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb, BitVec.extractLsb', Functions.xlen]

@[twalk_simp] theorem addInt_eq {w : Nat} (x : BitVec w) (i : Int) :
    Sail.BitVec.addInt x i = x + BitVec.ofInt w i := rfl
@[twalk_simp] theorem subInt_eq {w : Nat} (x : BitVec w) (i : Int) :
    Sail.BitVec.subInt x i = x - BitVec.ofInt w i := rfl

@[twalk_simp] theorem updateSubrange_eq {w : Nat} (x : BitVec w) (hi lo : Nat)
    (y : BitVec (hi - lo + 1)) :
    Sail.BitVec.updateSubrange x hi lo y = Sail.BitVec.updateSubrange' x lo _ y := rfl
@[twalk_simp] theorem updateSubrange'_eq {w : Nat} (x : BitVec w) (start len : Nat) (y : BitVec len) :
    Sail.BitVec.updateSubrange' x start len y =
      ((~~~(((BitVec.allOnes len).zeroExtend w) <<< start)) &&& x) ||| ((y.zeroExtend w) <<< start) := rfl

theorem bv_umod_eq_zero {w : Nat} (a b : BitVec w) :
    a % b = 0#w ↔ a.toNat % b.toNat = 0 := by
  simp [BitVec.toNat_eq, BitVec.toNat_umod]

theorem bv_umod_eq_zero' {w : Nat} (a b : BitVec w) :
    a % b = 0 ↔ a.toNat % b.toNat = 0 := bv_umod_eq_zero a b

end JuicySteak.Proc
