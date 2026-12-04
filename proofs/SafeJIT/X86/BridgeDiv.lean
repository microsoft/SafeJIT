import SafeJIT.X86.BridgeMulBase
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

/-! `div`/`idiv r64` (`REX.W F7 /6`, `/7`), register form. The model divides as `Int` and raises `#DE`
on a zero divisor or an out-of-range quotient; the hypotheses rule both out. -/

/-- `div`'s quotient-overflow test on `RDX:RAX / c`: it fires iff `c ≠ 0` and `c ≤ RDX`. -/
theorem div_ovf (d a c : BitVec 64) :
    ((BitVec.toNatInt (d +++ a)).tdiv (BitVec.toNatInt c) ≥b (2 ^i ((64 : Nat) : Int))) =
      decide (c ≠ 0 ∧ c ≤ d) := by
  simp only [decide_eq_decide]
  have hpow : (2 : Int) ^ ((64 : Nat) : Int) = ((2 ^ 64 : Nat) : Int) := rfl
  have hn : (d +++ a).toNat = d.toNat * 2 ^ 64 + a.toNat := by
    show (d ++ a).toNat = _
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt a.isLt, Nat.shiftLeft_eq]
  rw [hpow]
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast, hn]
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_ediv, ge_iff_le, Int.ofNat_le]
  have ha := a.isLt
  have hc0 : c ≠ 0 ↔ 0 < c.toNat := by
    rw [ne_eq, ← BitVec.toNat_inj]; simp; omega
  rw [hc0, BitVec.le_def]
  constructor
  · intro h
    by_cases hc : c.toNat = 0
    · simp [hc] at h
    · refine ⟨by omega, ?_⟩
      have := (Nat.le_div_iff_mul_le (by omega)).mp h
      refine Nat.le_of_not_lt fun hlt => ?_
      have : (d.toNat + 1) * 2 ^ 64 ≤ c.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      omega
  · rintro ⟨hc, hle⟩
    apply (Nat.le_div_iff_mul_le hc).mpr
    have : c.toNat * 2 ^ 64 ≤ d.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ hle
    omega

theorem to_bits_truncate_udiv (d a c : BitVec 64) :
    Functions.to_bits_truncate (l := 64) ((BitVec.toNatInt (d +++ a)).tdiv (BitVec.toNatInt c)) =
      (BitVec.udiv (d ++ a) (c.setWidth (64 + 64))).setWidth 64 := by
  simp only [Functions.to_bits_truncate, get_slice_int0, BitVec.toNatInt, Int.ofNat_eq_natCast]
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_ediv]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_udiv]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide)), ← Int.natCast_ediv]; omega
theorem to_bits_truncate_umod (d a c : BitVec 64) :
    Functions.to_bits_truncate (l := 64) ((BitVec.toNatInt (d +++ a)).tmod (BitVec.toNatInt c)) =
      (BitVec.umod (d ++ a) (c.setWidth (64 + 64))).setWidth 64 := by
  simp only [Functions.to_bits_truncate, get_slice_int0, BitVec.toNatInt, Int.ofNat_eq_natCast]
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_umod]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide)), ← Int.natCast_emod]; omega

theorem to_bits_truncate_urem (d a c : BitVec 64) :
    Functions.to_bits_truncate (l := 64) (BitVec.toNatInt (d +++ a) -
      (BitVec.toNatInt (d +++ a)).tdiv (BitVec.toNatInt c) * BitVec.toNatInt c) =
      (BitVec.umod (d ++ a) (c.setWidth (64 + 64))).setWidth 64 := by
  rw [← to_bits_truncate_umod]
  congr 1
  simp only [BitVec.toNatInt, Int.ofNat_eq_natCast]
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _), Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _),
    Int.emod_def, Int.mul_comm]

set_option maxHeartbeats 0 in
/-- `REX.W F7 /6` with `mod = 11`: `div r64` (any `REX.B`). Requires a nonzero divisor whose quotient fits
(`RDX < c`); `RAX`/`RDX` receive the quotient and remainder of `RDX:RAX`, and all flags are undefined. -/
theorem cycle_div_r64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8)
    (hb : b.extractLsb' 3 5 = 0b11110#5)
    (hc : (f .GPR)[(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat]! ≠ 0)
    (hd : (f .GPR)[2]! < (f .GPR)[(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat]!) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let n := (f .GPR)[2]! ++ (f .GPR)[0]!
    let c := (f .GPR)[m]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = ((f .GPR).set! 0 ((n / c.setWidth 128).setWidth 64)).set! 2 ((n % c.setWidth 128).setWidth 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0xf7#8, .read (.AK_ifetch ()) (pc + 2) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0xf7#8⟩, ⟨1, b⟩] f cycle := by
  intro m n c
  unfold TextPC at htx
  cases h
  twalk (disch := first | twalk_disch | (simp only [BitVec.setWidth_eq, div_ovf]; (try twalk_fold); (try twalk_norm); simp only [Nat.reduceSub, Nat.reduceAdd, Functions.RDX]; exact fun _ h => absurd h (BitVec.not_le.mpr hd)))
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, n, c]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · simp only [BitVec.setWidth_eq, to_bits_truncate_udiv, to_bits_truncate_urem, Functions.RAX, Functions.RDX, vectorUpdate]
      rfl
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide
theorem cqto_append_toInt (a : BitVec 64) :
    (((a.extractLsb' 63 1).signExtend 64) +++ a).toInt = a.toInt := by
  have : (((a.extractLsb' 63 1).signExtend 64) +++ a) = a.signExtend (64 + 64) := by
    show _ ++ _ = _
    bv_decide
  rw [this, BitVec.toInt_signExtend_of_le (by decide)]

theorem toInt_beq_zero {w : Nat} (c : BitVec w) : (c.toInt == 0) = (c == 0) := by
  have : c.toInt = 0 ↔ c = 0 := by
    rw [← BitVec.toInt_inj]; simp
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact this
theorem toInt_bne_zero {w : Nat} (c : BitVec w) : (c.toInt != 0) = (c != 0) := by
  simp only [bne, toInt_beq_zero]

/-- `idiv`'s quotient-range test: only `intMin / -1` overflows. -/
theorem idiv_ovf (a c : BitVec 64) :
    (((a.toInt.tdiv c.toInt) <b (Neg.neg (2 ^i (((64 : Nat) : Int) -i 1)))) ||
      (((2 ^i (((64 : Nat) : Int) -i 1)) -i 1) <b (a.toInt.tdiv c.toInt))) =
      decide (a = BitVec.intMin 64 ∧ c = -1) := by
  by_cases h : a = BitVec.intMin 64 ∧ c = -1
  · obtain ⟨rfl, rfl⟩ := h
    decide
  · have hq := BitVec.toInt_sdiv_of_ne_or_ne a c (by
      by_cases ha : a = BitVec.intMin 64
      · exact Or.inr fun hc => h ⟨ha, hc⟩
      · exact Or.inl ha)
    rw [← hq]
    have h1 := BitVec.le_toInt (a.sdiv c)
    have h2 := @BitVec.toInt_lt 64 (a.sdiv c)
    simp only [decide_eq_false h]
    show (decide _ || decide _) = false
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor <;> (show ¬ _ < _; omega)

theorem to_bits_truncate_sdiv (a c : BitVec 64) (h : ¬(a = BitVec.intMin 64 ∧ c = -1)) :
    Functions.to_bits_truncate (l := 64) (a.toInt.tdiv c.toInt) = a.sdiv c := by
  rw [← BitVec.toInt_sdiv_of_ne_or_ne a c (by
    by_cases ha : a = BitVec.intMin 64
    · exact Or.inr fun hc => h ⟨ha, hc⟩
    · exact Or.inl ha)]
  simp only [Functions.to_bits_truncate, get_slice_int0, BitVec.ofInt_toInt]
theorem to_bits_truncate_srem (a c : BitVec 64) :
    Functions.to_bits_truncate (l := 64) (a.toInt.tmod c.toInt) = a.srem c := by
  rw [← BitVec.toInt_srem]
  simp only [Functions.to_bits_truncate, get_slice_int0, BitVec.ofInt_toInt]

set_option maxHeartbeats 0 in
/-- `REX.W F7 /7` with `mod = 11`: `idiv r64` (any `REX.B`), as emitted after `cqto` (`RDX` is the sign
extension of `RAX`). Requires a nonzero divisor and not `intMin / -1`; `RAX`/`RDX` receive `sdiv`/`srem`,
and all flags are undefined. -/
theorem cycle_idiv_r64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8)
    (hb : b.extractLsb' 3 5 = 0b11111#5)
    (hd : (f .GPR)[2]! = ((f .GPR)[0]!.extractLsb' 63 1).signExtend 64)
    (hc : (f .GPR)[(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat]! ≠ 0)
    (ho : ¬((f .GPR)[0]! = BitVec.intMin 64 ∧ (f .GPR)[(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat]! = -1)) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := (f .GPR)[0]!
    let c := (f .GPR)[m]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = ((f .GPR).set! 0 (a.sdiv c)).set! 2 (a.srem c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0xf7#8, .read (.AK_ifetch ()) (pc + 2) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0xf7#8⟩, ⟨1, b⟩] f cycle := by
  intro m a c
  unfold TextPC at htx
  cases h
  twalk (disch := first | (simp only [Functions.RDX, Functions.RAX, hd, BitVec.setWidth_eq, cqto_append_toInt, toInt_beq_zero, toInt_bne_zero, idiv_ovf]; (try twalk_fold); (try twalk_norm); simp only [Nat.reduceSub, Nat.reduceAdd]; first | exact hc | exact ho) | twalk_disch)
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, a, c]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · simp only [BitVec.setWidth_eq, Functions.RAX, Functions.RDX, hd, cqto_append_toInt, vectorUpdate]
      rw [to_bits_truncate_sdiv _ _ ho, to_bits_truncate_srem]
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide
end SafeJIT.X86
