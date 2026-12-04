import SafeJIT.X86.BridgeDiv
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

@[twalk_simp] theorem toNat_lt_lit {w : Nat} (n : Nat) (x : BitVec w) :
    (x.toNat < n) = if n < 2 ^ w then x < BitVec.ofNat w n else True := by
  split
  · rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ‹_›]
  · have := x.isLt; simp only [eq_iff_iff, iff_true]; omega

/-- The bit index of `bt*` with an immediate: the model's `tmod` of the unsigned byte. -/
@[twalk_simp] theorem toNat_tmod64 (a : Nat) : ((a : Int).tmod 64).toNat = a % 64 := by
  rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
@[twalk_simp] theorem mod64_lt (a : Nat) : (a % 64 < 64) = True := by
  simp only [eq_iff_iff, iff_true]; omega

theorem update_one {w : Nat} (x : BitVec w) (k : Nat) :
    Sail.BitVec.update x k 1#1 = x ||| 1#w <<< k := by
  simp only [update_eq, updateSubrange'_eq]
  ext j hj
  simp [BitVec.getElem_shiftLeft]
  by_cases hk : j < k
  · simp [hk]
  · have : j - k = 0 ↔ j = k := by omega
    simp [hk, this]; by_cases hjk : j = k <;> simp [hjk]
theorem update_zero {w : Nat} (x : BitVec w) (k : Nat) :
    Sail.BitVec.update x k 0#1 = x &&& ~~~(1#w <<< k) := by
  simp only [update_eq, updateSubrange'_eq]
  ext j hj
  simp [BitVec.getElem_shiftLeft]
  by_cases hk : j < k
  · simp [hk]
  · have : j - k = 0 ↔ j = k := by omega
    simp [hk, this, Bool.and_comm]
theorem sail_mask8 (i : BitVec 8) : Functions.sail_mask 8 i = i := by
  simp [Functions.sail_mask, Sail.BitVec.truncate, Sail.BitVec.length]

set_option maxHeartbeats 0 in
/-- `REX.W 0F BA /5 ib` with `mod = 11`: `bts r/m64, imm8` (any `REX.B`). `CF` receives bit `imm mod 64`
of `r/m`, which is then set; `OF`/`SF`/`AF`/`PF` are undefined and `ZF` is unchanged. -/
theorem cycle_bts_ri64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8)
    (hb : b.extractLsb' 3 5 = 0b11101#5) (i : BitVec 8) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := (f .GPR)[m]!
    let k := i.toNat % 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 5 ∧
      f' .GPR = (f .GPR).set! m (a ||| 1#64 <<< k) ∧
      f' .ZF = f .ZF ∧ f' .CF = a.extractLsb' k 1 ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8,
        .read (.AK_ifetch ()) (pc + 2) 1 0xba#8, .read (.AK_ifetch ()) (pc + 3) 1 b,
        .read (.AK_ifetch ()) (pc + 4) 1 i]) orc
      [⟨1, x⟩, ⟨1, 0x0f#8⟩, ⟨1, 0xba#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a k
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, a, k]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · simp only [BitVec.setWidth_eq, sail_mask8, toNatInt_eq, toNat_tmod64, update_one, vectorUpdate]
    · simp only [BitVec.setWidth_eq, sail_mask8, toNatInt_eq, toNat_tmod64, access_eq_extractLsb']
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide
set_option maxHeartbeats 0 in
/-- `REX.W 0F BA /6 ib` with `mod = 11`: `btr r/m64, imm8` (any `REX.B`). `CF` receives bit `imm mod 64`
of `r/m`, which is then cleared; `OF`/`SF`/`AF`/`PF` are undefined and `ZF` is unchanged. -/
theorem cycle_btr_ri64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8)
    (hb : b.extractLsb' 3 5 = 0b11110#5) (i : BitVec 8) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := (f .GPR)[m]!
    let k := i.toNat % 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 5 ∧
      f' .GPR = (f .GPR).set! m (a &&& ~~~(1#64 <<< k)) ∧
      f' .ZF = f .ZF ∧ f' .CF = a.extractLsb' k 1 ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8,
        .read (.AK_ifetch ()) (pc + 2) 1 0xba#8, .read (.AK_ifetch ()) (pc + 3) 1 b,
        .read (.AK_ifetch ()) (pc + 4) 1 i]) orc
      [⟨1, x⟩, ⟨1, 0x0f#8⟩, ⟨1, 0xba#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a k
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, a, k]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · simp only [BitVec.setWidth_eq, sail_mask8, toNatInt_eq, toNat_tmod64, update_zero, vectorUpdate]
    · simp only [BitVec.setWidth_eq, sail_mask8, toNatInt_eq, toNat_tmod64, access_eq_extractLsb']
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide
end SafeJIT.X86
