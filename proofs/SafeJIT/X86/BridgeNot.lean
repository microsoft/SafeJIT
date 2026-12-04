import SafeJIT.X86.BridgeGrp3Base
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

/-! Group 3 (`F7`), register operand: `not`. -/

set_option maxHeartbeats 0 in
/-- `F7 /2` with `mod = 11`: `not r32`. -/
theorem cycle_not_r32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 3 5 = 0b11010#5) :
    let m := (b.extractLsb' 0 3).toNat
    let a := gpr32 f m
    let v := ~~~a
    TFin (fun _ f' _ evs => Cfg f' ∧
      f' .RIP = pc + 2 ∧
      f' .GPR = (f .GPR).set! m (v.setWidth 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0xf7#8, .read (.AK_ifetch ()) (pc + 1) 1 b]) orc
      [⟨1, 0xf7#8⟩, ⟨1, b⟩] f cycle := by
  intro m a v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gpr8, m, a, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `REX F7 /2` with `mod = 11`: `not r32`. -/
theorem cycle_not_r32_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (hb : b.extractLsb' 3 5 = 0b11010#5) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := gpr32 f m
    let v := ~~~a
    TFin (fun _ f' _ evs => Cfg f' ∧
      f' .RIP = pc + 3 ∧
      f' .GPR = (f .GPR).set! m (v.setWidth 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0xf7#8, .read (.AK_ifetch ()) (pc + 2) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0xf7#8⟩, ⟨1, b⟩] f cycle := by
  intro m a v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gpr8, m, a, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `REX.W F7 /2` with `mod = 11`: `not r64`. -/
theorem cycle_not_r64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (hb : b.extractLsb' 3 5 = 0b11010#5) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := (f .GPR)[m]!
    let v := ~~~a
    TFin (fun _ f' _ evs => Cfg f' ∧
      f' .RIP = pc + 3 ∧
      f' .GPR = (f .GPR).set! m v ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0xf7#8, .read (.AK_ifetch ()) (pc + 2) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0xf7#8⟩, ⟨1, b⟩] f cycle := by
  intro m a v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gpr8, m, a, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

end SafeJIT.X86
