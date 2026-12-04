import SafeJIT.X86.BridgeGrp3Base
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

/-! Byte `cmp` (`38 /r`) and further `test` immediates (`F6 /0 ib` with REX, `F7 /0 id`), register operands. -/

set_option maxHeartbeats 0 in
/-- `38 /r` with `mod = 11`: `cmp r/m8, r8` (registers 0-3 only: without REX, 4-7 are `AH`..`BH`). -/
theorem cycle_cmp8_r8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) (hm : b.extractLsb' 2 1 = 0#1) (hr : b.extractLsb' 5 1 = 0#1) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    let a := gpr8 f m
    let c := gpr8 f r
    let v := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧
      f' .RIP = pc + 2 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧
      f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF v ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧
      f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x38#8, .read (.AK_ifetch ()) (pc + 1) 1 b]) orc
      [⟨1, 0x38#8⟩, ⟨1, b⟩] f cycle := by
  intro m r a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gpr8, m, r, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `REX 38 /r` with `mod = 11`: `cmp r/m8, r8`. -/
theorem cycle_cmp8_r8_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    let a := gpr8 f m
    let c := gpr8 f r
    let v := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧
      f' .RIP = pc + 3 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧
      f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF v ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧
      f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x38#8, .read (.AK_ifetch ()) (pc + 2) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0x38#8⟩, ⟨1, b⟩] f cycle := by
  intro m r a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gpr8, m, r, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `REX F6 /0 ib` with `mod = 11`: `test r/m8, imm8`. -/
theorem cycle_testi8_r8_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (i : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (hb : b.extractLsb' 3 5 = 0b11000#5) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := gpr8 f m
    let v := a &&& i
    TFin (fun _ f' _ evs => Cfg f' ∧
      f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧
      f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF v ∧
      f' .CF = 0 ∧
      f' .OF = 0 ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0xf6#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 i]) orc
      [⟨1, x⟩, ⟨1, 0xf6#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gpr8, m, a, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `F7 /0 id` with `mod = 11`: `test r/m32, imm32`. -/
theorem cycle_testi32_r32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (i : BitVec 32) (hb : b.extractLsb' 3 5 = 0b11000#5) :
    let m := (b.extractLsb' 0 3).toNat
    let a := gpr32 f m
    let v := a &&& i
    TFin (fun _ f' _ evs => Cfg f' ∧
      f' .RIP = pc + 6 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧
      f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = 0 ∧
      f' .OF = 0 ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0xf7#8, .read (.AK_ifetch ()) (pc + 1) 1 b, .read (.AK_ifetch ()) (pc + 2) 4 i]) orc
      [⟨1, 0xf7#8⟩, ⟨1, b⟩, ⟨4, i⟩] f cycle := by
  intro m a v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gpr8, m, a, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

end SafeJIT.X86
