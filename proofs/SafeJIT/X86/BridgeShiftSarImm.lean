import SafeJIT.X86.BridgeShiftBase
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 0 in
/-- `C1 /7 ib` with `mod = 11`: `sar r/m32, imm8`. The count is masked to 5 bits; for a zero count the flags are unchanged, otherwise ZF/SF/PF follow the result (CF/OF/AF are not stated). -/
theorem cycle_sar_r32_imm8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) (hr : b.extractLsb' 3 3 = 7#3) (i : BitVec 8) :
    let m := (b.extractLsb' 0 3).toNat
    let a := gpr32 f m
    let n := (i) &&& 31#8
    let v := a.sshiftRight' n
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = (f .GPR).set! m (v.setWidth 64) ∧
      (n ≠ 0 → f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
        f' .PF = Functions.compute_PF (v.setWidth 8)) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0xc1#8, .read (.AK_ifetch ()) (pc + 1) 1 b, .read (.AK_ifetch ()) (pc + 2) 1 i]) orc
      [⟨1, 0xc1#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a n v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try intro hn) <;> (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, m, a, n, v] at *) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'] at *)
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; shift_close) | shift_close

set_option maxHeartbeats 0 in
/-- `REX C1 /7 ib` with `mod = 11`: `sar r/m32, imm8` (`REX.W = 0`, any `REX.B`). The count is masked to 5 bits; for a zero count the flags are unchanged, otherwise ZF/SF/PF follow the result (CF/OF/AF are not stated). -/
theorem cycle_sar_r32_imm8_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (hb : b.extractLsb' 6 2 = 3#2) (hr : b.extractLsb' 3 3 = 7#3) (i : BitVec 8) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := gpr32 f m
    let n := (i) &&& 31#8
    let v := a.sshiftRight' n
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = (f .GPR).set! m (v.setWidth 64) ∧
      (n ≠ 0 → f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
        f' .PF = Functions.compute_PF (v.setWidth 8)) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0xc1#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 i]) orc
      [⟨1, x⟩, ⟨1, 0xc1#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a n v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try intro hn) <;> (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, m, a, n, v] at *) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'] at *)
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; shift_close) | shift_close

set_option maxHeartbeats 0 in
/-- `REX.W C1 /7 ib` with `mod = 11`: `sar r/m64, imm8` (any `REX.B`). The count is masked to 6 bits; for a zero count the flags are unchanged, otherwise ZF/SF/PF follow the result (CF/OF/AF are not stated). -/
theorem cycle_sar_r64_imm8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (hb : b.extractLsb' 6 2 = 3#2) (hr : b.extractLsb' 3 3 = 7#3) (i : BitVec 8) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := (f .GPR)[m]!
    let n := (i) &&& 63#8
    let v := a.sshiftRight' n
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = (f .GPR).set! m v ∧
      (n ≠ 0 → f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
        f' .PF = Functions.compute_PF (v.setWidth 8)) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0xc1#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 i]) orc
      [⟨1, x⟩, ⟨1, 0xc1#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a n v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try intro hn) <;> (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, m, a, n, v] at *) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'] at *)
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; shift_close) | shift_close

end SafeJIT.X86
