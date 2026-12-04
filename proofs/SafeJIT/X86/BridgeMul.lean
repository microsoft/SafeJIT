import SafeJIT.X86.BridgeMulBase
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

/-! `imul`, `cltq`, `cqto` and sign-extending `mov r64, imm32`, register forms. -/

set_option maxHeartbeats 0 in
/-- `0F AF /r` with `mod = 11`: `imul r32, r/m32`. -/
theorem cycle_imul_r32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = (f .GPR).set! r ((gpr32 f r * gpr32 f m).setWidth 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x0f#8, .read (.AK_ifetch ()) (pc + 1) 1 0xaf#8, .read (.AK_ifetch ()) (pc + 2) 1 b]) orc
      [⟨1, 0x0f#8⟩, ⟨1, 0xaf#8⟩, ⟨1, b⟩] f cycle := by
  intro m r
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gprAt, m, r, idx_op]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      (try simp only [Functions.sign_extend, Functions.zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend,
        Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.signExtend_eq, BitVec.setWidth_eq, Functions.sail_mask,
        Sail.BitVec.truncate, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
        to_bits_truncate_mul, Functions.RAX, access_extract, Nat.reduceLT])
      (try twalk_fold)
      all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX 0F AF /r` with `mod = 11`: `imul r32, r/m32`. -/
theorem cycle_imul_r32_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = (f .GPR).set! r ((gpr32 f r * gpr32 f m).setWidth 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 0xaf#8, .read (.AK_ifetch ()) (pc + 3) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0x0f#8⟩, ⟨1, 0xaf#8⟩, ⟨1, b⟩] f cycle := by
  intro m r
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gprAt, m, r, idx_op]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      (try simp only [Functions.sign_extend, Functions.zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend,
        Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.signExtend_eq, BitVec.setWidth_eq, Functions.sail_mask,
        Sail.BitVec.truncate, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
        to_bits_truncate_mul, Functions.RAX, access_extract, Nat.reduceLT])
      (try twalk_fold)
      all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX.W 0F AF /r` with `mod = 11`: `imul r64, r/m64`. -/
theorem cycle_imul_r64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = (f .GPR).set! r ((f .GPR)[r]! * (f .GPR)[m]!) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 0xaf#8, .read (.AK_ifetch ()) (pc + 3) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0x0f#8⟩, ⟨1, 0xaf#8⟩, ⟨1, b⟩] f cycle := by
  intro m r
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gprAt, m, r, idx_op]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      (try simp only [Functions.sign_extend, Functions.zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend,
        Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.signExtend_eq, BitVec.setWidth_eq, Functions.sail_mask,
        Sail.BitVec.truncate, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
        to_bits_truncate_mul, Functions.RAX, access_extract, Nat.reduceLT])
      (try twalk_fold)
      all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX.W 6B /r ib` with `mod = 11`: `imul r64, r/m64, imm8`. -/
theorem cycle_imul_r64_imm8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) (i : BitVec 8) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = (f .GPR).set! r ((f .GPR)[m]! * i.signExtend 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x6b#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 i]) orc
      [⟨1, x⟩, ⟨1, 0x6b#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m r
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gprAt, m, r, idx_op]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      (try simp only [Functions.sign_extend, Functions.zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend,
        Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.signExtend_eq, BitVec.setWidth_eq, Functions.sail_mask,
        Sail.BitVec.truncate, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
        to_bits_truncate_mul, Functions.RAX, access_extract, Nat.reduceLT])
      (try twalk_fold)
      all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX.W 69 /r id` with `mod = 11`: `imul r64, r/m64, imm32`. -/
theorem cycle_imul_r64_imm32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) (i : BitVec 32) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 7 ∧
      f' .GPR = (f .GPR).set! r ((f .GPR)[m]! * i.signExtend 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x69#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 4 i]) orc
      [⟨1, x⟩, ⟨1, 0x69#8⟩, ⟨1, b⟩, ⟨4, i⟩] f cycle := by
  intro m r
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gprAt, m, r, idx_op]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      (try simp only [Functions.sign_extend, Functions.zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend,
        Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.signExtend_eq, BitVec.setWidth_eq, Functions.sail_mask,
        Sail.BitVec.truncate, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
        to_bits_truncate_mul, Functions.RAX, access_extract, Nat.reduceLT])
      (try twalk_fold)
      all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX.W 98`: `cltq` (`cdqe`). -/
theorem cycle_cltq (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5)  :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = (f .GPR).set! 0 ((gpr32 f 0).signExtend 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x98#8]) orc
      [⟨1, x⟩, ⟨1, 0x98#8⟩] f cycle := by
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gprAt, idx_op]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      (try simp only [Functions.sign_extend, Functions.zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend,
        Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.signExtend_eq, BitVec.setWidth_eq, Functions.sail_mask,
        Sail.BitVec.truncate, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
        to_bits_truncate_mul, Functions.RAX, access_extract, Nat.reduceLT])
      (try twalk_fold)
      all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX.W 99`: `cqto` (`cqo`), `RDX` := the sign of `RAX`, replicated. -/
theorem cycle_cqto (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5)  :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = (f .GPR).set! 2 (((f .GPR)[0]!.extractLsb' 63 1).signExtend 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x99#8]) orc
      [⟨1, x⟩, ⟨1, 0x99#8⟩] f cycle := by
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gprAt, idx_op]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      (try simp only [Functions.sign_extend, Functions.zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend,
        Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.signExtend_eq, BitVec.setWidth_eq, Functions.sail_mask,
        Sail.BitVec.truncate, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
        to_bits_truncate_mul, Functions.RAX, access_extract, Nat.reduceLT])
      (try twalk_fold)
      all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX.W C7 /0 id` with `mod = 11`: `mov r64, imm32`, sign-extending. -/
theorem cycle_mov_r64_simm32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8) (hb : b.extractLsb' 3 5 = 0b11000#5) (i : BitVec 32) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 7 ∧
      f' .GPR = (f .GPR).set! m (i.signExtend 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0xc7#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 4 i]) orc
      [⟨1, x⟩, ⟨1, 0xc7#8⟩, ⟨1, b⟩, ⟨4, i⟩] f cycle := by
  intro m
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, gprAt, m, idx_op]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      (try simp only [Functions.sign_extend, Functions.zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend,
        Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.signExtend_eq, BitVec.setWidth_eq, Functions.sail_mask,
        Sail.BitVec.truncate, BitVec.extractLsb, Nat.reduceSub, Nat.reduceAdd, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
        to_bits_truncate_mul, Functions.RAX, access_extract, Nat.reduceLT])
      (try twalk_fold)
      all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

end SafeJIT.X86
