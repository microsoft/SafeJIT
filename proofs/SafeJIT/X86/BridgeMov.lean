import SafeJIT.X86.Bridge
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option maxHeartbeats 0 in
/-- `B8+r id`: `mov r32, imm32` (`EAX`…`EDI`), zero-extending. -/
theorem cycle_mov_r32_imm (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (o : BitVec 8) (ho : o.extractLsb' 3 5 = 0b10111#5) (d : BitVec 32) :
    let r := (o.extractLsb' 0 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 5 ∧
      f' .GPR = (f .GPR).set! r (d.setWidth 64) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 o, .read (.AK_ifetch ()) (pc + 1) 4 d]) orc
      [⟨1, o⟩, ⟨4, d⟩] f cycle := by
  intro r
  have hi := idx_op 0#1 o 184 (by decide) (by decide) (by rw [ho])
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold)
    all_goals (try simp only [hi])
    · simp [vectorUpdate, r, Functions.zero_extend, Sail.BitVec.zeroExtend, Functions.sail_mask,
        Sail.BitVec.truncate, Sail.BitVec.length]
      all_goals idx_close
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX B8+r id` (`REX.W = 0`): `mov r32, imm32` (any register), zero-extending. -/
theorem cycle_mov_r32_imm_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5)
    (o : BitVec 8) (ho : o.extractLsb' 3 5 = 0b10111#5) (d : BitVec 32) :
    let r := (x.extractLsb' 0 1 ++ o.extractLsb' 0 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 6 ∧
      f' .GPR = (f .GPR).set! r (d.setWidth 64) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 o,
        .read (.AK_ifetch ()) (pc + 2) 4 d]) orc
      [⟨1, x⟩, ⟨1, o⟩, ⟨4, d⟩] f cycle := by
  intro r
  have hi := idx_op (x.extractLsb' 0 1) o 184 (by decide) (by decide) (by rw [ho])
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold)
    all_goals (try simp only [access_mask, Nat.reduceLT, hi])
    · simp [vectorUpdate, r, Functions.zero_extend, Sail.BitVec.zeroExtend, Functions.sail_mask,
        Sail.BitVec.truncate, Sail.BitVec.length]
      all_goals idx_close
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide
set_option maxHeartbeats 0 in
/-- `REX.W B8+r io`: `movabs r64, imm64` (any register). -/
theorem cycle_mov_r64_imm (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5)
    (o : BitVec 8) (ho : o.extractLsb' 3 5 = 0b10111#5) (d : BitVec 64) :
    let r := (x.extractLsb' 0 1 ++ o.extractLsb' 0 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 10 ∧
      f' .GPR = (f .GPR).set! r d ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 o,
        .read (.AK_ifetch ()) (pc + 2) 8 d]) orc
      [⟨1, x⟩, ⟨1, o⟩, ⟨8, d⟩] f cycle := by
  intro r
  have hi := idx_op (x.extractLsb' 0 1) o 184 (by decide) (by decide) (by rw [ho])
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold)
    all_goals (try simp only [access_mask, Nat.reduceLT, hi])
    · simp [vectorUpdate, r, Functions.zero_extend, Sail.BitVec.zeroExtend, Functions.sail_mask,
        Sail.BitVec.truncate, Sail.BitVec.length]
      all_goals idx_close
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide
end SafeJIT.X86
