import SafeJIT.X86.BridgeMemBase

/-! `push imm8` / `push imm32`: the immediate is sign-extended and pushed as
8 bytes. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option maxHeartbeats 0 in
/-- `6A ib`: `push imm8`. -/
theorem cycle_push_imm8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (i : BitVec 8) :
    let sp := (f .GPR)[4]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = (f .GPR).set! 4 (sp - 8) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x6a#8, .read (.AK_ifetch ()) (pc + 1) 1 i,
        .write (sp - 8) 8 (i.signExtend 64)]) orc
      [⟨1, 0x6a#8⟩, ⟨1, i⟩] f cycle := by
  intro sp
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [Functions.RSP, sp])
    all_goals first | rfl | (simp [BitVec.subInt]; done) | skip
    all_goals
      simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
        Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
        Functions.juicy_access_kind, List.cons.injEq, MemEv.read.injEq, MemEv.write.injEq,
        Sail.BitVec.length]
      (try twalk_fold)
      (try twalk_norm)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide | (simp; done)

set_option maxHeartbeats 0 in
/-- `68 id`: `push imm32`. -/
theorem cycle_push_imm32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (i : BitVec 32) :
    let sp := (f .GPR)[4]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 5 ∧
      f' .GPR = (f .GPR).set! 4 (sp - 8) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x68#8, .read (.AK_ifetch ()) (pc + 1) 4 i,
        .write (sp - 8) 8 (i.signExtend 64)]) orc
      [⟨1, 0x68#8⟩, ⟨4, i⟩] f cycle := by
  intro sp
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [Functions.RSP, sp])
    all_goals first | rfl | (simp [BitVec.subInt]; done) | skip
    all_goals
      simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
        Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
        Functions.juicy_access_kind, List.cons.injEq, MemEv.read.injEq, MemEv.write.injEq,
        Sail.BitVec.length]
      (try twalk_fold)
      (try twalk_norm)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide | (simp; done)
end SafeJIT.X86
