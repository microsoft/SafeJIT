import SafeJIT.X86.BridgeMemBase

/-! One-byte `nop` (`90`) and `xchg ax, ax` (`66 90`). -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option maxHeartbeats 0 in
/-- `90`: `nop`. -/
theorem cycle_nop1 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 1 ∧ f' .GPR = f .GPR ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x90#8]) orc
      [⟨1, 0x90#8⟩] f cycle := by
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals first | rfl | mem_close

set_option maxHeartbeats 0 in
/-- `66 90`: `xchg ax, ax`, a 2-byte `nop`. -/
theorem cycle_nop2 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧ f' .GPR = f .GPR ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x66#8, .read (.AK_ifetch ()) (pc + 1) 1 0x90#8]) orc
      [⟨1, 0x66#8⟩, ⟨1, 0x90#8⟩] f cycle := by
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals first | rfl | mem_close

end SafeJIT.X86
