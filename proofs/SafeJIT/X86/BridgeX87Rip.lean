import SafeJIT.X86.BridgeX87Any

/-! `fldl disp(%rip)` without assumptions on the x87 register stack (like
`SafeJIT.X86.BridgeX87Any`): it keeps the integer and vector registers and reads only its
operand. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ArchSem Register TWalk

/-- `x87_close` with `bv_omega` for the address arithmetic. -/
macro "x87r_close" : tactic => `(tactic| (
  first
  | rfl
  | (simp only [to_bits_truncate_toNat, update_eq, updateSubrange_eq, updateSubrange'_eq,
      List.cons.injEq, MemEv.read.injEq, and_true, BitVec.addInt]
     (try dsimp only [RegisterType])
     all_goals first | rfl | (and_intros <;> first | rfl | bv_omega))
  | ((try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
      Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
      Functions.acc_ifetch, List.cons.injEq, MemEv.read.injEq, MemEv.write.injEq,
      Sail.BitVec.length])
     (try twalk_fold)
     (try twalk_norm)
     (try twalk_fold)
     (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append', heq_eq_eq])
     all_goals first | trivial | exact HEq.rfl | (and_intros <;> first | trivial | exact HEq.rfl | bv_omega))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cycle_fldl_rip_any (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (d : BitVec 32) (v : BitVec 64)
    (hea : Canonical (pc + 6 + d.signExtend 64)) :
    let ea := pc + 6 + d.signExtend 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 6 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read akFetch pc 1 0xdd#8, .read akFetch (pc + 1) 1 0x05#8,
        .read akFetch (pc + 2) 4 d,
        .read akData ea 8 v]) orc
      [⟨1, 0xdd#8⟩, ⟨1, 0x05#8⟩, ⟨4, d⟩, ⟨8, v⟩] f cycle := by
  intro ea
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  twalk
  all_goals
    x87_norm
    first
    | contradiction
    | refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *] <;> (try dsimp only [RegisterType] at *) <;> bv_decide
      · simp only [BitVec.addInt]; bv_omega
      all_goals (try simp only [ea])
      all_goals x87r_close

end SafeJIT.X86
