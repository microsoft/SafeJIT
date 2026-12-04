import SafeJIT.X86.BridgeAluBase
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

/-! `sbb r/m32, imm8` (`83 /3 ib`, register form). -/

set_option maxHeartbeats 0 in
/-- `83 /3 ib` with `mod = 11`: `sbb r/m32, imm8`. -/
theorem cycle_sbb_r32_imm8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 3 5 = 27#5) (i : BitVec 8) :
    let m := (b.extractLsb' 0 3).toNat
    let a := gpr32 f m
    let c := i.signExtend 32
    let v := a - c - (f .CF).setWidth 32
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = (f .GPR).set! m (v.setWidth 64) ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.setWidth 33 < c.setWidth 33 + (f .CF).setWidth 33) ∧ f' .OF = BitVec.ofBool ((a.signExtend 33 - c.signExtend 33 - (f .CF).setWidth 33).msb != v.msb) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x83#8, .read (.AK_ifetch ()) (pc + 1) 1 b, .read (.AK_ifetch ()) (pc + 2) 1 i]) orc
      [⟨1, 0x83#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, m, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

end SafeJIT.X86
