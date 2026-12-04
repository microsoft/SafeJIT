import SafeJIT.X86.BridgeAluBase
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

/-! `sbb r/m32, r32` (`19 /r`, register form): subtract with borrow. `CF` is the borrow out of `a - c - CF`; `OF` is the signed overflow. -/

set_option maxHeartbeats 0 in
/-- `19 /r` with `mod = 11`: `sbb r/m32, r32`. -/
theorem cycle_sbb_rr32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    let a := gpr32 f m
    let c := gpr32 f r
    let v := a - c - (f .CF).setWidth 32
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = (f .GPR).set! m (v.setWidth 64) ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.setWidth 33 < c.setWidth 33 + (f .CF).setWidth 33) ∧ f' .OF = BitVec.ofBool ((a.signExtend 33 - c.signExtend 33 - (f .CF).setWidth 33).msb != v.msb) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x19#8, .read (.AK_ifetch ()) (pc + 1) 1 b]) orc
      [⟨1, 0x19#8⟩, ⟨1, b⟩] f cycle := by
  intro m r a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, r, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `REX 19 /r` with `mod = 11`: `sbb r/m32, r32` (`REX.W = 0`, any `REX.R`/`REX.B`). -/
theorem cycle_sbb_rr32_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    let a := gpr32 f m
    let c := gpr32 f r
    let v := a - c - (f .CF).setWidth 32
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = (f .GPR).set! m (v.setWidth 64) ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.setWidth 33 < c.setWidth 33 + (f .CF).setWidth 33) ∧ f' .OF = BitVec.ofBool ((a.signExtend 33 - c.signExtend 33 - (f .CF).setWidth 33).msb != v.msb) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x19#8, .read (.AK_ifetch ()) (pc + 2) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0x19#8⟩, ⟨1, b⟩] f cycle := by
  intro m r a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, r, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

end SafeJIT.X86
