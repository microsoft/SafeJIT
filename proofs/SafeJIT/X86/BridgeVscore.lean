import SafeJIT.X86.BridgeMemAluBase

/-! Bridge lemmas needed by the VSCORE generator proofs (same shape as `proofs/tools/x86/genmem.py`'s). -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 0 in
/-- `39 /r`: `cmp [base + disp32], r32`; only flags change (d32). -/
theorem cycle_vscore_cmp_rm_r32_d32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 2#2) (hb4 : b.extractLsb' 0 3 ≠ 4#3) (d : BitVec 32) (v : BitVec 32) (hea : Canonical ((f .GPR)[(0#1 ++ b.extractLsb' 0 3).toNat]! + d.signExtend 64)) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    let ea := (f .GPR)[m]! + d.signExtend 64
    let a := v
    let c := gpr32 f r
    let res := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 6 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (res == 0) ∧ f' .SF = BitVec.ofBool res.msb ∧
      f' .PF = Functions.compute_PF (res.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧ f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x39#8, .read (.AK_ifetch ()) (pc + 1) 1 b, .read (.AK_ifetch ()) (pc + 2) 4 d, .read akData ea 4 v]) orc
      [⟨1, 0x39#8⟩, ⟨1, b⟩, ⟨4, d⟩, ⟨4, v⟩] f cycle := by
  intro m r ea a c res
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, r, ea, a, c, res])
    all_goals (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; mem_close) | alum_close

end SafeJIT.X86
