import SafeJIT.X86.BridgeMemAluBase

/-! Bridge lemmas needed by the group-w7 generator proofs (same shape as `proofs/tools/x86/genmem.py`'s). -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 0 in
/-- `39 /r`: `cmp [base], r32`; only flags change (m0). -/
theorem cycle_w7_cmp_rm_r32_m0 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 0#2) (hb4 : b.extractLsb' 0 3 ≠ 4#3) (hb5 : b.extractLsb' 0 3 ≠ 5#3) (v : BitVec 32) (hea : Canonical ((f .GPR)[(0#1 ++ b.extractLsb' 0 3).toNat]!)) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    let ea := (f .GPR)[m]!
    let a := v
    let c := gpr32 f r
    let res := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (res == 0) ∧ f' .SF = BitVec.ofBool res.msb ∧
      f' .PF = Functions.compute_PF (res.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧ f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x39#8, .read (.AK_ifetch ()) (pc + 1) 1 b, .read akData ea 4 v]) orc
      [⟨1, 0x39#8⟩, ⟨1, b⟩, ⟨4, v⟩] f cycle := by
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

set_option maxHeartbeats 0 in
/-- `REX 39 /r`: `cmp [base + disp32], r32`; only flags change (d32). -/
theorem cycle_w7_cmp_rm_r32_d32_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 2#2) (hb4 : b.extractLsb' 0 3 ≠ 4#3) (d : BitVec 32) (v : BitVec 32) (hea : Canonical ((f .GPR)[(x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat]! + d.signExtend 64)) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    let ea := (f .GPR)[m]! + d.signExtend 64
    let a := v
    let c := gpr32 f r
    let res := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 7 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (res == 0) ∧ f' .SF = BitVec.ofBool res.msb ∧
      f' .PF = Functions.compute_PF (res.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧ f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x39#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 4 d, .read akData ea 4 v]) orc
      [⟨1, x⟩, ⟨1, 0x39#8⟩, ⟨1, b⟩, ⟨4, d⟩, ⟨4, v⟩] f cycle := by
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

set_option maxHeartbeats 0 in
/-- `REX.W 63 /r`: `movsxd r64, [base + index << scale + disp8]` (sx8). -/
theorem cycle_w7_movsxd_r64_sx8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 1#2) (hb4 : b.extractLsb' 0 3 = 4#3) (s : BitVec 8) (hs : ¬(s.extractLsb' 3 3 = 4#3 ∧ x.extractLsb' 1 1 = 0#1)) (d : BitVec 8) (v : BitVec 32) (hea : Canonical ((f .GPR)[(x.extractLsb' 0 1 ++ s.extractLsb' 0 3).toNat]! + ((f .GPR)[(x.extractLsb' 1 1 ++ s.extractLsb' 3 3).toNat]! <<< s.extractLsb' 6 2) + d.signExtend 64)) :
    let m := (x.extractLsb' 0 1 ++ s.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    let ix := (x.extractLsb' 1 1 ++ s.extractLsb' 3 3).toNat
    let ea := (f .GPR)[m]! + ((f .GPR)[ix]! <<< s.extractLsb' 6 2) + d.signExtend 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 5 ∧
      f' .GPR = (f .GPR).set! r (v.signExtend 64) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x63#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 s, .read (.AK_ifetch ()) (pc + 4) 1 d, .read akData ea 4 v]) orc
      [⟨1, x⟩, ⟨1, 0x63#8⟩, ⟨1, b⟩, ⟨1, s⟩, ⟨1, d⟩, ⟨4, v⟩] f cycle := by
  intro m r ix ea
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  have hsc : s.extractLsb' 6 2 = 0#2 ∨ s.extractLsb' 6 2 = 1#2 ∨ s.extractLsb' 6 2 = 2#2 ∨ s.extractLsb' 6 2 = 3#2 := by bv_decide
  rcases hsc with hsc | hsc | hsc | hsc <;> (try simp only [hsc, BitVec.shiftLeft_eq', BitVec.reduceToNat] at hea) <;> twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, r, ix, ea, hsc, BitVec.shiftLeft_eq', BitVec.reduceToNat])
    all_goals (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; mem_close) | mem_close

end SafeJIT.X86
