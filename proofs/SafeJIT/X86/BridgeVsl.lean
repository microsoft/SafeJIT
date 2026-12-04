import SafeJIT.X86.BridgeMemAluBase
import SafeJIT.X86.BridgeMulBase

/-! Bridge lemmas needed by the VSLOC generator proofs (same shape as `proofs/tools/x86/genmem.py`'s). -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 0 in
/-- `REX.W 39 /r`: `cmp [base + index << scale], r64`; only flags change (sx0). -/
theorem cycle_vsl_cmp_rm_r64_sx0 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 0#2) (hb4 : b.extractLsb' 0 3 = 4#3) (s : BitVec 8) (hs : ¬(s.extractLsb' 3 3 = 4#3 ∧ x.extractLsb' 1 1 = 0#1)) (hs5 : s.extractLsb' 0 3 ≠ 5#3) (v : BitVec 64) (hea : Canonical ((f .GPR)[(x.extractLsb' 0 1 ++ s.extractLsb' 0 3).toNat]! + ((f .GPR)[(x.extractLsb' 1 1 ++ s.extractLsb' 3 3).toNat]! <<< s.extractLsb' 6 2))) :
    let m := (x.extractLsb' 0 1 ++ s.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    let ix := (x.extractLsb' 1 1 ++ s.extractLsb' 3 3).toNat
    let ea := (f .GPR)[m]! + ((f .GPR)[ix]! <<< s.extractLsb' 6 2)
    let a := v
    let c := (f .GPR)[r]!
    let res := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (res == 0) ∧ f' .SF = BitVec.ofBool res.msb ∧
      f' .PF = Functions.compute_PF (res.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧ f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x39#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 s, .read akData ea 8 v]) orc
      [⟨1, x⟩, ⟨1, 0x39#8⟩, ⟨1, b⟩, ⟨1, s⟩, ⟨8, v⟩] f cycle := by
  intro m r ix ea a c res
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  have hsc : s.extractLsb' 6 2 = 0#2 ∨ s.extractLsb' 6 2 = 1#2 ∨ s.extractLsb' 6 2 = 2#2 ∨ s.extractLsb' 6 2 = 3#2 := by bv_decide
  rcases hsc with hsc | hsc | hsc | hsc <;> (try simp only [hsc, BitVec.shiftLeft_eq', BitVec.reduceToNat] at hea) <;> twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, r, ix, ea, a, c, res, hsc, BitVec.shiftLeft_eq', BitVec.reduceToNat])
    all_goals (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; mem_close) | alum_close

set_option maxHeartbeats 0 in
/-- `99`: `cltd` (`cdq`), `EDX` := the sign of `EAX`, replicated (zero-extended). -/
theorem cycle_vsl_cltd (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 1 ∧
      f' .GPR = (f .GPR).set! 2 ((((gpr32 f 0).extractLsb' 31 1).signExtend 32).setWidth 64) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x99#8]) orc
      [⟨1, 0x99#8⟩] f cycle := by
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
      all_goals first | rfl | bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

end SafeJIT.X86
