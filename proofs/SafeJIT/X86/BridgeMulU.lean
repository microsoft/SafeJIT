import SafeJIT.X86.BridgeDiv
namespace SafeJIT.X86
open LeanX86 Sail Sail.ArchSem Register TWalk
set_option linter.unusedSimpArgs false

theorem to_bits_truncate_umul {l : Nat} (a c : BitVec 64) :
    Functions.to_bits_truncate (l := l) (BitVec.toNatInt a * BitVec.toNatInt c) =
      a.setWidth l * c.setWidth l := by
  simp only [Functions.to_bits_truncate, get_slice_int0, BitVec.toNatInt, Int.ofNat_eq_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_mul, BitVec.toNat_setWidth]
  rw [← Int.natCast_mul, ← Nat.mul_mod]
  omega

theorem bv_getElem!_zero {n : Nat} (x : BitVec (n + 1)) : x[0]! = x.getLsbD 0 := by
  rw [getElem!_pos x 0 (by omega), BitVec.getLsbD_eq_getElem]

/-- The model's `is_nonzero` (bit 0 of a 512-bit or-reduction) on a 64-bit value. -/
theorem is_nonzero64 (v : BitVec 64) :
    Functions.is_nonzero v = if v = 0 then 0#1 else 1#1 := by
  unfold Functions.is_nonzero Functions.or_reduce
  simp only [BitVec.access, Functions.zero_extend, Sail.BitVec.zeroExtend, Sail.shiftr]
  rw [bv_getElem!_zero (n := 511), bv_getElem!_zero (n := 0)]
  simp
  split <;> bv_decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `REX.W F7 /4` with `mod = 11`: `mul r64` (any `REX.B`). `RDX:RAX` receives the 128-bit product of
`RAX` and `r/m`; `CF` and `OF` say whether the high half is nonzero, and `SF`/`ZF`/`AF`/`PF` are undefined. -/
theorem cycle_mul_r64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (b : BitVec 8)
    (hb : b.extractLsb' 3 5 = 0b11100#5) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let p := ((f .GPR)[0]!).setWidth 128 * ((f .GPR)[m]!).setWidth 128
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = ((f .GPR).set! 0 (p.setWidth 64)).set! 2 (p.extractLsb' 64 64) ∧
      f' .CF = (if p.extractLsb' 64 64 = 0 then 0#1 else 1#1) ∧ f' .OF = f' .CF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 x, .read akFetch (pc + 1) 1 0xf7#8, .read akFetch (pc + 2) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0xf7#8⟩, ⟨1, b⟩] f cycle := by
  intro m p
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr32, m, p]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals try simp only [BitVec.setWidth_eq, to_bits_truncate_umul, Sail.BitVec.extractLsb, Functions.RAX,
      Functions.RDX, Int.reduceSub, Int.reduceMul, Int.reduceAdd, Int.reduceToNat, Nat.reduceSub,
      Nat.reduceAdd]
    all_goals try simp only [Int.cast_ofNat_Int, Int.reduceSub, Int.reduceMul, Int.reduceAdd, Int.reduceToNat,
      Nat.reduceSub, Nat.reduceAdd]
    · simp only [vectorUpdate]; congr 2 <;> bv_decide
    · erw [is_nonzero64]; split <;> split <;> first | rfl | bv_decide
    · simp only [Functions.acc_ifetch, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide
end SafeJIT.X86
