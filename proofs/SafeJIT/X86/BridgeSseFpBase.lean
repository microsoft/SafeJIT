import SafeJIT.X86.BridgeSseBase

/-! Helpers for SSE floating-point compares and conversions, unpacks and
`movmskpd`/`cmpnlesd`. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-- The flags `comisd`/`ucomisd` set from a compare result. -/
def cmpZF : FPCompareResult → BitVec 1
  | .FP_UNORDERED | .FP_EQ => 1#1 | _ => 0#1
def cmpPF : FPCompareResult → BitVec 1
  | .FP_UNORDERED => 1#1 | _ => 0#1
def cmpCF : FPCompareResult → BitVec 1
  | .FP_UNORDERED | .FP_LT => 1#1 | _ => 0#1

/-- Makes `bv_decide` realize its `FPCompareResult` enum helpers
(`FPCompareResult.enumToBitVec`, ...) here.  Otherwise every module that runs
`bv_decide` with a compare result in context realizes its own copy, and
importing two of them fails with "environment already contains". -/
theorem fpCompareResult_bv_realize (c : FPCompareResult) (x : BitVec 1)
    (h : (c == .FP_UNORDERED) = true)
    (hx : x = (if (c == .FP_UNORDERED) = true then 1#1 else 0#1)) : x = 1#1 := by
  bv_decide

/-- `set_eflags_fp_compare` without the match on the compare result. twalk
stops at it (`twalk.stop`) and rewrites with this. -/
theorem set_eflags_fp_compare_eq {k : Nat} (a b : BitVec k) (s : Bool) :
    Functions.set_eflags_fp_compare a b s = (do
      let c ← Functions.fp_compare_sig a b s
      writeReg ZF (cmpZF c); writeReg PF (cmpPF c); writeReg CF (cmpCF c)
      writeReg OF 0#1; writeReg SF 0#1; writeReg AF 0#1) := by
  unfold Functions.set_eflags_fp_compare
  simp only [bind_assoc]
  congr 1; funext c; cases c <;> simp only [bind_assoc] <;> rfl

theorem ext64_ext128 (y : BitVec 512) :
    (y.extractLsb' 0 128).extractLsb' 0 64 = y.extractLsb' 0 64 := by
  bv_decide

/-- Closes a flag conjunct of a compare: the compared values are normalised to
`x.extractLsb' 0 64`. -/
macro "cmp_close" : tactic => `(tactic| (
  first
  | rfl
  | (simp only [sail_mask_self, sail_extractLsb_63, sail_extractLsb_127, BitVec.setWidth_eq, ext64_ext128,
    toNat_zero_append3, toNat_zero_append, toNat_zero_append', Sail.BitVec.length] <;> rfl)))

/-- The lane loops of `punpckldq`/`punpcklqdq` (xmm form). -/
theorem packed_unpack_dq (a b : BitVec 128) :
    Functions.packed_unpack (k_vl := 128) 32 0 a b =
      b.extractLsb' 32 32 ++ a.extractLsb' 32 32 ++ b.extractLsb' 0 32 ++ a.extractLsb' 0 32 := by
  simp only [Functions.packed_unpack]
  simp only [forIn, ForIn'.forIn', IntRange.forIn']
  repeat (rw [IntRange.forIn'.loop]; simp [Membership.mem])
  simp only [BitVec.updateSubrange, Sail.BitVec.extractLsb, Functions.zeros, updateSubrange'_eq,
    BitVec.length, BitVec.zero]
  bv_decide
theorem packed_unpack_qdq (a b : BitVec 128) :
    Functions.packed_unpack (k_vl := 128) 64 0 a b = b.extractLsb' 0 64 ++ a.extractLsb' 0 64 := by
  simp only [Functions.packed_unpack]
  simp only [forIn, ForIn'.forIn', IntRange.forIn']
  repeat (rw [IntRange.forIn'.loop]; simp [Membership.mem])
  simp only [BitVec.updateSubrange, Sail.BitVec.extractLsb, Functions.zeros, updateSubrange'_eq,
    BitVec.length, BitVec.zero]
  bv_decide
theorem ext63_ext127 (x : BitVec 512) :
    BitVec.extractLsb 63 0 (BitVec.extractLsb 127 0 x) = x.extractLsb' 0 64 := by
  simp only [BitVec.extractLsb]; bv_decide

theorem ext32_setWidth (x : BitVec 64) :
    BitVec.setWidth 32 (Sail.BitVec.extractLsb x 31 0) = x.extractLsb' 0 32 := by
  simp only [Sail.BitVec.extractLsb, BitVec.extractLsb]; bv_decide

theorem bv_getElem!_eq {n : Nat} (x : BitVec n) (i : Nat) : x[i]! = x.getLsbD i := by
  by_cases h : i < n
  · simp [getElem!_pos x i h, BitVec.getLsbD_eq_getElem h]
  · simp [getElem!_neg x i h, BitVec.getLsbD_of_ge x i (by omega)]

/-- Closes the GPR/ZMM conjunct of an unpack, `movmskpd` or `cmpnlesd`. -/
macro "sse_close2" : tactic => `(tactic| (
  simp only [vectorUpdate, sail_mask_self, sail_extractLsb_63, sail_extractLsb_127,
    Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend,
    Sail.BitVec.extractLsb, Sail.BitVec.length, BitVec.setWidth_eq, ext64_setWidth_ext128,
    ext64_setWidth, ext64_ext128, packed_unpack_dq, packed_unpack_qdq, toNat_zero_append3,
    toNat_zero_append, toNat_zero_append', idx_xreg0, idx_xreg, BitVec.access, bv_getElem!_eq, ext63_ext127]
  first
  | with_reducible rfl
  | (refine congrArg (Vector.set! _ _) ?_
     (try simp only [setXmm, updateSubrange_eq, updateSubrange'_eq])
     bv_decide)))

end SafeJIT.X86
