import SafeJIT.X86.BridgeMemBase

/-! Shared helpers for the bridge lemmas of legacy SSE instructions. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ArchSem Register TWalk

/-- Write `v` to the XMM part (the low 128 bits) of a ZMM register, keeping the
upper bits, as legacy (non-VEX) SSE instructions do. -/
def setXmm (z : BitVec 512) (v : BitVec 128) : BitVec 512 :=
  (z.extractLsb' 128 384 ++ v).cast (by decide)

theorem idx_xreg (b : BitVec 8) (p : LeanX86.Prefixes) :
    Functions.modrm_xreg b p = (p.rex_r ++ b.extractLsb' 3 3).toNat := by
  simp [Functions.modrm_xreg, Sail.BitVec.extractLsb, BitVec.toNatInt, BitVec.extractLsb]

theorem idx_xreg0 (b : BitVec 8) :
    Functions.modrm_xreg b (Functions.default_prefixes ()) = (b.extractLsb' 3 3).toNat := by
  simp [Functions.modrm_xreg, Functions.default_prefixes, Sail.BitVec.extractLsb,
    BitVec.toNatInt, BitVec.extractLsb]
  simp [Int.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega

/-! `movd`/`movq` pick the operand size `if REX.W then 64 else 32`. Push the
size arithmetic and tests into the branches, so the walk is left with the
`REX.W` test, which it can decide. -/
@[twalk_simp] theorem ite_int_toNat (c : Prop) [Decidable c] (a b : Int) :
    (if c then a else b).toNat = if c then a.toNat else b.toNat := by split <;> rfl
@[twalk_simp] theorem ite_int_sub (c : Prop) [Decidable c] (a b k : Int) :
    (if c then a else b) - k = if c then a - k else b - k := by split <;> rfl
@[twalk_simp] theorem ite_int_add (c : Prop) [Decidable c] (a b k : Int) :
    (if c then a else b) + k = if c then a + k else b + k := by split <;> rfl
@[twalk_simp] theorem ite_nat_beq (c : Prop) [Decidable c] (a b k : Nat) :
    ((if c then a else b) == k) = if c then a == k else b == k := by split <;> rfl
@[twalk_simp] theorem ite_nat_eq (c : Prop) [Decidable c] (a b k : Nat) :
    ((if c then a else b) = k) = if c then a = k else b = k := by split <;> rfl
attribute [twalk_simp] Nat.reduceEqDiff Int.reduceEq Int.reduceSub Int.reduceAdd Int.reduceToNat

@[twalk_simp] theorem ite_prop_ft (c : Prop) [Decidable c] : (if c then False else True) = ¬c := by
  split <;> simp_all
@[twalk_simp] theorem ite_prop_tf (c : Prop) [Decidable c] : (if c then True else False) = c := by
  split <;> simp_all

theorem sailM_pure_bind {X Y : Type} (x : X) (g : X → SailM Y) : (pure x >>= g) = g x := rfl
theorem sailM_bind_assoc {X Y Z : Type} (m : SailM X) (g : X → SailM Y) (h : Y → SailM Z) :
    (m >>= g) >>= h = m >>= fun x => g x >>= h := bind_assoc_freeM m g h
theorem sailM_bind_pure {X : Type} (m : SailM X) : (m >>= pure) = m := by
  show FreeM.bind m pure = m
  induction m with
  | pure x => rfl
  | impure c k ih => exact congrArg (FreeM.impure c) (funext ih)

/-- `pxor`'s lane loop computes the plain 128-bit XOR (after marking each
lane for SIMD FP exception masking, which the walk then steps through). -/
@[twalk_simp] theorem packed_binop_xor (a b : BitVec 128) :
    Functions.packed_binop (k_vl := 128) .PB_Xor 32 a b = (do
      Functions.simd_fp_set_lane 0; Functions.simd_fp_set_lane 1
      Functions.simd_fp_set_lane 2; Functions.simd_fp_set_lane 3
      pure (a ^^^ b)) := by
  simp only [Functions.packed_binop, Functions.packed_elem_op]
  simp only [forIn, ForIn'.forIn', IntRange.forIn']
  repeat (rw [IntRange.forIn'.loop]; simp [Membership.mem, Functions.packed_elem_op_base,
    sailM_pure_bind, sailM_bind_assoc, sailM_bind_pure])
  congr 1; funext _; congr 1; funext _; congr 1; funext _; congr 1; funext _
  congr 1
  simp only [BitVec.updateSubrange, Functions.velem_nat, Sail.BitVec.extractLsb, Functions.zeros, updateSubrange'_eq,
    Sail.shiftr, BitVec.length, BitVec.zero]
  simp only [Int.cast_ofNat_Int, Int.reduceSub, Int.reduceMul, Int.reduceToNat, Nat.reduceSub,
    Nat.reduceAdd, Nat.sub_zero]
  bv_decide

/-- The 16-byte alignment test of `check_memref_alignment`, as a bit-vector test. -/
@[twalk_simp] theorem tmod16_eq_zero (a : BitVec 64) :
    (((a.toNat : Int).tmod 16) = 0) = (a.extractLsb' 0 4 = 0#4) := by
  rw [Int.tmod_eq_emod_of_nonneg (by omega), eq_iff_iff, ← BitVec.toNat_inj]
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
  omega

/-- `if true = true then a else b` in a width (a dependent position) can only be
reduced by `dsimp`; `simp` does not rewrite the `Decidable` instance since Lean 4.36. -/
theorem ite_true_eq_true_bool {α} (a b : α) :
    @ite α (true = true) (instDecidableEqBool true true) a b = a := rfl
theorem ite_false_eq_true_bool {α} (a b : α) :
    @ite α (false = true) (instDecidableEqBool false true) a b = b := rfl

/-- Close a register-file goal `f' .ZMM = (f .ZMM).set! r v` (or `.GPR`): strip
the common `set!` and decide the written value.  (`congr 1` and `decide` are far
too slow on 512-bit register vectors.) -/
macro "xmm_close" : tactic => `(tactic| (
  simp only [vectorUpdate, sail_mask_self, Sail.BitVec.extractLsb, Functions.zero_extend,
    Sail.BitVec.zeroExtend, Sail.BitVec.length, Sail.BitVec.truncate, BitVec.subInt, idx_xreg0, idx_xreg]
  (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
  first
  | with_reducible rfl
  | (refine congrArg (Vector.set! _ _) ?_
     (try simp only [setXmm, updateSubrange_eq, updateSubrange'_eq])
     bv_decide)))

/-- `mem_close` where a stored XMM value is only equal (not syntactically) to
the expected one: turn the `HEq`s of equal-width values into equations. -/
macro "sse_mem_close" : tactic => `(tactic| (
  (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
    Functions.acc_ifetch, List.cons.injEq, MemEv.read.injEq, MemEv.write.injEq,
    Sail.BitVec.length])
  (try twalk_fold)
  (try twalk_norm)
  (try twalk_fold)
  (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append', heq_eq_eq])
  all_goals first | trivial | exact HEq.rfl | (and_intros <;> first | trivial | exact HEq.rfl | bv_decide_ac)))

/-! The default segment of a memory operand is DS or SS, never FS/GS.  (The
walker can decide this once, but not reliably when the address is resolved a
second time, as for the alignment check of `movaps`/`movdqa`.) -/
@[twalk_simp] theorem resolve_seg_eq (p : Prefixes) (x : Nat) :
    Functions.resolve_seg p x = p.seg_override.getD x := by
  unfold Functions.resolve_seg; cases p.seg_override <;> rfl
@[twalk_simp] theorem seg_override_default :
    (Functions.default_prefixes ()).seg_override = none := rfl
attribute [twalk_simp] Option.getD_none
@[twalk_simp] theorem base_default_seg_eq_FS (b : BitVec 3) (m : Nat) (p : Prefixes) :
    (Functions.base_default_seg b m p = Functions.FS) = False := by
  simp only [Functions.base_default_seg, eq_iff_iff, iff_false]; split <;> decide
@[twalk_simp] theorem base_default_seg_eq_GS (b : BitVec 3) (m : Nat) (p : Prefixes) :
    (Functions.base_default_seg b m p = Functions.GS) = False := by
  simp only [Functions.base_default_seg, eq_iff_iff, iff_false]; split <;> decide
@[twalk_simp] theorem base_default_seg_bne_FS (b : BitVec 3) (m : Nat) (p : Prefixes) :
    (Functions.base_default_seg b m p != Functions.FS) = true := by
  simp only [Functions.base_default_seg]; split <;> decide
@[twalk_simp] theorem base_default_seg_bne_GS (b : BitVec 3) (m : Nat) (p : Prefixes) :
    (Functions.base_default_seg b m p != Functions.GS) = true := by
  simp only [Functions.base_default_seg]; split <;> decide

theorem ext64_setWidth_ext128 (y : BitVec 512) :
    (BitVec.setWidth 128 (y.extractLsb' 0 128)).extractLsb' 0 64 = y.extractLsb' 0 64 := by
  bv_decide
theorem sail_extractLsb_63 {n : Nat} (y : BitVec n) :
    Sail.BitVec.extractLsb y 63 0 = y.extractLsb' 0 64 := rfl
theorem sail_extractLsb_127 {n : Nat} (y : BitVec n) :
    Sail.BitVec.extractLsb y 127 0 = y.extractLsb' 0 128 := rfl
theorem ext64_setWidth (v : BitVec 64) : (BitVec.setWidth 128 v).extractLsb' 0 64 = v := by
  bv_decide

/-- Closes the ZMM conjunct of a scalar double operation. The arguments of the
opaque FP operation are normalised to `x.extractLsb' 0 64` first: `bv_decide`
treats the operation as an atom, so they must match syntactically. -/
macro "fp_close" : tactic => `(tactic| (
  simp only [vectorUpdate, sail_mask_self, sail_extractLsb_63, sail_extractLsb_127,
    Functions.zero_extend, Sail.BitVec.zeroExtend, Sail.BitVec.length,
    ext64_setWidth_ext128, ext64_setWidth, toNat_zero_append3, toNat_zero_append,
    toNat_zero_append']
  refine congrArg (Vector.set! _ _) ?_
  simp only [setXmm, updateSubrange_eq, updateSubrange'_eq]
  bv_decide))

end SafeJIT.X86
