import JuicySteakX86.Bridge

/-! Shared helpers for the ALU bridge lemmas. -/
namespace JuicySteak.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-! `group1_op` on a ModRM `reg` field fixed by a hypothesis (for twalk). -/

@[twalk_rw] theorem group1_op_add (y : BitVec 3) (h : y = 0#3) :
    Functions.group1_op y.toNat = .ALU_ADD := by subst h; rfl
@[twalk_rw] theorem group1_op_or (y : BitVec 3) (h : y = 1#3) :
    Functions.group1_op y.toNat = .ALU_OR := by subst h; rfl
@[twalk_rw] theorem group1_op_adc (y : BitVec 3) (h : y = 2#3) :
    Functions.group1_op y.toNat = .ALU_ADC := by subst h; rfl
@[twalk_rw] theorem group1_op_sbb (y : BitVec 3) (h : y = 3#3) :
    Functions.group1_op y.toNat = .ALU_SBB := by subst h; rfl
@[twalk_rw] theorem group1_op_and (y : BitVec 3) (h : y = 4#3) :
    Functions.group1_op y.toNat = .ALU_AND := by subst h; rfl
@[twalk_rw] theorem group1_op_sub (y : BitVec 3) (h : y = 5#3) :
    Functions.group1_op y.toNat = .ALU_SUB := by subst h; rfl
@[twalk_rw] theorem group1_op_xor (y : BitVec 3) (h : y = 6#3) :
    Functions.group1_op y.toNat = .ALU_XOR := by subst h; rfl
@[twalk_rw] theorem group1_op_cmp (y : BitVec 3) (h : y = 7#3) :
    Functions.group1_op y.toNat = .ALU_CMP := by subst h; rfl

theorem toNat_zero_append3 (y : BitVec 3) :
    (@HAppend.hAppend (BitVec 1) (BitVec 3) (BitVec 4) _ 0#1 y).toNat = y.toNat := by
  erw [BitVec.toNat_append]; simp
theorem toNat_zero_append {k : Nat} (y : BitVec k) : ((0#1 : BitVec 1) ++ y).toNat = y.toNat := by
  simp [BitVec.toNat_append]
theorem toNat_zero_append' {k : Nat} (y : BitVec k) : ((0 : BitVec 1) ++ y).toNat = y.toNat := by
  simp [BitVec.toNat_append]

/-- Makes `bv_decide` create its `ALUOp` enum helpers here once (in a `theorem`:
an `example` does not keep them), so the lemma
files that use it can be imported together. -/
theorem aluOp_bv_decide_init (o : ALUOp) (h : o = .ALU_CMP) : o ≠ .ALU_ADD := by bv_decide

/-- Close an ALU leaf goal (result, flag, or event list). -/
macro "alu_close" : tactic => `(tactic| (
  (try simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend,
    Sail.BitVec.signExtend, Sail.BitVec.extractLsb, Functions.sail_mask, Sail.BitVec.truncate,
    Functions.compute_PF, Functions.juicy_access_kind,
    List.cons.injEq, MemEv.read.injEq, Sail.BitVec.length])
  (try twalk_fold)
  (try twalk_norm)
  (try twalk_fold)
  (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
  all_goals first | trivial | exact HEq.rfl | (and_intros <;> first | trivial | exact HEq.rfl | bv_decide)))

end JuicySteak.X86
