import SafeJIT.RV.Jit.TyLen

open Std.Do SafeJIT.Jit
set_option mvcgen.warning false

/-!
# The deopt snapshot is kept

`SK σ s`: the snapshot (`spb`, `spk`, `spa`) and the `virt` flag of `s` are `σ`, and the
pending base is at least `b`. The code of an instruction and the flushes keep this (the pending
base only drops to the slot an instruction stores).
-/

namespace SafeJIT.Jit

/-- The kept data: a lower bound for the pending base, the snapshot and the `virt` flag. -/
structure SnapK where
  b : Nat
  spb : Nat
  spk : List Nat
  spa : List (BitVec 64)
  virt : Bool

def SK (σ : SnapK) (s : JS) : Prop :=
  σ.b ≤ s.pb ∧ s.spb = σ.spb ∧ s.spk = σ.spk ∧ s.spa = σ.spa ∧ s.virt = σ.virt

attribute [local spec] ADD SUB SLT SLTU XOR OR AND MUL DIV REM ADDW SUBW SLLW SRLW SRAW ADDI SLTIU XORI ANDI
  SLLI SRLI ADDIW LD LWU SD SW LUI JALR SEXT_W FADD_D FSUB_D FMUL_D FDIV_D FNEG_D FLE_D FLT_D FEQ_D FCVT_D_W
  FMV_X_D FMV_D_X len stackOff stypeAt

variable {σ : SnapK}

namespace SK

macro "tl" : tactic => `(tactic| all_goals (try simp_all +zetaDelta [SK]) <;> (try omega))

theorem put_spec (w : W) :
    ⦃fun _ s => ⌜SK σ s⌝⦄ (put w : JM Unit) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [put] <;> tl

attribute [local spec] put_spec

theorem fail_spec : ⦃fun _ s => ⌜SK σ s⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [fail] <;> tl
theorem patchTo_spec (a t) : ⦃fun _ s => ⌜SK σ s⌝⦄ (patchTo a t : JM Unit) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [patchTo] <;> tl
attribute [local spec] fail_spec patchTo_spec
theorem branchFwd_spec (f a b) : ⦃fun _ s => ⌜SK σ s⌝⦄ (branchFwd f a b) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [branchFwd] <;> tl
theorem setPcMap_spec (j v) : ⦃fun _ s => ⌜SK σ s⌝⦄ (setPcMap j v) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [setPcMap] <;> tl
theorem patchHere_spec (a) : ⦃fun _ s => ⌜SK σ s⌝⦄ (patchHere a : JM Unit) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [patchHere] <;> tl
attribute [local spec] branchFwd_spec setPcMap_spec patchHere_spec
theorem LI_spec (rd : Nat) (v : Int) : ⦃fun _ s => ⌜SK σ s⌝⦄ (LI rd v) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  induction v using LI.induct with
  | case1 v h => rw [LI, if_pos h]; mvcgen
  | case2 v h1 h2 => rw [LI, if_neg h1, if_pos h2]; mvcgen
  | case3 v h1 h2 ih => rw [LI, if_neg h1, if_neg h2]; mvcgen [ih] <;> tl
attribute [local spec] LI_spec
theorem LDX_spec (rd b off) : ⦃fun _ s => ⌜SK σ s⌝⦄ (LDX rd b off) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by mvcgen [LDX] <;> tl
theorem SDX_spec (rd b off) : ⦃fun _ s => ⌜SK σ s⌝⦄ (SDX rd b off) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by mvcgen [SDX] <;> tl
theorem jumpFwd_spec : ⦃fun _ s => ⌜SK σ s⌝⦄ jumpFwd ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by mvcgen [jumpFwd] <;> tl
theorem jumpBack_spec (t) : ⦃fun _ s => ⌜SK σ s⌝⦄ (jumpBack t) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by mvcgen [jumpBack] <;> tl
theorem jumpToPc_spec (t) : ⦃fun _ s => ⌜SK σ s⌝⦄ (jumpToPc t) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [jumpToPc, jumpBack_spec] <;> tl
attribute [local spec] LDX_spec SDX_spec jumpFwd_spec jumpBack_spec jumpToPc_spec
theorem jumpToPcUnless_spec (f a b t) :
    ⦃fun _ s => ⌜SK σ s⌝⦄ (jumpToPcUnless f a b t) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by mvcgen [jumpToPcUnless] <;> tl
theorem deoptIf_spec (f a b) : ⦃fun _ s => ⌜SK σ s⌝⦄ (deoptIf f a b) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [deoptIf] <;> tl
theorem spillN_spec (l n) : ⦃fun _ s => ⌜SK σ s⌝⦄ (spillN l n) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [spillN] <;> tl
  | succ n ih => mvcgen [spillN, ih] <;> tl
theorem fillN_spec (l n) : ⦃fun _ s => ⌜SK σ s⌝⦄ (fillN l n) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [fillN] <;> tl
  | succ n ih => mvcgen [fillN, ih] <;> tl
attribute [local spec] spillN_spec fillN_spec
theorem spillLocals_spec : ⦃fun _ s => ⌜SK σ s⌝⦄ spillLocals ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [spillLocals, nlreg] <;> tl
theorem fillLocals_spec : ⦃fun _ s => ⌜SK σ s⌝⦄ fillLocals ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [fillLocals, nlreg] <;> tl
attribute [local spec] spillLocals_spec fillLocals_spec
theorem callHelper_spec (h) : ⦃fun _ s => ⌜SK σ s⌝⦄ (callHelper h) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [callHelper] <;> tl
theorem loadLocal_spec (r l) : ⦃fun _ s => ⌜SK σ s⌝⦄ (loadLocal r l) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [loadLocal] <;> tl
theorem boxInt_spec (r) : ⦃fun _ s => ⌜SK σ s⌝⦄ (boxInt r) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by mvcgen [boxInt] <;> tl
attribute [local spec] loadLocal_spec boxInt_spec
theorem loadConst_spec (r v) : ⦃fun _ s => ⌜SK σ s⌝⦄ (loadConst r v) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [loadConst] <;> tl
attribute [local spec] loadConst_spec
theorem loadStack_spec (r k) : ⦃fun _ s => ⌜SK σ s⌝⦄ (loadStack r k) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [loadStack] <;> tl
theorem setPending_spec (k t a) : ⦃fun _ s => ⌜SK σ s ∧ σ.b ≤ k.toNat⌝⦄ (setPending k t a) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [setPending] <;> tl <;> split <;> omega
attribute [local spec] setPending_spec
theorem storeStack_spec (r k t) : ⦃fun _ s => ⌜SK σ s ∧ σ.b ≤ k.toNat⌝⦄ (storeStack r k t) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [storeStack] <;> tl
theorem materialize_spec (k t a) : ⦃fun _ s => ⌜SK σ s⌝⦄ (materialize k t a) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [materialize] <;> tl
attribute [local spec] materialize_spec
theorem flushN_spec (k n) : ⦃fun _ s => ⌜SK σ s⌝⦄ (flushN k n) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [flushN] <;> tl
  | succ n ih => mvcgen [flushN, ih] <;> tl
attribute [local spec] flushN_spec
theorem flushBelow_spec (n) : ⦃fun _ s => ⌜SK σ s⌝⦄ (flushBelow n) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [flushBelow] <;> tl
theorem convLocal_spec (l k n) : ⦃fun _ s => ⌜SK σ s⌝⦄ (convLocal l k n) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [convLocal] <;> tl
  | succ n ih => mvcgen [convLocal, ih] <;> tl
theorem stubN_spec (k n) : ⦃fun _ s => ⌜SK σ s⌝⦄ (stubN k n) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [stubN] <;> tl
  | succ n ih => mvcgen [stubN, ih] <;> tl
theorem virtKeep_spec (pc op d) : ⦃fun _ s => ⌜SK σ s⌝⦄ (virtKeep pc op d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [virtKeep] <;> tl
attribute [local spec] flushBelow_spec convLocal_spec stubN_spec virtKeep_spec
theorem refine_spec (k t) : ⦃fun _ s => ⌜SK σ s⌝⦄ (refine k t) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [refine] <;> tl
theorem forgetAll_spec : ⦃fun _ s => ⌜SK σ s⌝⦄ forgetAll ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [forgetAll] <;> tl
attribute [local spec] jumpToPcUnless_spec deoptIf_spec callHelper_spec loadStack_spec storeStack_spec
  refine_spec forgetAll_spec
theorem guardInt_spec (r k) : ⦃fun _ s => ⌜SK σ s⌝⦄ (guardInt r k) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [guardInt] <;> tl
theorem guardBool_spec (r k) : ⦃fun _ s => ⌜SK σ s⌝⦄ (guardBool r k) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [guardBool] <;> tl
theorem guardArray_spec (r k) : ⦃fun _ s => ⌜SK σ s⌝⦄ (guardArray r k) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [guardArray] <;> tl
theorem loadDouble_spec (r k) : ⦃fun _ s => ⌜SK σ s⌝⦄ (loadDouble r k) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [loadDouble] <;> tl
theorem canonNan_spec (r) : ⦃fun _ s => ⌜SK σ s⌝⦄ (canonNan r) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by mvcgen [canonNan] <;> tl
theorem boxBool_spec (r) : ⦃fun _ s => ⌜SK σ s⌝⦄ (boxBool r) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by mvcgen [boxBool] <;> tl
attribute [local spec] guardInt_spec guardBool_spec guardArray_spec loadDouble_spec canonNan_spec
  boxBool_spec
theorem genIntArith_spec (op) : ⦃fun _ s => ⌜SK σ s⌝⦄ (genIntArith op) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [genIntArith] <;> tl
attribute [local spec] genIntArith_spec
theorem genBinop_spec (pc op d br) : ⦃fun _ s => ⌜SK σ s ∧ σ.b ≤ (d - 2).toNat⌝⦄ (genBinop pc op d br) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  rcases br with _ | ⟨_, _⟩ <;> mvcgen [genBinop] <;> tl
theorem genUnop_spec (pc op d) : ⦃fun _ s => ⌜SK σ s ∧ σ.b = 0⌝⦄ (genUnop pc op d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [genUnop] <;> tl
theorem genCondJump_spec (pc op d t) :
    ⦃fun _ s => ⌜SK σ s⌝⦄ (genCondJump pc op d t) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by mvcgen [genCondJump] <;> tl
theorem genGetElem_spec (pc d) : ⦃fun _ s => ⌜SK σ s ∧ σ.b = 0⌝⦄ (genGetElem pc d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [genGetElem] <;> tl
theorem genSetElem_spec (pc d) : ⦃fun _ s => ⌜SK σ s ∧ σ.b = 0⌝⦄ (genSetElem pc d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [genSetElem] <;> tl
theorem genGetLength_spec (pc d) : ⦃fun _ s => ⌜SK σ s ∧ σ.b = 0⌝⦄ (genGetLength pc d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [genGetLength] <;> tl
theorem patchAll_spec (gs) : ⦃fun _ s => ⌜SK σ s⌝⦄ (patchAll gs) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  induction gs with
  | nil => mvcgen [patchAll] <;> tl
  | cons g gs ih => mvcgen [patchAll, ih] <;> tl
attribute [local spec] patchAll_spec
theorem genIcCheck_spec (a b) : ⦃fun _ s => ⌜SK σ s⌝⦄ (genIcCheck a b) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [genIcCheck] <;> tl
attribute [local spec] genIcCheck_spec
set_option maxHeartbeats 4000000 in
theorem genGetProp_spec (pc d) : ⦃fun _ s => ⌜SK σ s ∧ σ.b = 0⌝⦄ (genGetProp pc d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [genGetProp] <;> tl
theorem setPropHit_spec : ⦃fun _ s => ⌜SK σ s⌝⦄ setPropHit ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [setPropHit] <;> tl
attribute [local spec] setPropHit_spec
theorem setPropTail_spec (ms) : ⦃fun _ s => ⌜SK σ s⌝⦄ (setPropTail ms) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [setPropTail] <;> tl
attribute [local spec] setPropTail_spec
theorem setPropHead_spec (pc d) : ⦃fun _ s => ⌜SK σ s ∧ σ.b = 0⌝⦄ (setPropHead pc d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [setPropHead] <;> tl
attribute [local spec] setPropHead_spec
theorem genSetProp_spec (pc d) : ⦃fun _ s => ⌜SK σ s ∧ σ.b = 0⌝⦄ (genSetProp pc d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [genSetProp] <;> tl
attribute [local spec] genGetProp_spec genSetProp_spec
theorem genObjOp_spec (pc d) : ⦃fun _ s => ⌜SK σ s ∧ σ.b = 0⌝⦄ (genObjOp pc d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [genObjOp] <;> tl
attribute [local spec] genBinop_spec genUnop_spec genCondJump_spec genGetElem_spec genSetElem_spec
  genGetLength_spec genObjOp_spec
set_option maxRecDepth 10000 in
theorem genInsn_spec (pc op d) :
    ⦃fun _ s => ⌜SK σ s ∧ σ.b = 0⌝⦄ (genInsn pc op d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  mvcgen [genInsn] <;> tl
set_option maxRecDepth 10000 in
theorem genInsn_specB (pc op d) (h : (isBinop op ∧ σ.b ≤ (d - 2).toNat) ∨ op = Sep.Op.JMP_IF_FALSE ∨
      op = Sep.Op.JMP_IF_TRUE) :
    ⦃fun _ s => ⌜SK σ s⌝⦄ (genInsn pc op d) ⦃⇓ _ _ s => ⌜SK σ s⌝⦄ := by
  rcases h with ⟨hb, hd⟩ | rfl | rfl
  · simp only [isBinop, decide_eq_true_eq] at hb; simp only [Sep.Op.ADD, Sep.Op.SNE] at hb
    mvcgen [genInsn] <;> all_goals (try simp_all +zetaDelta [SK, isBinop, Sep.Op.CONST, Sep.Op.POP,
      Sep.Op.DUP, Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL,
      Sep.Op.JMP, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY,
      Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, Sep.Op.ADD, Sep.Op.SNE]) <;> omega
  all_goals mvcgen [genInsn] <;> all_goals (try simp_all +zetaDelta +decide [SK, Sep.Op.CONST, Sep.Op.POP,
    Sep.Op.DUP, Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL,
    Sep.Op.JMP, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]) <;> omega
attribute [local spec] genInsn_spec
end SK

end SafeJIT.Jit
