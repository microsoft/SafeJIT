import SafeJIT.RV.Jit.Model
import Std.Tactic.Do
open Std.Do SafeJIT.Jit
set_option mvcgen.warning false

/-!
# The loop heads are kept

Only `setHead` (at the start of the body of a step) changes the loop heads `head` of the
compiler state; every emitter keeps them.
-/

namespace SafeJIT.Jit

attribute [local spec] ADD SUB SLT SLTU XOR OR AND MUL DIV REM ADDW SUBW SLLW SRLW SRAW ADDI SLTIU XORI ANDI
  SLLI SRLI ADDIW LD LWU SD SW LUI JALR SEXT_W FADD_D FSUB_D FMUL_D FDIV_D FNEG_D FLE_D FLT_D FEQ_D FCVT_D_W
  FMV_X_D FMV_D_X len stackOff stypeAt

namespace HK
variable (hd : List Int)

macro "hk" : tactic => `(tactic| all_goals (try simp_all +zetaDelta))

theorem put_spec (w : W) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (put w : JM Unit) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [put] <;> hk

attribute [local spec] put_spec

theorem fail_spec : ⦃fun _ s => ⌜s.head = hd⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [fail] <;> hk
theorem patchTo_spec (a t) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (patchTo a t : JM Unit) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [patchTo] <;> hk
attribute [local spec] fail_spec patchTo_spec
theorem branchFwd_spec (f a b) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (branchFwd f a b) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [branchFwd] <;> hk
theorem setPcMap_spec (j v) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (setPcMap j v) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [setPcMap] <;> hk
theorem patchHere_spec (a) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (patchHere a : JM Unit) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [patchHere] <;> hk
attribute [local spec] branchFwd_spec setPcMap_spec patchHere_spec
theorem LI_spec (rd : Nat) (v : Int) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (LI rd v) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction v using LI.induct with
  | case1 v h => rw [LI, if_pos h]; mvcgen <;> hk
  | case2 v h1 h2 => rw [LI, if_neg h1, if_pos h2]; mvcgen <;> hk
  | case3 v h1 h2 ih => rw [LI, if_neg h1, if_neg h2]; mvcgen [ih] <;> hk
attribute [local spec] LI_spec
theorem LDX_spec (rd b off) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (LDX rd b off) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [LDX] <;> hk
theorem SDX_spec (rd b off) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (SDX rd b off) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [SDX] <;> hk
theorem jumpFwd_spec : ⦃fun _ s => ⌜s.head = hd⌝⦄ jumpFwd ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [jumpFwd] <;> hk
theorem jumpBack_spec (t) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (jumpBack t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [jumpBack] <;> hk
theorem jumpToPc_spec (t) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (jumpToPc t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [jumpToPc, jumpBack_spec] <;> hk
attribute [local spec] LDX_spec SDX_spec jumpFwd_spec jumpBack_spec jumpToPc_spec
theorem jumpToPcUnless_spec (f a b t) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (jumpToPcUnless f a b t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [jumpToPcUnless] <;> hk
theorem deoptIf_spec (f a b) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (deoptIf f a b) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [deoptIf] <;> hk
theorem spillN_spec (l n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (spillN l n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [spillN] <;> hk
  | succ n ih => mvcgen [spillN, ih] <;> hk
theorem fillN_spec (l n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (fillN l n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [fillN] <;> hk
  | succ n ih => mvcgen [fillN, ih] <;> hk
attribute [local spec] spillN_spec fillN_spec
theorem spillLocals_spec : ⦃fun _ s => ⌜s.head = hd⌝⦄ spillLocals ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [spillLocals, nlreg] <;> hk
theorem fillLocals_spec : ⦃fun _ s => ⌜s.head = hd⌝⦄ fillLocals ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [fillLocals, nlreg] <;> hk
attribute [local spec] spillLocals_spec fillLocals_spec
theorem callHelper_spec (h) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (callHelper h) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [callHelper] <;> hk
theorem loadLocal_spec (r l) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (loadLocal r l) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [loadLocal] <;> hk
theorem boxInt_spec (r) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (boxInt r) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [boxInt] <;> hk
attribute [local spec] loadLocal_spec boxInt_spec
theorem loadConst_spec (r v) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (loadConst r v) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [loadConst] <;> hk
attribute [local spec] loadConst_spec
theorem loadStack_spec (r k) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (loadStack r k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [loadStack] <;> hk
theorem setPending_spec (k t a) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (setPending k t a) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [setPending] <;> hk
attribute [local spec] setPending_spec
theorem storeStack_spec (r k t) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (storeStack r k t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [storeStack] <;> hk
theorem materialize_spec (k t a) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (materialize k t a) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [materialize] <;> hk
attribute [local spec] materialize_spec
theorem flushN_spec (k n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (flushN k n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [flushN] <;> hk
  | succ n ih => mvcgen [flushN, ih] <;> hk
attribute [local spec] flushN_spec
theorem flushBelow_spec (n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (flushBelow n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [flushBelow] <;> hk
theorem convLocal_spec (l k n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (convLocal l k n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [convLocal] <;> hk
  | succ n ih => mvcgen [convLocal, ih] <;> hk
theorem stubN_spec (k n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (stubN k n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [stubN] <;> hk
  | succ n ih => mvcgen [stubN, ih] <;> hk
theorem snapN_spec (k n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (snapN k n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [snapN] <;> hk
  | succ n ih => mvcgen [snapN, ih] <;> hk
theorem virtKeep_spec (pc op d) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (virtKeep pc op d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [virtKeep] <;> hk
attribute [local spec] flushBelow_spec convLocal_spec stubN_spec snapN_spec virtKeep_spec
theorem refine_spec (k t) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (refine k t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [refine] <;> hk
theorem forgetAll_spec : ⦃fun _ s => ⌜s.head = hd⌝⦄ forgetAll ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [forgetAll] <;> hk
attribute [local spec] jumpToPcUnless_spec deoptIf_spec callHelper_spec loadStack_spec storeStack_spec
  refine_spec forgetAll_spec
theorem guardInt_spec (r k) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (guardInt r k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [guardInt] <;> hk
theorem guardBool_spec (r k) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (guardBool r k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [guardBool] <;> hk
theorem guardArray_spec (r k) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (guardArray r k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [guardArray] <;> hk
theorem loadDouble_spec (r k) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (loadDouble r k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [loadDouble] <;> hk
theorem canonNan_spec (r) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (canonNan r) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [canonNan] <;> hk
theorem boxBool_spec (r) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (boxBool r) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [boxBool] <;> hk
attribute [local spec] guardInt_spec guardBool_spec guardArray_spec loadDouble_spec canonNan_spec
  boxBool_spec
theorem genIntArith_spec (op) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genIntArith op) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genIntArith] <;> hk
attribute [local spec] genIntArith_spec
theorem genBinop_spec (pc op d br) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genBinop pc op d br) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  rcases br with _ | ⟨_, _⟩ <;> mvcgen [genBinop] <;> hk
theorem genUnop_spec (pc op d) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genUnop pc op d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genUnop] <;> hk
theorem genCondJump_spec (pc op d t) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genCondJump pc op d t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [genCondJump] <;> hk
theorem genGetElem_spec (pc d) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genGetElem pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genGetElem] <;> hk
theorem genSetElem_spec (pc d) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genSetElem pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genSetElem] <;> hk
theorem genGetLength_spec (pc d) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genGetLength pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genGetLength] <;> hk
theorem patchAll_spec (gs) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (patchAll gs) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction gs with
  | nil => mvcgen [patchAll] <;> hk
  | cons g gs ih => mvcgen [patchAll, ih] <;> hk
attribute [local spec] patchAll_spec
theorem genIcCheck_spec (a b) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genIcCheck a b) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genIcCheck] <;> hk
attribute [local spec] genIcCheck_spec
set_option maxHeartbeats 4000000 in
theorem genGetProp_spec (pc d) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genGetProp pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genGetProp] <;> hk
theorem setPropHit_spec : ⦃fun _ s => ⌜s.head = hd⌝⦄ setPropHit ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [setPropHit] <;> hk
attribute [local spec] setPropHit_spec
theorem setPropTail_spec (ms) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (setPropTail ms) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [setPropTail] <;> hk
attribute [local spec] setPropTail_spec
theorem setPropHead_spec (pc d) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (setPropHead pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [setPropHead] <;> hk
attribute [local spec] setPropHead_spec
theorem genSetProp_spec (pc d) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genSetProp pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genSetProp] <;> hk
attribute [local spec] genGetProp_spec genSetProp_spec
theorem genObjOp_spec (pc d) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genObjOp pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genObjOp] <;> hk
attribute [local spec] genBinop_spec genUnop_spec genCondJump_spec genGetElem_spec genSetElem_spec
  genGetLength_spec genObjOp_spec
set_option maxRecDepth 10000 in
theorem genInsn_spec (pc op d) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genInsn pc op d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genInsn] <;> hk
attribute [local spec] genInsn_spec
theorem genStub_spec (pc) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genStub pc) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genStub] <;> hk
theorem clearPcMap_spec (a k) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (clearPcMap a k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction k generalizing a with
  | zero => mvcgen [clearPcMap] <;> hk
  | succ k ih => mvcgen [clearPcMap, ih] <;> hk
attribute [local spec] genStub_spec clearPcMap_spec
theorem checkOne_spec (l t) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (checkOne l t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [checkOne] <;> hk
attribute [local spec] checkOne_spec
theorem checkN_spec (f l n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (checkN f l n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [checkN] <;> hk
  | succ n ih => mvcgen [checkN, ih] <;> hk
attribute [local spec] checkN_spec
theorem checkFacts_spec (f) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (checkFacts f) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [checkFacts] <;> hk
attribute [local spec] checkFacts_spec

end HK

/-- `jumpToPc` keeps the guards and the type state. -/
theorem jumpToPc_keeps_t (t : Nat) (g : List Nat) (a : List Nat) (b : List Int) (c : List Nat) :
    ⦃fun _ s => ⌜s.guards = g ∧ s.stype = a ∧ s.ssrc = b ∧ s.ltype = c⌝⦄ jumpToPc t
    ⦃⇓ _ _ s => ⌜s.guards = g ∧ s.stype = a ∧ s.ssrc = b ∧ s.ltype = c⌝⦄ := by
  mvcgen [jumpToPc, jumpBack, patchTo, put, fail, len] <;> (try simp_all)


end SafeJIT.Jit
