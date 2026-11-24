import SafeJIT.X86.Jit.Traj
import Std.Tactic.Do
open Std.Do
set_option mvcgen.warning false
set_option maxHeartbeats 1000000

/-!
# The loop heads are kept (x86)

As on RV64 (`SafeJIT.Jit.HeadKeep`): only `setHead` (at the start of the body of a step)
changes the loop heads `head` of the compiler state; every emitter keeps them.
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

attribute [local spec] MOV MOV32 LOAD LOAD32 STORE STORE32 LEA ALU ALUI TEST IMUL IDIV CQO NEG Jit.NOT
  SHIFT_CL SHIFTI BTC MOVSXD SETCC MOVZX8 PUSH POP Jit.RET JMP_R CALL_ABS LOAD_ABS STORE_ABS MOVQ_XR MOVQ_RX ADDSD MULSD SUBSD
  DIVSD CVTSI2SD32 UCOMISD len stackOff stypeAt localOff

namespace XHK
variable (hd : List Int)

macro "hk" : tactic => `(tactic| all_goals (try simp_all +zetaDelta))

theorem put8_spec (b : BitVec 8) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (put8 b) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [put8] <;> hk
attribute [local spec] put8_spec
theorem put32_spec (v : BitVec 32) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (put32 v) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [put32] <;> hk
theorem put64_spec (v : BitVec 64) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (put64 v) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [put64] <;> hk
attribute [local spec] put32_spec put64_spec
theorem emit_spec (pfx w opc reg mem rm disp) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (emit pfx w opc reg mem rm disp) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [emit] <;> hk
theorem fail_spec : ⦃fun _ s => ⌜s.head = hd⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [fail] <;> hk
theorem patchTo_spec (a t) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (patchTo a t : JM Unit) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [patchTo] <;> hk
attribute [local spec] emit_spec fail_spec patchTo_spec
theorem branchFwd_spec (cc) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (branchFwd cc) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [branchFwd] <;> hk
theorem setPcMap_spec (j v) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (setPcMap j v) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [setPcMap] <;> hk
theorem patchHere_spec (a) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (patchHere a : JM Unit) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [patchHere] <;> hk
attribute [local spec] branchFwd_spec setPcMap_spec patchHere_spec
theorem LI_spec (rd : Nat) (v : Int) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (LI rd v) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by mvcgen [LI] <;> hk
theorem jumpFwd_spec : ⦃fun _ s => ⌜s.head = hd⌝⦄ jumpFwd ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [jumpFwd] <;> hk
attribute [local spec] LI_spec jumpFwd_spec
theorem jumpBack_spec (t) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (jumpBack t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [jumpBack] <;> hk
theorem jumpToPcIf_spec (cc t) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (jumpToPcIf cc t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [jumpToPcIf] <;> hk
theorem deoptIf_spec (cc) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (deoptIf cc) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [deoptIf] <;> hk
attribute [local spec] jumpBack_spec jumpToPcIf_spec deoptIf_spec
theorem emitAbs_spec (w opc reg addr) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (emitAbs w opc reg addr) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [emitAbs] <;> hk
attribute [local spec] emitAbs_spec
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
theorem loadLocal_spec (r l) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (loadLocal r l) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [loadLocal] <;> hk
theorem loadConst_spec (r v) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (loadConst r v) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  unfold loadConst; generalize (constVal v).toInt = c; mvcgen <;> hk
theorem setPending_spec (k kind a) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (setPending k kind a) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [setPending] <;> hk
attribute [local spec] spillLocals_spec loadLocal_spec loadConst_spec setPending_spec
theorem materialize_spec (k kind a) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (materialize k kind a) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [materialize] <;> hk
attribute [local spec] materialize_spec
theorem flushN_spec (k n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (flushN k n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [flushN] <;> hk
  | succ n ih => mvcgen [flushN, ih] <;> hk
theorem stubN_spec (k n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (stubN k n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [stubN] <;> hk
  | succ n ih => mvcgen [stubN, ih] <;> hk
theorem snapN_spec (k n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (snapN k n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [snapN] <;> hk
  | succ n ih => mvcgen [snapN, ih] <;> hk
theorem convLocal_spec (l k n) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (convLocal l k n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [convLocal] <;> hk
  | succ n ih => mvcgen [convLocal, ih] <;> hk
attribute [local spec] flushN_spec stubN_spec snapN_spec convLocal_spec
theorem flushBelow_spec (n) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (flushBelow n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [flushBelow] <;> hk
theorem virtKeep_spec (pc op d) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (virtKeep pc op d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [virtKeep] <;> hk
attribute [local spec] flushBelow_spec virtKeep_spec
theorem callHelper_spec (h) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (callHelper h) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [callHelper] <;> hk
theorem loadStack_spec (r k) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (loadStack r k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [loadStack] <;> hk
theorem storeStack_spec (r k t) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (storeStack r k t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [storeStack] <;> hk
theorem refine_spec (k t) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (refine k t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [refine] <;> hk
theorem tagOf_spec (r) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (tagOf r) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [tagOf] <;> hk
attribute [local spec] callHelper_spec loadStack_spec storeStack_spec refine_spec tagOf_spec
theorem guardInt_spec (r k) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (guardInt r k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [guardInt] <;> hk
theorem guardBool_spec (r k) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (guardBool r k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [guardBool] <;> hk
theorem guardArray_spec (r k) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (guardArray r k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [guardArray] <;> hk
theorem loadDouble_spec (r k) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (loadDouble r k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [loadDouble] <;> hk
theorem canonNan_spec (r) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (canonNan r) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  unfold canonNan
  generalize INT_BOX.toInt = c1
  generalize CANON_NAN.toInt = c2
  mvcgen <;> hk
theorem boxInt_spec (r) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (boxInt r) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [boxInt] <;> hk
theorem boxBool_spec (r) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (boxBool r) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [boxBool] <;> hk
attribute [local spec] boxBool_spec
theorem setBool_spec (cc) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (setBool cc) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [setBool] <;> hk
attribute [local spec] guardInt_spec guardBool_spec guardArray_spec loadDouble_spec canonNan_spec
  boxInt_spec setBool_spec
theorem genIntArith_spec (op) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genIntArith op) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genIntArith] <;> hk
theorem genDblCompare_spec (op) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genDblCompare op) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genDblCompare] <;> hk
attribute [local spec] genIntArith_spec genDblCompare_spec
theorem genBinop_spec (pc op d br) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genBinop pc op d br) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  rcases br with _ | ⟨_, _⟩ <;> mvcgen [genBinop, genBinopInt, genBinopDouble, genBinopGeneric] <;> hk
theorem genUnop_spec (pc op d) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genUnop pc op d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genUnop, genUnopInt, genUnopBool, genUnopDouble, genUnopGeneric] <;> hk
theorem genCondJump_spec (pc op d t) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genCondJump pc op d t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genCondJump] <;> hk
theorem elemAddr_spec : ⦃fun _ s => ⌜s.head = hd⌝⦄ elemAddr ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [elemAddr] <;> hk
attribute [local spec] genBinop_spec genUnop_spec genCondJump_spec elemAddr_spec
theorem genGetElem_spec (pc d) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genGetElem pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genGetElem] <;> hk
theorem genSetElem_spec (pc d) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genSetElem pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genSetElem] <;> hk
theorem genGetLength_spec (pc d) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genGetLength pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genGetLength] <;> hk
theorem patchAll_spec (gs) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (patchAll gs) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction gs with
  | nil => mvcgen [patchAll] <;> hk
  | cons g gs ih => mvcgen [patchAll, ih] <;> hk
attribute [local spec] genGetElem_spec genSetElem_spec genGetLength_spec patchAll_spec
theorem genIcCheck_spec (a b) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genIcCheck a b) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genIcCheck] <;> hk
attribute [local spec] genIcCheck_spec
theorem genGetProp_spec (pc d) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genGetProp pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genGetProp] <;> hk
theorem genSetProp_spec (pc d) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genSetProp pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genSetProp] <;> hk
attribute [local spec] genGetProp_spec genSetProp_spec
theorem genObjOp_spec (pc d) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genObjOp pc d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genObjOp] <;> hk
attribute [local spec] genObjOp_spec

set_option maxRecDepth 10000 in
theorem genInsn_spec (pc op d) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genInsn pc op d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genInsn, genConst, genDup, genDup2, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal,
    genCall, genReturn, genNewArray] <;> hk
theorem genStub_spec (pc) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (genStub pc) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genStub] <;> hk
attribute [local spec] genInsn_spec genStub_spec
theorem genBody_spec (pc op d) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (genBody pc op d) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [genBody] <;> hk
theorem clearPcMap_spec (a k) :
    ⦃fun _ s => ⌜s.head = hd⌝⦄ (clearPcMap a k) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction k generalizing a with
  | zero => mvcgen [clearPcMap] <;> hk
  | succ k ih => mvcgen [clearPcMap, ih] <;> hk
theorem checkOne_spec (l t) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (checkOne l t) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [checkOne] <;> hk
attribute [local spec] checkOne_spec
theorem checkN_spec (f n l) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (checkN f l n) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [checkN] <;> hk
  | succ n ih => mvcgen [checkN, ih] <;> hk
attribute [local spec] checkN_spec
theorem checkFacts_spec (f) : ⦃fun _ s => ⌜s.head = hd⌝⦄ (checkFacts f) ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄ := by
  mvcgen [checkFacts] <;> hk

end XHK

/-- An action keeping a state field, from its Hoare triple. -/
theorem xhk_exec {α} {m : JM α} (h : ∀ hd : List Int, ⦃fun _ s => ⌜s.head = hd⌝⦄ m ⦃⇓ _ _ s => ⌜s.head = hd⌝⦄)
    (i : JIn) (s : JS) : (jexec m i s).2.head = s.head := by
  have := h s.head i s rfl
  simp [wp] at this
  exact this

end SafeJIT.X86.Jit
