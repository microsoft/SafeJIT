import SafeJITX86.Jit.Model
import Std.Tactic.Do
open Std.Do
set_option mvcgen.warning false

/-!
# The type arrays keep their lengths (x86)

As on RV64 (`SafeJIT.Jit.TyLen`): `XJiTL i s` says the abstract type arrays have the lengths
`forgetAll` gives them; the code generators preserve this (they only
`set` entries). Also: `genInsn` returns `0`, or the size of the conditional jump it fused into
a compare, which is the next instruction.
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

def XJiTL (i : JIn) (s : JS) : Prop :=
  s.stype.length = i.fc.maxStack ∧ s.ssrc.length = i.fc.maxStack ∧ s.ltype.length = max i.fc.nlocals 1

namespace XJiTL

macro "xjitl" : tactic => `(tactic| all_goals (try (simp_all +zetaDelta [XJiTL]; done)))

attribute [local spec] MOV MOV32 LOAD LOAD32 STORE STORE32 LEA ALU ALUI TEST IMUL IDIV CQO NEG Jit.NOT
  SHIFT_CL SHIFTI BTC MOVSXD SETCC MOVZX8 PUSH POP Jit.RET JMP_R CALL_M MOVQ_XR MOVQ_RX ADDSD MULSD SUBSD
  DIVSD CVTSI2SD32 UCOMISD len stackOff stypeAt localOff


theorem put8_spec (b : BitVec 8) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (put8 b : JM Unit) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [put8] <;> xjitl
attribute [local spec] put8_spec
theorem put32_spec (v : BitVec 32) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (put32 v : JM Unit) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [put32] <;> xjitl
attribute [local spec] put32_spec
theorem put64_spec (v : BitVec 64) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (put64 v : JM Unit) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [put64] <;> xjitl
attribute [local spec] put64_spec
theorem emit_spec (pfx w opc reg mem rm disp) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (emit pfx w opc reg mem rm disp) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [emit] <;> xjitl
theorem fail_spec : ⦃fun i s => ⌜XJiTL i s⌝⦄ (fail : JM Unit) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [fail] <;> xjitl
theorem patchTo_spec (a t) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (patchTo a t : JM Unit) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [patchTo] <;> xjitl
attribute [local spec] emit_spec fail_spec patchTo_spec
theorem branchFwd_spec (cc) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (branchFwd cc) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [branchFwd] <;> xjitl
theorem setPcMap_spec (j v) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (setPcMap j v) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [setPcMap] <;> xjitl
theorem patchHere_spec (a) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (patchHere a : JM Unit) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [patchHere] <;> xjitl
attribute [local spec] branchFwd_spec setPcMap_spec patchHere_spec
theorem LI_spec (rd : Nat) (v : Int) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (LI rd v) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [LI] <;> xjitl
theorem jumpFwd_spec : ⦃fun i s => ⌜XJiTL i s⌝⦄ jumpFwd ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [jumpFwd] <;> xjitl
attribute [local spec] LI_spec jumpFwd_spec
theorem jumpBack_spec (t) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (jumpBack t) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [jumpBack] <;> xjitl
theorem jumpToPcIf_spec (cc t) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (jumpToPcIf cc t) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [jumpToPcIf] <;> xjitl
theorem deoptIf_spec (cc) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (deoptIf cc) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [deoptIf] <;> xjitl
theorem callHelper_spec (h) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (callHelper h) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [callHelper] <;> xjitl
attribute [local spec] jumpBack_spec jumpToPcIf_spec deoptIf_spec callHelper_spec
theorem loadStack_spec (r k) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (loadStack r k) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [loadStack] <;> xjitl
theorem storeStack_spec (r k t) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (storeStack r k t) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [storeStack] <;> xjitl
theorem refine_spec (k t) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (refine k t) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [refine] <;> xjitl
theorem tagOf_spec (r) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (tagOf r) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [tagOf] <;> xjitl
attribute [local spec] loadStack_spec storeStack_spec refine_spec tagOf_spec
theorem guardInt_spec (r k) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (guardInt r k) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [guardInt] <;> xjitl
theorem guardBool_spec (r k) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (guardBool r k) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [guardBool] <;> xjitl
theorem guardArray_spec (r k) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (guardArray r k) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [guardArray] <;> xjitl
theorem loadDouble_spec (r k) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (loadDouble r k) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [loadDouble] <;> xjitl
set_option maxHeartbeats 2000000 in
theorem canonNan_spec (r) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (canonNan r) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [canonNan] <;> xjitl
theorem boxInt_spec (r) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (boxInt r) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [boxInt] <;> xjitl
theorem boxBool_spec (r) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (boxBool r) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [boxBool] <;> xjitl
theorem setBool_spec (cc) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (setBool cc) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [setBool] <;> xjitl
attribute [local spec] guardInt_spec guardBool_spec guardArray_spec loadDouble_spec canonNan_spec
  boxInt_spec boxBool_spec setBool_spec
theorem genIntArith_spec (op) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genIntArith op) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genIntArith] <;> xjitl
theorem genDblCompare_spec (op) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genDblCompare op) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genDblCompare] <;> xjitl
attribute [local spec] genIntArith_spec genDblCompare_spec
set_option maxHeartbeats 4000000 in
theorem genBinop_spec (pc op d br) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genBinop pc op d br) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  rcases br with _ | ⟨_, _⟩ <;> mvcgen [genBinop] <;> xjitl
theorem genUnop_spec (pc op d) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genUnop pc op d) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genUnop] <;> xjitl
theorem genCondJump_spec (pc op d t) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genCondJump pc op d t) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genCondJump] <;> xjitl
theorem elemAddr_spec : ⦃fun i s => ⌜XJiTL i s⌝⦄ elemAddr ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [elemAddr] <;> xjitl
attribute [local spec] elemAddr_spec
theorem genGetElem_spec (pc d) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genGetElem pc d) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genGetElem] <;> xjitl
theorem genSetElem_spec (pc d) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genSetElem pc d) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genSetElem] <;> xjitl
theorem genGetLength_spec (pc d) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genGetLength pc d) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genGetLength] <;> xjitl
theorem patchAll_spec (gs) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (patchAll gs) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  induction gs with
  | nil => mvcgen [patchAll] <;> xjitl
  | cons g gs ih => mvcgen [patchAll, ih] <;> xjitl
attribute [local spec] patchAll_spec
theorem genIcCheck_spec (a b) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genIcCheck a b) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genIcCheck] <;> xjitl
attribute [local spec] genIcCheck_spec
set_option maxHeartbeats 4000000 in
theorem genGetProp_spec (pc d) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genGetProp pc d) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genGetProp] <;> xjitl
set_option maxHeartbeats 4000000 in
theorem genSetProp_spec (pc d) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genSetProp pc d) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genSetProp] <;> xjitl
attribute [local spec] genGetProp_spec genSetProp_spec
theorem genObjOp_spec (pc d) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (genObjOp pc d) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genObjOp] <;> xjitl
attribute [local spec] genBinop_spec genUnop_spec genCondJump_spec genGetElem_spec genSetElem_spec
  genGetLength_spec genObjOp_spec

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `genInsn` keeps the lengths, and returns `0` or the size of the next instruction. -/
theorem genInsn_spec (pc op d) (i0 : JIn) :
    ⦃fun i s => ⌜i = i0 ∧ XJiTL i s⌝⦄ (genInsn pc op d)
      ⦃⇓ r i s => ⌜XJiTL i s ∧ (r = 0 ∨ (pc + opSize op < i0.fc.len ∧
        r = opSize (i0.fc.byte (pc + opSize op))))⌝⦄ := by
  mvcgen [genInsn] <;> xjitl

set_option maxHeartbeats 4000000 in
theorem genStub_spec (pc) : ⦃fun i s => ⌜XJiTL i s⌝⦄ (genStub pc) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  mvcgen [genStub] <;> xjitl

theorem clearPcMap_spec (a k) :
    ⦃fun i s => ⌜XJiTL i s⌝⦄ (clearPcMap a k) ⦃⇓ _ i s => ⌜XJiTL i s⌝⦄ := by
  induction k generalizing a with
  | zero => mvcgen [clearPcMap] <;> xjitl
  | succ k ih => mvcgen [clearPcMap, ih] <;> xjitl

end XJiTL

end SafeJIT.X86.Jit
