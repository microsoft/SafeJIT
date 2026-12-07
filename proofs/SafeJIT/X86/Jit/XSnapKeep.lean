import SafeJIT.X86.Jit.Traj
import SafeJIT.X86.Jit.XStart
import Std.Tactic.Do
open Std.Do
set_option mvcgen.warning false
set_option maxHeartbeats 1000000

/-!
# The deopt snapshot is kept (x86)

As on RV64 (`SafeJIT.Jit.SnapKeep`): `XSK σ s` says that the snapshot (`spb`, `spk`, `spa`) and the
`virt` flag of `s` are `σ`'s and the pending base is at least `σ.b`. The code of an instruction
keeps this (the pending base only drops to the slot an instruction stores).
-/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- The kept data: a lower bound for the pending base, the snapshot and the `virt` flag. -/
structure XSnapK where
  b : Nat
  spb : Nat
  spk : List Nat
  spa : List (BitVec 64)
  virt : Bool

def XSK (σ : XSnapK) (s : JS) : Prop :=
  σ.b ≤ s.pb ∧ s.spb = σ.spb ∧ s.spk = σ.spk ∧ s.spa = σ.spa ∧ s.virt = σ.virt

attribute [local spec] MOV MOV32 LOAD LOAD32 STORE STORE32 LEA ALU ALUI TEST IMUL IDIV CQO NEG Jit.NOT
  SHIFT_CL SHIFTI BTC MOVSXD SETCC MOVZX8 PUSH POP Jit.RET JMP_R CALL_ABS LOAD_ABS STORE_ABS MOVQ_XR MOVQ_RX ADDSD MULSD SUBSD
  DIVSD CVTSI2SD32 UCOMISD len stackOff stypeAt localOff

namespace XSK
variable {σ : XSnapK}

macro "sk" : tactic => `(tactic| all_goals (try simp_all +zetaDelta [XSK]) <;> (try omega))

theorem put8_spec (b : BitVec 8) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (put8 b) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by mvcgen [put8] <;> sk
attribute [local spec] put8_spec
theorem put32_spec (v : BitVec 32) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (put32 v) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by mvcgen [put32] <;> sk
theorem put64_spec (v : BitVec 64) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (put64 v) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by mvcgen [put64] <;> sk
attribute [local spec] put32_spec put64_spec
theorem emit_spec (pfx w opc reg mem rm disp) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (emit pfx w opc reg mem rm disp) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [emit] <;> sk
theorem fail_spec : ⦃fun _ s => ⌜XSK σ s⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [fail] <;> sk
theorem patchTo_spec (a t) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (patchTo a t : JM Unit) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [patchTo] <;> sk
attribute [local spec] emit_spec fail_spec patchTo_spec
theorem branchFwd_spec (cc) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (branchFwd cc) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [branchFwd] <;> sk
theorem setPcMap_spec (j v) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (setPcMap j v) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [setPcMap] <;> sk
theorem patchHere_spec (a) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (patchHere a : JM Unit) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [patchHere] <;> sk
attribute [local spec] branchFwd_spec setPcMap_spec patchHere_spec
theorem LI_spec (rd : Nat) (v : Int) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (LI rd v) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by mvcgen [LI] <;> sk
theorem jumpFwd_spec : ⦃fun _ s => ⌜XSK σ s⌝⦄ jumpFwd ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [jumpFwd] <;> sk
attribute [local spec] LI_spec jumpFwd_spec
theorem jumpBack_spec (t) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (jumpBack t) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [jumpBack] <;> sk
theorem jumpToPcIf_spec (cc t) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (jumpToPcIf cc t) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [jumpToPcIf] <;> sk
theorem deoptIf_spec (cc) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (deoptIf cc) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [deoptIf] <;> sk
attribute [local spec] jumpBack_spec jumpToPcIf_spec deoptIf_spec
theorem emitAbs_spec (w opc reg addr) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (emitAbs w opc reg addr) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [emitAbs] <;> sk
attribute [local spec] emitAbs_spec
theorem spillN_spec (l n) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (spillN l n) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [spillN] <;> sk
  | succ n ih => mvcgen [spillN, ih] <;> sk
theorem fillN_spec (l n) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (fillN l n) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [fillN] <;> sk
  | succ n ih => mvcgen [fillN, ih] <;> sk
attribute [local spec] spillN_spec fillN_spec
theorem spillLocals_spec : ⦃fun _ s => ⌜XSK σ s⌝⦄ spillLocals ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [spillLocals, nlreg] <;> sk
theorem loadLocal_spec (r l) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (loadLocal r l) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [loadLocal] <;> sk
theorem loadConst_spec (r v) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (loadConst r v) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  unfold loadConst; generalize (constVal v).toInt = c; mvcgen <;> sk
theorem setPending_spec (k kind a) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b ≤ k.toNat⌝⦄ (setPending k kind a) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [setPending] <;> sk <;> split <;> omega
attribute [local spec] spillLocals_spec loadLocal_spec loadConst_spec setPending_spec
theorem materialize_spec (k kind a) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (materialize k kind a) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [materialize] <;> sk
attribute [local spec] materialize_spec
theorem flushN_spec (k n) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (flushN k n) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [flushN] <;> sk
  | succ n ih => mvcgen [flushN, ih] <;> sk
theorem stubN_spec (k n) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (stubN k n) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [stubN] <;> sk
  | succ n ih => mvcgen [stubN, ih] <;> sk
theorem convLocal_spec (l k n) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (convLocal l k n) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [convLocal] <;> sk
  | succ n ih => mvcgen [convLocal, ih] <;> sk
attribute [local spec] flushN_spec stubN_spec convLocal_spec
theorem flushBelow_spec (n) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (flushBelow n) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [flushBelow] <;> sk
theorem virtKeep_spec (pc op d) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (virtKeep pc op d) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [virtKeep] <;> sk
attribute [local spec] flushBelow_spec virtKeep_spec
theorem callHelper_spec (h) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (callHelper h) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [callHelper] <;> sk
theorem loadStack_spec (r k) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (loadStack r k) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [loadStack] <;> sk
theorem storeStack_spec (r k t) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b ≤ k.toNat⌝⦄ (storeStack r k t) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [storeStack] <;> sk
theorem refine_spec (k t) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (refine k t) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [refine] <;> sk
theorem tagOf_spec (r) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (tagOf r) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [tagOf] <;> sk
attribute [local spec] callHelper_spec loadStack_spec storeStack_spec refine_spec tagOf_spec
theorem guardInt_spec (r k) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (guardInt r k) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [guardInt] <;> sk
theorem guardBool_spec (r k) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (guardBool r k) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [guardBool] <;> sk
theorem guardArray_spec (r k) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (guardArray r k) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [guardArray] <;> sk
theorem loadDouble_spec (r k) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (loadDouble r k) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [loadDouble] <;> sk
theorem canonNan_spec (r) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (canonNan r) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  unfold canonNan
  generalize INT_BOX.toInt = c1
  generalize CANON_NAN.toInt = c2
  mvcgen <;> sk
theorem boxInt_spec (r) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (boxInt r) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [boxInt] <;> sk
theorem boxBool_spec (r) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (boxBool r) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [boxBool] <;> sk
attribute [local spec] boxBool_spec
theorem setBool_spec (cc) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (setBool cc) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [setBool] <;> sk
attribute [local spec] guardInt_spec guardBool_spec guardArray_spec loadDouble_spec canonNan_spec
  boxInt_spec setBool_spec
theorem genIntArith_spec (op) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (genIntArith op) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genIntArith] <;> sk
theorem genDblCompare_spec (op) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (genDblCompare op) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genDblCompare] <;> sk
attribute [local spec] genIntArith_spec genDblCompare_spec
theorem genBinop_spec (pc op d br) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b ≤ (d - 2).toNat⌝⦄ (genBinop pc op d br) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  rcases br with _ | ⟨_, _⟩ <;> mvcgen [genBinop, genBinopInt, genBinopDouble, genBinopGeneric] <;> sk
theorem genUnop_spec (pc op d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b = 0⌝⦄ (genUnop pc op d) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genUnop, genUnopInt, genUnopBool, genUnopDouble, genUnopGeneric] <;> sk
theorem genCondJump_spec (pc op d t) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (genCondJump pc op d t) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genCondJump] <;> sk
theorem elemAddr_spec : ⦃fun _ s => ⌜XSK σ s⌝⦄ elemAddr ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [elemAddr] <;> sk
attribute [local spec] genBinop_spec genUnop_spec genCondJump_spec elemAddr_spec
theorem genGetElem_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b = 0⌝⦄ (genGetElem pc d) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genGetElem] <;> sk
theorem genSetElem_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b = 0⌝⦄ (genSetElem pc d) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genSetElem] <;> sk
theorem genGetLength_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b = 0⌝⦄ (genGetLength pc d) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genGetLength] <;> sk
theorem patchAll_spec (gs) : ⦃fun _ s => ⌜XSK σ s⌝⦄ (patchAll gs) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  induction gs with
  | nil => mvcgen [patchAll] <;> sk
  | cons g gs ih => mvcgen [patchAll, ih] <;> sk
attribute [local spec] genGetElem_spec genSetElem_spec genGetLength_spec patchAll_spec
theorem genIcCheck_spec (a b) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (genIcCheck a b) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genIcCheck] <;> sk
attribute [local spec] genIcCheck_spec
theorem genGetProp_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b = 0⌝⦄ (genGetProp pc d) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genGetProp] <;> sk
theorem genSetProp_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b = 0⌝⦄ (genSetProp pc d) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genSetProp] <;> sk
attribute [local spec] genGetProp_spec genSetProp_spec
theorem genObjOp_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b = 0⌝⦄ (genObjOp pc d) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genObjOp] <;> sk
attribute [local spec] genObjOp_spec

set_option maxRecDepth 10000 in
theorem genInsn_spec (pc op d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.b = 0⌝⦄ (genInsn pc op d) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genInsn, genConst, genDup, genDup2, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal,
    genCall, genReturn, genNewArray] <;> sk

set_option maxRecDepth 10000 in
theorem genInsn_specB (pc op d) (h : (isBinop op ∧ σ.b ≤ (d - 2).toNat) ∨ op = Sep.Op.JMP_IF_FALSE ∨
      op = Sep.Op.JMP_IF_TRUE) :
    ⦃fun _ s => ⌜XSK σ s⌝⦄ (genInsn pc op d) ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  rcases h with ⟨hb, hd⟩ | rfl | rfl
  · simp only [isBinop, decide_eq_true_eq] at hb; simp only [Sep.Op.ADD, Sep.Op.SNE] at hb
    mvcgen [genInsn, genConst, genDup, genDup2, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal,
      genCall, genReturn, genNewArray] <;> all_goals (try simp_all +zetaDelta [XSK, isBinop, Sep.Op.CONST, Sep.Op.POP,
      Sep.Op.DUP, Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL,
      Sep.Op.JMP, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY,
      Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH, Sep.Op.ADD, Sep.Op.SNE]) <;> omega
  all_goals mvcgen [genInsn, genConst, genDup, genDup2, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal,
      genCall, genReturn, genNewArray] <;> all_goals (try simp_all +zetaDelta +decide [XSK, Sep.Op.CONST, Sep.Op.POP,
    Sep.Op.DUP, Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL,
    Sep.Op.JMP, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL, Sep.Op.RETURN, Sep.Op.NEW_ARRAY,
    Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]) <;> omega

end XSK

/-! A non-virtual op keeps any lower bound of the pending base up to its depth (it stores the
stack slots it writes to the frame, so `setPending` is only reached by the always-virtual ops,
which push). -/
namespace XSKN
variable {σ : XSnapK}

attribute [local spec] XSK.put8_spec XSK.put32_spec XSK.put64_spec XSK.emit_spec XSK.fail_spec
  XSK.patchTo_spec XSK.branchFwd_spec XSK.setPcMap_spec XSK.patchHere_spec XSK.LI_spec XSK.jumpFwd_spec
  XSK.jumpBack_spec XSK.jumpToPcIf_spec XSK.deoptIf_spec XSK.emitAbs_spec XSK.spillN_spec XSK.fillN_spec
  XSK.spillLocals_spec XSK.loadLocal_spec XSK.loadConst_spec XSK.setPending_spec XSK.materialize_spec
  XSK.flushN_spec XSK.stubN_spec XSK.convLocal_spec XSK.flushBelow_spec XSK.virtKeep_spec
  XSK.callHelper_spec XSK.loadStack_spec XSK.refine_spec XSK.tagOf_spec XSK.guardInt_spec
  XSK.guardBool_spec XSK.guardArray_spec XSK.loadDouble_spec XSK.canonNan_spec XSK.boxInt_spec
  XSK.boxBool_spec XSK.setBool_spec XSK.genIntArith_spec XSK.genDblCompare_spec XSK.genCondJump_spec
  XSK.elemAddr_spec XSK.patchAll_spec XSK.genIcCheck_spec

theorem storeStack_spec (r k t) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.virt = false⌝⦄ (storeStack r k t)
    ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [storeStack] <;> sk
  all_goals (rename_i h _ _; have := h.1.2.2.2.2.symm.trans h.2; simp at this)
attribute [local spec] storeStack_spec
theorem genBinop_spec (pc op d br) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.virt = false⌝⦄ (genBinop pc op d br)
    ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  rcases br with _ | ⟨_, _⟩ <;> mvcgen [genBinop, genBinopInt, genBinopDouble, genBinopGeneric] <;> sk
theorem genUnop_spec (pc op d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.virt = false⌝⦄ (genUnop pc op d)
    ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genUnop, genUnopInt, genUnopBool, genUnopDouble, genUnopGeneric] <;> sk
theorem genGetElem_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.virt = false⌝⦄ (genGetElem pc d)
    ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genGetElem] <;> sk
theorem genSetElem_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.virt = false⌝⦄ (genSetElem pc d)
    ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genSetElem] <;> sk
theorem genGetLength_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.virt = false⌝⦄ (genGetLength pc d)
    ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genGetLength] <;> sk
theorem genGetProp_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.virt = false⌝⦄ (genGetProp pc d)
    ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genGetProp] <;> sk
theorem genSetProp_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.virt = false⌝⦄ (genSetProp pc d)
    ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genSetProp] <;> sk
attribute [local spec] genBinop_spec genUnop_spec genGetElem_spec genSetElem_spec genGetLength_spec
  genGetProp_spec genSetProp_spec
theorem genObjOp_spec (pc d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.virt = false⌝⦄ (genObjOp pc d)
    ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genObjOp] <;> sk
attribute [local spec] genObjOp_spec

set_option maxRecDepth 10000 in
theorem genInsn_spec (pc op d) :
    ⦃fun _ s => ⌜XSK σ s ∧ σ.virt = false ∧ σ.b ≤ d.toNat⌝⦄ (genInsn pc op d)
    ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄ := by
  mvcgen [genInsn, genConst, genDup, genDup2, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal,
    genCall, genReturn, genNewArray] <;> sk

end XSKN


/-- The pending and snapshot lists keep their lengths (`n` for the pending ones). -/
def XLN (i : JIn) (s : JS) : Prop :=
  s.pkind.length = max i.fc.maxStack 1 ∧ s.parg.length = max i.fc.maxStack 1 ∧ s.spk.length = NPOOL ∧ s.spa.length = NPOOL

namespace XLN

macro "ln" : tactic => `(tactic| all_goals (try simp_all +zetaDelta [XLN]))

theorem put8_spec (b : BitVec 8) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (put8 b) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by mvcgen [put8] <;> ln
attribute [local spec] put8_spec
theorem put32_spec (v : BitVec 32) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (put32 v) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by mvcgen [put32] <;> ln
theorem put64_spec (v : BitVec 64) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (put64 v) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by mvcgen [put64] <;> ln
attribute [local spec] put32_spec put64_spec
theorem emit_spec (pfx w opc reg mem rm disp) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (emit pfx w opc reg mem rm disp) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [emit] <;> ln
theorem fail_spec : ⦃fun i s => ⌜XLN i s⌝⦄ (fail : JM Unit) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [fail] <;> ln
theorem patchTo_spec (a t) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (patchTo a t : JM Unit) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [patchTo] <;> ln
attribute [local spec] emit_spec fail_spec patchTo_spec
theorem branchFwd_spec (cc) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (branchFwd cc) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [branchFwd] <;> ln
theorem setPcMap_spec (j v) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (setPcMap j v) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [setPcMap] <;> ln
theorem patchHere_spec (a) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (patchHere a : JM Unit) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [patchHere] <;> ln
attribute [local spec] branchFwd_spec setPcMap_spec patchHere_spec
theorem LI_spec (rd : Nat) (v : Int) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (LI rd v) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by mvcgen [LI] <;> ln
theorem jumpFwd_spec : ⦃fun i s => ⌜XLN i s⌝⦄ jumpFwd ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [jumpFwd] <;> ln
attribute [local spec] LI_spec jumpFwd_spec
theorem jumpBack_spec (t) : ⦃fun i s => ⌜XLN i s⌝⦄ (jumpBack t) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [jumpBack] <;> ln
theorem jumpToPcIf_spec (cc t) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (jumpToPcIf cc t) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [jumpToPcIf] <;> ln
theorem deoptIf_spec (cc) : ⦃fun i s => ⌜XLN i s⌝⦄ (deoptIf cc) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [deoptIf] <;> ln
attribute [local spec] jumpBack_spec jumpToPcIf_spec deoptIf_spec
theorem emitAbs_spec (w opc reg addr) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (emitAbs w opc reg addr) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [emitAbs] <;> ln
attribute [local spec] emitAbs_spec
theorem spillN_spec (l n) : ⦃fun i s => ⌜XLN i s⌝⦄ (spillN l n) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [spillN] <;> ln
  | succ n ih => mvcgen [spillN, ih] <;> ln
theorem fillN_spec (l n) : ⦃fun i s => ⌜XLN i s⌝⦄ (fillN l n) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [fillN] <;> ln
  | succ n ih => mvcgen [fillN, ih] <;> ln
attribute [local spec] spillN_spec fillN_spec
theorem spillLocals_spec : ⦃fun i s => ⌜XLN i s⌝⦄ spillLocals ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [spillLocals, nlreg] <;> ln
theorem loadLocal_spec (r l) : ⦃fun i s => ⌜XLN i s⌝⦄ (loadLocal r l) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [loadLocal] <;> ln
theorem loadConst_spec (r v) : ⦃fun i s => ⌜XLN i s⌝⦄ (loadConst r v) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  unfold loadConst; generalize (constVal v).toInt = c; mvcgen <;> ln
theorem setPending_spec (k kind a) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (setPending k kind a) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [setPending] <;> ln
attribute [local spec] spillLocals_spec loadLocal_spec loadConst_spec setPending_spec
theorem materialize_spec (k kind a) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (materialize k kind a) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [materialize] <;> ln
attribute [local spec] materialize_spec
theorem flushN_spec (k n) : ⦃fun i s => ⌜XLN i s⌝⦄ (flushN k n) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [flushN] <;> ln
  | succ n ih => mvcgen [flushN, ih] <;> ln
theorem stubN_spec (k n) : ⦃fun i s => ⌜XLN i s⌝⦄ (stubN k n) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [stubN] <;> ln
  | succ n ih => mvcgen [stubN, ih] <;> ln
theorem snapN_spec (k n) : ⦃fun i s => ⌜XLN i s⌝⦄ (snapN k n) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [snapN] <;> ln
  | succ n ih => mvcgen [snapN, ih] <;> ln
theorem convLocal_spec (l k n) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (convLocal l k n) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [convLocal] <;> ln
  | succ n ih => mvcgen [convLocal, ih] <;> ln
attribute [local spec] flushN_spec stubN_spec snapN_spec convLocal_spec
theorem flushBelow_spec (n) : ⦃fun i s => ⌜XLN i s⌝⦄ (flushBelow n) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [flushBelow] <;> ln
theorem virtKeep_spec (pc op d) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (virtKeep pc op d) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [virtKeep] <;> ln
attribute [local spec] flushBelow_spec virtKeep_spec
theorem callHelper_spec (h) : ⦃fun i s => ⌜XLN i s⌝⦄ (callHelper h) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [callHelper] <;> ln
theorem loadStack_spec (r k) : ⦃fun i s => ⌜XLN i s⌝⦄ (loadStack r k) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [loadStack] <;> ln
theorem storeStack_spec (r k t) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (storeStack r k t) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [storeStack] <;> ln
theorem refine_spec (k t) : ⦃fun i s => ⌜XLN i s⌝⦄ (refine k t) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [refine] <;> ln
theorem tagOf_spec (r) : ⦃fun i s => ⌜XLN i s⌝⦄ (tagOf r) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [tagOf] <;> ln
attribute [local spec] callHelper_spec loadStack_spec storeStack_spec refine_spec tagOf_spec
theorem guardInt_spec (r k) : ⦃fun i s => ⌜XLN i s⌝⦄ (guardInt r k) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [guardInt] <;> ln
theorem guardBool_spec (r k) : ⦃fun i s => ⌜XLN i s⌝⦄ (guardBool r k) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [guardBool] <;> ln
theorem guardArray_spec (r k) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (guardArray r k) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [guardArray] <;> ln
theorem loadDouble_spec (r k) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (loadDouble r k) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [loadDouble] <;> ln
theorem canonNan_spec (r) : ⦃fun i s => ⌜XLN i s⌝⦄ (canonNan r) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  unfold canonNan
  generalize INT_BOX.toInt = c1
  generalize CANON_NAN.toInt = c2
  mvcgen <;> ln
theorem boxInt_spec (r) : ⦃fun i s => ⌜XLN i s⌝⦄ (boxInt r) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [boxInt] <;> ln
theorem boxBool_spec (r) : ⦃fun i s => ⌜XLN i s⌝⦄ (boxBool r) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [boxBool] <;> ln
attribute [local spec] boxBool_spec
theorem setBool_spec (cc) : ⦃fun i s => ⌜XLN i s⌝⦄ (setBool cc) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [setBool] <;> ln
attribute [local spec] guardInt_spec guardBool_spec guardArray_spec loadDouble_spec canonNan_spec
  boxInt_spec setBool_spec
theorem genIntArith_spec (op) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genIntArith op) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genIntArith] <;> ln
theorem genDblCompare_spec (op) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genDblCompare op) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genDblCompare] <;> ln
attribute [local spec] genIntArith_spec genDblCompare_spec
theorem genBinop_spec (pc op d br) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genBinop pc op d br) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  rcases br with _ | ⟨_, _⟩ <;> mvcgen [genBinop, genBinopInt, genBinopDouble, genBinopGeneric] <;> ln
theorem genUnop_spec (pc op d) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genUnop pc op d) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genUnop, genUnopInt, genUnopBool, genUnopDouble, genUnopGeneric] <;> ln
theorem genCondJump_spec (pc op d t) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genCondJump pc op d t) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genCondJump] <;> ln
theorem elemAddr_spec : ⦃fun i s => ⌜XLN i s⌝⦄ elemAddr ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [elemAddr] <;> ln
attribute [local spec] genBinop_spec genUnop_spec genCondJump_spec elemAddr_spec
theorem genGetElem_spec (pc d) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genGetElem pc d) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genGetElem] <;> ln
theorem genSetElem_spec (pc d) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genSetElem pc d) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genSetElem] <;> ln
theorem genGetLength_spec (pc d) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genGetLength pc d) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genGetLength] <;> ln
theorem patchAll_spec (gs) : ⦃fun i s => ⌜XLN i s⌝⦄ (patchAll gs) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  induction gs with
  | nil => mvcgen [patchAll] <;> ln
  | cons g gs ih => mvcgen [patchAll, ih] <;> ln
attribute [local spec] genGetElem_spec genSetElem_spec genGetLength_spec patchAll_spec
theorem genIcCheck_spec (a b) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genIcCheck a b) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genIcCheck] <;> ln
attribute [local spec] genIcCheck_spec
theorem genGetProp_spec (pc d) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genGetProp pc d) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genGetProp] <;> ln
theorem genSetProp_spec (pc d) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genSetProp pc d) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genSetProp] <;> ln
attribute [local spec] genGetProp_spec genSetProp_spec
theorem genObjOp_spec (pc d) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genObjOp pc d) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genObjOp] <;> ln
attribute [local spec] genObjOp_spec

set_option maxRecDepth 10000 in
theorem genInsn_spec (pc op d) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genInsn pc op d) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genInsn, genConst, genDup, genDup2, genGetLocal, genSetLocal, genGetGlobal, genSetGlobal,
    genCall, genReturn, genNewArray] <;> ln
theorem genStub_spec (pc) : ⦃fun i s => ⌜XLN i s⌝⦄ (genStub pc) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genStub] <;> ln
attribute [local spec] genInsn_spec genStub_spec
theorem genBody_spec (pc op d) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (genBody pc op d) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genBody] <;> ln
theorem clearPcMap_spec (a k) :
    ⦃fun i s => ⌜XLN i s⌝⦄ (clearPcMap a k) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  induction k generalizing a with
  | zero => mvcgen [clearPcMap] <;> ln
  | succ k ih => mvcgen [clearPcMap, ih] <;> ln
theorem checkOne_spec (l t) : ⦃fun i s => ⌜XLN i s⌝⦄ (checkOne l t) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [checkOne] <;> ln
attribute [local spec] checkOne_spec
theorem checkN_spec (f n l) : ⦃fun i s => ⌜XLN i s⌝⦄ (checkN f l n) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [checkN] <;> ln
  | succ n ih => mvcgen [checkN, ih] <;> ln
attribute [local spec] checkN_spec
theorem checkFacts_spec (f) : ⦃fun i s => ⌜XLN i s⌝⦄ (checkFacts f) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [checkFacts] <;> ln

theorem genStep_spec (pc) : ⦃fun i s => ⌜XLN i s⌝⦄ (genStep pc) ⦃⇓ _ i s => ⌜XLN i s⌝⦄ := by
  mvcgen [genStep, setHead, forgetAll, clearPcMap_spec, genBody_spec, checkFacts_spec] <;> ln

end XLN

theorem xj_ln_traj (i : JIn) (m : Nat) : XLN i (xjTraj i m).2 := by
  induction m with
  | zero => show XLN i (xjStart i); rw [xjStart_eq]; simp [XLN, xjFaState, initState, NPOOL]
  | succ m ih =>
    simp only [xjTraj]; split
    · have := XLN.genStep_spec (xjTraj i m).1 i (xjTraj i m).2 ih
      simp [wp] at this
      exact this
    · exact ih


/-- The pending state (base, kinds, arguments) of `s` is `r`'s. -/
def XPK (ρ s : JS) : Prop := s.pb = ρ.pb ∧ s.pkind = ρ.pkind ∧ s.parg = ρ.parg

namespace XPK
variable {ρ : JS}

macro "pk" : tactic => `(tactic| all_goals (try simp_all +zetaDelta [XPK]))

theorem put8_spec (b : BitVec 8) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (put8 b) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by mvcgen [put8] <;> pk
attribute [local spec] put8_spec
theorem put32_spec (v : BitVec 32) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (put32 v) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by mvcgen [put32] <;> pk
theorem put64_spec (v : BitVec 64) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (put64 v) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by mvcgen [put64] <;> pk
attribute [local spec] put32_spec put64_spec
theorem emit_spec (pfx w opc reg mem rm disp) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (emit pfx w opc reg mem rm disp) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [emit] <;> pk
theorem fail_spec : ⦃fun _ s => ⌜XPK ρ s⌝⦄ (fail : JM Unit) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [fail] <;> pk
theorem patchTo_spec (a t) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (patchTo a t : JM Unit) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [patchTo] <;> pk
attribute [local spec] emit_spec fail_spec patchTo_spec
theorem branchFwd_spec (cc) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (branchFwd cc) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [branchFwd] <;> pk
theorem setPcMap_spec (j v) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (setPcMap j v) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [setPcMap] <;> pk
theorem patchHere_spec (a) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (patchHere a : JM Unit) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [patchHere] <;> pk
attribute [local spec] branchFwd_spec setPcMap_spec patchHere_spec
theorem LI_spec (rd : Nat) (v : Int) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (LI rd v) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by mvcgen [LI] <;> pk
theorem jumpFwd_spec : ⦃fun _ s => ⌜XPK ρ s⌝⦄ jumpFwd ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [jumpFwd] <;> pk
attribute [local spec] LI_spec jumpFwd_spec
theorem jumpBack_spec (t) : ⦃fun _ s => ⌜XPK ρ s⌝⦄ (jumpBack t) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [jumpBack] <;> pk
theorem jumpToPcIf_spec (cc t) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (jumpToPcIf cc t) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [jumpToPcIf] <;> pk
theorem deoptIf_spec (cc) : ⦃fun _ s => ⌜XPK ρ s⌝⦄ (deoptIf cc) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [deoptIf] <;> pk
attribute [local spec] jumpBack_spec jumpToPcIf_spec deoptIf_spec
theorem emitAbs_spec (w opc reg addr) :
    ⦃fun _ s => ⌜XPK ρ s⌝⦄ (emitAbs w opc reg addr) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [emitAbs] <;> pk
attribute [local spec] emitAbs_spec
theorem loadLocal_spec (r l) : ⦃fun _ s => ⌜XPK ρ s⌝⦄ (loadLocal r l) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [loadLocal] <;> pk
theorem tagOf_spec (r) : ⦃fun _ s => ⌜XPK ρ s⌝⦄ (tagOf r) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [tagOf] <;> pk
attribute [local spec] loadLocal_spec tagOf_spec
theorem checkOne_spec (l t) : ⦃fun _ s => ⌜XPK ρ s⌝⦄ (checkOne l t) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [checkOne] <;> pk
attribute [local spec] checkOne_spec
theorem checkN_spec (f n l) : ⦃fun _ s => ⌜XPK ρ s⌝⦄ (checkN f l n) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [checkN] <;> pk
  | succ n ih => mvcgen [checkN, ih] <;> pk
attribute [local spec] checkN_spec
theorem checkFacts_spec (f) : ⦃fun _ s => ⌜XPK ρ s⌝⦄ (checkFacts f) ⦃⇓ _ _ s => ⌜XPK ρ s⌝⦄ := by
  mvcgen [checkFacts] <;> pk

end XPK

theorem xjexec_checkFacts_pk (f : BitVec 64) (i : JIn) (s : JS) :
    XPK s (jexec (checkFacts f) i s).2 := by
  have := XPK.checkFacts_spec (ρ := s) f i s ⟨rfl, rfl, rfl⟩
  simp [wp] at this
  exact this

/-- `XSK` across an action, from its Hoare triple. -/
theorem xsk_exec {α} {m : JM α} {P : JS → Prop} {σ : XSnapK}
    (h : ⦃fun _ s => ⌜XSK σ s ∧ P s⌝⦄ m ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄)
    (i : JIn) (s : JS) (hs : XSK σ s) (hp : P s) : XSK σ (jexec m i s).2 := by
  have := h i s ⟨hs, hp⟩
  simp [wp] at this
  exact this

theorem xsk_exec' {α} {m : JM α} {σ : XSnapK}
    (h : ⦃fun _ s => ⌜XSK σ s⌝⦄ m ⦃⇓ _ _ s => ⌜XSK σ s⌝⦄)
    (i : JIn) (s : JS) (hs : XSK σ s) : XSK σ (jexec m i s).2 := by
  have := h i s hs
  simp [wp] at this
  exact this

end SafeJIT.X86.Jit
