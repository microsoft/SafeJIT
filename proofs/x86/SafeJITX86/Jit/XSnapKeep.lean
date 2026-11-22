import SafeJITX86.Jit.Traj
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
  · simp only [isBinop, Sep.Op.ADD, Sep.Op.SNE, decide_eq_true_eq] at hb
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
