import SafeJIT.RV.Jit.Model
import Std.Tactic.Do
open Std.Do SafeJIT.Jit
set_option mvcgen.warning false

/-!
# Fixup targets are bytecode pcs

`FT c i s`: every recorded jump to a bytecode pc targets a pc below the code length (and the
side condition `c i` holds). The jumps the main loop records come from well-formed jump
instructions, whose targets are instruction starts.
-/

namespace SafeJIT.Jit

/-- All fixups of `F` target pcs below `n`. -/
def FixLt (n : Nat) (F : List (Nat × Nat)) : Prop := ∀ f ∈ F, f.2 < n

@[simp] theorem fixLt_snoc {n : Nat} {F : List (Nat × Nat)} {a t : Nat} :
    FixLt n (F ++ [(a, t)]) ↔ FixLt n F ∧ t < n := by
  simp only [FixLt, List.mem_append, List.mem_singleton]
  constructor
  · intro h; exact ⟨fun f hf => h f (.inl hf), h _ (.inr rfl)⟩
  · rintro ⟨h1, h2⟩ f (hf | rfl)
    · exact h1 f hf
    · exact h2

def FT (i0 : JIn) (i : JIn) (s : JS) : Prop := i = i0 ∧ FixLt i0.fc.len s.fix

attribute [local spec] ADD SUB SLT SLTU XOR OR AND MUL DIV REM ADDW SUBW SLLW SRLW SRAW ADDI SLTIU XORI ANDI
  SLLI SRLI ADDIW LD LWU SD SW LUI JALR SEXT_W FADD_D FSUB_D FMUL_D FDIV_D FNEG_D FLE_D FLT_D FEQ_D FCVT_D_W
  FMV_X_D FMV_D_X len stackOff stypeAt

variable {c : JIn}

namespace FT

macro "tl" : tactic => `(tactic| all_goals (try simp_all +zetaDelta [FT]))

theorem put_spec (w : W) :
    ⦃fun i s => ⌜FT c i s⌝⦄ (put w : JM Unit) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [put] <;> tl

attribute [local spec] put_spec

theorem fail_spec : ⦃fun i s => ⌜FT c i s⌝⦄ (fail : JM Unit) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [fail] <;> tl
theorem patchTo_spec (a t) : ⦃fun i s => ⌜FT c i s⌝⦄ (patchTo a t : JM Unit) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [patchTo] <;> tl
attribute [local spec] fail_spec patchTo_spec
theorem branchFwd_spec (f a b) : ⦃fun i s => ⌜FT c i s⌝⦄ (branchFwd f a b) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [branchFwd] <;> tl
theorem setPcMap_spec (j v) : ⦃fun i s => ⌜FT c i s⌝⦄ (setPcMap j v) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [setPcMap] <;> tl
theorem patchHere_spec (a) : ⦃fun i s => ⌜FT c i s⌝⦄ (patchHere a : JM Unit) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [patchHere] <;> tl
attribute [local spec] branchFwd_spec setPcMap_spec patchHere_spec
theorem LI_spec (rd : Nat) (v : Int) : ⦃fun i s => ⌜FT c i s⌝⦄ (LI rd v) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction v using LI.induct with
  | case1 v h => rw [LI, if_pos h]; mvcgen <;> tl
  | case2 v h1 h2 => rw [LI, if_neg h1, if_pos h2]; mvcgen <;> tl
  | case3 v h1 h2 ih => rw [LI, if_neg h1, if_neg h2]; mvcgen [ih] <;> tl
attribute [local spec] LI_spec
theorem LDX_spec (rd b off) : ⦃fun i s => ⌜FT c i s⌝⦄ (LDX rd b off) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by mvcgen [LDX] <;> tl
theorem SDX_spec (rd b off) : ⦃fun i s => ⌜FT c i s⌝⦄ (SDX rd b off) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by mvcgen [SDX] <;> tl
theorem jumpFwd_spec : ⦃fun i s => ⌜FT c i s⌝⦄ jumpFwd ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by mvcgen [jumpFwd] <;> tl
theorem jumpBack_spec (t) : ⦃fun i s => ⌜FT c i s⌝⦄ (jumpBack t) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by mvcgen [jumpBack] <;> tl
theorem jumpToPc_spec (t) : ⦃fun i s => ⌜FT c i s ∧ t < c.fc.len⌝⦄ (jumpToPc t) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [jumpToPc, jumpBack_spec] <;> tl
attribute [local spec] LDX_spec SDX_spec jumpFwd_spec jumpBack_spec jumpToPc_spec
theorem jumpToPcUnless_spec (f a b t) :
    ⦃fun i s => ⌜FT c i s ∧ t < c.fc.len⌝⦄ (jumpToPcUnless f a b t) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [jumpToPcUnless] <;> tl
theorem deoptIf_spec (f a b) : ⦃fun i s => ⌜FT c i s⌝⦄ (deoptIf f a b) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [deoptIf] <;> tl
theorem spillN_spec (l n) : ⦃fun i s => ⌜FT c i s⌝⦄ (spillN l n) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [spillN] <;> tl
  | succ n ih => mvcgen [spillN, ih] <;> tl
theorem fillN_spec (l n) : ⦃fun i s => ⌜FT c i s⌝⦄ (fillN l n) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [fillN] <;> tl
  | succ n ih => mvcgen [fillN, ih] <;> tl
attribute [local spec] spillN_spec fillN_spec
theorem spillLocals_spec : ⦃fun i s => ⌜FT c i s⌝⦄ spillLocals ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [spillLocals, nlreg] <;> tl
theorem fillLocals_spec : ⦃fun i s => ⌜FT c i s⌝⦄ fillLocals ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [fillLocals, nlreg] <;> tl
attribute [local spec] spillLocals_spec fillLocals_spec
theorem callHelper_spec (h) : ⦃fun i s => ⌜FT c i s⌝⦄ (callHelper h) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [callHelper] <;> tl
theorem loadLocal_spec (r l) : ⦃fun i s => ⌜FT c i s⌝⦄ (loadLocal r l) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [loadLocal] <;> tl
theorem boxInt_spec (r) : ⦃fun i s => ⌜FT c i s⌝⦄ (boxInt r) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by mvcgen [boxInt] <;> tl
attribute [local spec] loadLocal_spec boxInt_spec
theorem loadConst_spec (r v) : ⦃fun i s => ⌜FT c i s⌝⦄ (loadConst r v) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [loadConst] <;> tl
attribute [local spec] loadConst_spec
theorem loadStack_spec (r k) : ⦃fun i s => ⌜FT c i s⌝⦄ (loadStack r k) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [loadStack] <;> tl
theorem setPending_spec (k t a) : ⦃fun i s => ⌜FT c i s⌝⦄ (setPending k t a) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [setPending] <;> tl
attribute [local spec] setPending_spec
theorem storeStack_spec (r k t) : ⦃fun i s => ⌜FT c i s⌝⦄ (storeStack r k t) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [storeStack] <;> tl
theorem materialize_spec (k t a) : ⦃fun i s => ⌜FT c i s⌝⦄ (materialize k t a) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [materialize] <;> tl
attribute [local spec] materialize_spec
theorem flushN_spec (k n) : ⦃fun i s => ⌜FT c i s⌝⦄ (flushN k n) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [flushN] <;> tl
  | succ n ih => mvcgen [flushN, ih] <;> tl
attribute [local spec] flushN_spec
theorem flushBelow_spec (n) : ⦃fun i s => ⌜FT c i s⌝⦄ (flushBelow n) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [flushBelow] <;> tl
theorem convLocal_spec (l k n) : ⦃fun i s => ⌜FT c i s⌝⦄ (convLocal l k n) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [convLocal] <;> tl
  | succ n ih => mvcgen [convLocal, ih] <;> tl
theorem stubN_spec (k n) : ⦃fun i s => ⌜FT c i s⌝⦄ (stubN k n) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [stubN] <;> tl
  | succ n ih => mvcgen [stubN, ih] <;> tl
theorem snapN_spec (k n) : ⦃fun i s => ⌜FT c i s⌝⦄ (snapN k n) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction n generalizing k with
  | zero => mvcgen [snapN] <;> tl
  | succ n ih => mvcgen [snapN, ih] <;> tl
theorem virtKeep_spec (pc op d) : ⦃fun i s => ⌜FT c i s⌝⦄ (virtKeep pc op d) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [virtKeep] <;> tl
attribute [local spec] flushBelow_spec convLocal_spec stubN_spec snapN_spec virtKeep_spec
theorem refine_spec (k t) : ⦃fun i s => ⌜FT c i s⌝⦄ (refine k t) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [refine] <;> tl
theorem forgetAll_spec : ⦃fun i s => ⌜FT c i s⌝⦄ forgetAll ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [forgetAll] <;> tl
attribute [local spec] jumpToPcUnless_spec deoptIf_spec callHelper_spec loadStack_spec storeStack_spec
  refine_spec forgetAll_spec
theorem guardInt_spec (r k) : ⦃fun i s => ⌜FT c i s⌝⦄ (guardInt r k) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [guardInt] <;> tl
theorem guardBool_spec (r k) : ⦃fun i s => ⌜FT c i s⌝⦄ (guardBool r k) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [guardBool] <;> tl
theorem guardArray_spec (r k) : ⦃fun i s => ⌜FT c i s⌝⦄ (guardArray r k) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [guardArray] <;> tl
theorem loadDouble_spec (r k) : ⦃fun i s => ⌜FT c i s⌝⦄ (loadDouble r k) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [loadDouble] <;> tl
theorem canonNan_spec (r) : ⦃fun i s => ⌜FT c i s⌝⦄ (canonNan r) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by mvcgen [canonNan] <;> tl
theorem boxBool_spec (r) : ⦃fun i s => ⌜FT c i s⌝⦄ (boxBool r) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by mvcgen [boxBool] <;> tl
attribute [local spec] guardInt_spec guardBool_spec guardArray_spec loadDouble_spec canonNan_spec
  boxBool_spec
theorem genIntArith_spec (op) : ⦃fun i s => ⌜FT c i s⌝⦄ (genIntArith op) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [genIntArith] <;> tl
attribute [local spec] genIntArith_spec
theorem genBinop_spec (i0 : JIn) (pc op d br) :
    ⦃fun i s => ⌜FT i0 i s ∧ ∀ o t, br = some (o, t) → t < i0.fc.len⌝⦄ (genBinop pc op d br)
      ⦃⇓ _ i s => ⌜FT i0 i s⌝⦄ := by
  rcases br with _ | ⟨_, _⟩ <;> mvcgen [genBinop] <;> tl
theorem genUnop_spec (pc op d) : ⦃fun i s => ⌜FT c i s⌝⦄ (genUnop pc op d) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [genUnop] <;> tl
theorem genCondJump_spec (i0 : JIn) (pc op d t) :
    ⦃fun i s => ⌜FT i0 i s ∧ t < i0.fc.len⌝⦄ (genCondJump pc op d t) ⦃⇓ _ i s => ⌜FT i0 i s⌝⦄ := by mvcgen [genCondJump] <;> tl
theorem genGetElem_spec (pc d) : ⦃fun i s => ⌜FT c i s⌝⦄ (genGetElem pc d) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [genGetElem] <;> tl
theorem genSetElem_spec (pc d) : ⦃fun i s => ⌜FT c i s⌝⦄ (genSetElem pc d) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [genSetElem] <;> tl
theorem genGetLength_spec (pc d) : ⦃fun i s => ⌜FT c i s⌝⦄ (genGetLength pc d) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [genGetLength] <;> tl
theorem patchAll_spec (gs) : ⦃fun i s => ⌜FT c i s⌝⦄ (patchAll gs) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction gs with
  | nil => mvcgen [patchAll] <;> tl
  | cons g gs ih => mvcgen [patchAll, ih] <;> tl
attribute [local spec] patchAll_spec
theorem genIcCheck_spec (a b) : ⦃fun i s => ⌜FT c i s⌝⦄ (genIcCheck a b) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [genIcCheck] <;> tl
attribute [local spec] genIcCheck_spec
set_option maxHeartbeats 4000000 in
theorem genGetProp_spec (pc d) : ⦃fun i s => ⌜FT c i s⌝⦄ (genGetProp pc d) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [genGetProp] <;> tl
theorem setPropHit_spec : ⦃fun i s => ⌜FT c i s⌝⦄ setPropHit ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [setPropHit] <;> tl
attribute [local spec] setPropHit_spec
theorem setPropTail_spec (ms) : ⦃fun i s => ⌜FT c i s⌝⦄ (setPropTail ms) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [setPropTail] <;> tl
attribute [local spec] setPropTail_spec
theorem setPropHead_spec (pc d) : ⦃fun i s => ⌜FT c i s⌝⦄ (setPropHead pc d) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [setPropHead] <;> tl
attribute [local spec] setPropHead_spec
theorem genSetProp_spec (pc d) : ⦃fun i s => ⌜FT c i s⌝⦄ (genSetProp pc d) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [genSetProp] <;> tl
attribute [local spec] genGetProp_spec genSetProp_spec
theorem genObjOp_spec (pc d) : ⦃fun i s => ⌜FT c i s⌝⦄ (genObjOp pc d) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [genObjOp] <;> tl
attribute [local spec] genBinop_spec genUnop_spec genCondJump_spec genGetElem_spec genSetElem_spec
  genGetLength_spec genObjOp_spec
theorem tgt_lt {fc : Sep.FnCode} {pc : Nat} (hw : fc.CodeWF) (hd : 0 ≤ fc.depthAt pc)
    (hop : fc.byte pc = Sep.Op.JMP ∨ fc.byte pc = Sep.Op.JMP_IF_FALSE ∨ fc.byte pc = Sep.Op.JMP_IF_TRUE) :
    fc.u16 (pc + 1) < fc.len := by
  have h := (hw.2.2.2.2.2 pc hd).2.2.2.2.2.2.2.2.2.1 hop
  simp only [Sep.FnCode.depthAt] at h; split at h <;> omega

set_option maxRecDepth 10000 in
theorem genInsn_spec' (i0 : JIn) (pc op d) (hw : i0.fc.CodeWF) (hd : 0 ≤ i0.fc.depthAt pc)
    (hop : i0.fc.byte pc = op) :
    ⦃fun i s => ⌜FT i0 i s⌝⦄ (genInsn pc op d) ⦃⇓ _ i s => ⌜FT i0 i s⌝⦄ := by
  mvcgen [genInsn] <;> tl
  · exact tgt_lt hw hd (.inl hop)
  · exact tgt_lt hw hd (by rw [hop]; omega)
  · rename_i h
    obtain ⟨-, hlt, hj, -⟩ := h
    have hn : 0 ≤ i0.fc.depthAt (pc + Sep.opSize op) := by
      have := (hw.2.2.2.2.2 pc hd).2.2.2.2.2.2.2.2.2.2.2
      simp only [hop] at this; exact this hlt
    exact tgt_lt hw hn (.inr hj)
theorem genStub_spec (pc) : ⦃fun i s => ⌜FT c i s⌝⦄ (genStub pc) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [genStub] <;> tl
theorem clearPcMap_spec (a k) : ⦃fun i s => ⌜FT c i s⌝⦄ (clearPcMap a k) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction k generalizing a with
  | zero => mvcgen [clearPcMap] <;> tl
  | succ k ih => mvcgen [clearPcMap, ih] <;> tl
attribute [local spec] genStub_spec clearPcMap_spec
theorem checkOne_spec (l t) : ⦃fun i s => ⌜FT c i s⌝⦄ (checkOne l t) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [checkOne] <;> tl
attribute [local spec] checkOne_spec
theorem checkN_spec (f l n) : ⦃fun i s => ⌜FT c i s⌝⦄ (checkN f l n) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction n generalizing l with
  | zero => mvcgen [checkN] <;> tl
  | succ n ih => mvcgen [checkN, ih] <;> tl
attribute [local spec] checkN_spec
theorem checkFacts_spec (f) : ⦃fun i s => ⌜FT c i s⌝⦄ (checkFacts f) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [checkFacts] <;> tl
theorem setHead_spec (pc v) : ⦃fun i s => ⌜FT c i s⌝⦄ (setHead pc v) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  mvcgen [setHead] <;> tl
attribute [local spec] checkFacts_spec setHead_spec

theorem genInsn_spec (i0 : JIn) (hw : i0.fc.CodeWF) (pc op d) :
    ⦃fun i s => ⌜FT i0 i s ∧ 0 ≤ i0.fc.depthAt pc ∧ i0.fc.byte pc = op⌝⦄ (genInsn pc op d)
      ⦃⇓ _ i s => ⌜FT i0 i s⌝⦄ := by
  intro i s ⟨h, hd, hop⟩
  exact genInsn_spec' i0 pc op d hw hd hop i s h

set_option maxHeartbeats 2000000 in
theorem genStep_spec (i0 : JIn) (hw : i0.fc.CodeWF) (pc) :
    ⦃fun i s => ⌜FT i0 i s⌝⦄ (genStep pc) ⦃⇓ _ i s => ⌜FT i0 i s⌝⦄ := by
  have hs := genInsn_spec i0 hw
  mvcgen [genStep, genBody, hs] <;> tl

theorem saveRegs_spec (k rs) : ⦃fun i s => ⌜FT c i s⌝⦄ (saveRegs k rs) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction rs generalizing k with
  | nil => mvcgen [saveRegs] <;> tl
  | cons r rs ih => mvcgen [saveRegs, ih] <;> tl
theorem restoreRegs_spec (k rs) : ⦃fun i s => ⌜FT c i s⌝⦄ (restoreRegs k rs) ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  induction rs generalizing k with
  | nil => mvcgen [restoreRegs] <;> tl
  | cons r rs ih => mvcgen [restoreRegs, ih] <;> tl
attribute [local spec] saveRegs_spec restoreRegs_spec
theorem genPrologue_spec : ⦃fun i s => ⌜FT c i s⌝⦄ genPrologue ⦃⇓ _ i s => ⌜FT c i s⌝⦄ := by
  unfold genPrologue; generalize savedRegs = R
  mvcgen <;> tl
end FT

end SafeJIT.Jit
