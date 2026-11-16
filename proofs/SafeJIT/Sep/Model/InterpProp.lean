import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.InterpBin
import SafeJIT.Sep.Model.InterpRun
import SafeJIT.Sep.Model.Object
import SafeJIT.Sep.Model.PropSet
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.InterpProp`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit J in
/-- The inline-cache fields of a live function. -/
theorem objAt_ics {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ⌜fi.ics.length < 2 ^ 16 ∧ fi.icsP.toNat % 8 = 0 ∧
      ∀ pc, 0 ≤ fi.fc.depthAt pc → (fi.fc.byte pc = Op.GET_PROP ∨ fi.fc.byte pc = Op.SET_PROP) →
        fi.fc.u16 (pc + 1) < fi.ics.length⌝ ∗
      ptsN (p + 120#64) .discard rwPerm 8 fi.icsP ∗ □ ([∗list] n ∈ fi.ics, propName n) := by
  unfold objAt objRo objRest fnIcRo
  iintro ⟨-, -, -, -, -, %h, H120, -, #Hp⟩
  isplitr; · ipureintro; exact h
  iframe H120; iexact Hp
omit J in
theorem shapesInv_root : shapesInv ⊢ □ shapeAt rootShapeA [] ∗ shapesInv := by
  unfold shapesInv
  iintro ⟨#Hr, H⟩
  isplitl []
  · imodintro; iexact Hr
  iframe H; iexact Hr
section
omit G HG
omit LY J in
omit G HG

theorem gp_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 43) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 3 ∧ 1 ≤ k ∧ fc.depthAt (pc + 3) = (k : Int) ∧ k ≤ fc.maxStack ∧
      pc + 3 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH,
    Op.NEW_OBJECT, Op.GET_PROP, Op.SET_PROP, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, h4, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega
end

section
omit G HG
omit LY J in
theorem sp_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 44) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 3 ∧ 2 ≤ k ∧ fc.depthAt (pc + 3) = ((k - 1 : Nat) : Int) ∧
      pc + 3 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH,
    Op.NEW_OBJECT, Op.GET_PROP, Op.SET_PROP, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega
end


end SafeJIT.Sep
