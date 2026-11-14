import SafeJIT.Holds
import SafeJIT.Sep.PropOp
import SafeJIT.Sep.Intf.NewObject
import SafeJIT.Sep.Intf.InterpElem

/-! The interface of `SafeJIT.Sep.InterpProp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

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
theorem globalsInv_ic : globalsInv ⊢ shapesInv ∗ icLoans ∗ (shapesInv -∗ icLoans -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %h, H1, H2, H3, #H4, #H5, H6, H7, H8⟩
  iframe H7 H8
  iintro H7 H8
  iexists ns, rest, vals
  iframe; isplitr; · ipureintro; exact h
  isplit <;> iassumption
theorem shapesInv_root : shapesInv ⊢ □ shapeAt rootShapeA [] ∗ shapesInv := by
  unfold shapesInv
  iintro ⟨#Hr, H⟩
  isplitl []
  · imodintro; iexact Hr
  iframe H; iexact Hr
section wf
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
theorem sp_wf {fc : FnCode} {pc k : Nat} (hop : fc.byte pc = 44) (hw : fc.InstWF pc k) :
    opSize (fc.byte pc) = 3 ∧ 2 ≤ k ∧ fc.depthAt (pc + 3) = ((k - 1 : Nat) : Int) ∧
      pc + 3 ≤ fc.len := by
  simp only [FnCode.InstWF, FnCode.effect, opSize, opArgBytes, Op.CONST, Op.POP, Op.DUP, Op.DUP2,
    Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL, Op.ADD, Op.SNE, Op.JMP, Op.JMP_IF_FALSE,
    Op.JMP_IF_TRUE, Op.CALL, Op.RETURN, Op.NEW_ARRAY, Op.GET_ELEM, Op.SET_ELEM, Op.GET_LENGTH,
    Op.NEW_OBJECT, Op.GET_PROP, Op.SET_PROP, Op.COUNT] at hw ⊢
  obtain ⟨-, h2, h3, -, h5, -, -, -, -, -, h11, -⟩ := hw
  simp only [hop] at h2 h3 h5 h11 ⊢; simp at h2 h3 h5 h11 ⊢; omega
end wf

/-- `sl_step`, after deciding the branch conditions on constants. -/
macro "sl_stepi " h:ident : tactic =>
  `(tactic| ((try simp (config := {decide := true}) only [ite_true, ite_false]); sl_step $h))
section run
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}

/-- The property instructions, at `40005a54`. -/
spec_theorem op_prop {y g : Nat → BitVec 64} {pc : Nat} {ls st : List (BitVec 64)} {n : Nat}
    (hfx : Fix fi a E m) (hxf : XF x nj d) (hds : DS x y fi p a pc (ls.length + st.length))
    (hg : FKeep f g) (hop : 42 ≤ fi.fc.byte pc) (hop' : fi.fc.byte pc < 45) :
    ⊢ rcx pm Φ E ob p fi -∗ ▷ runLoop x f nj d m Φ p fi a -∗ rsRes x f nj d m Φ p fi a pc ls st n -∗
      WP (AExpr.run ⟨&vm_call_body+0xa80#64, y, g⟩) {{ Φ }}

end run
end SafeJIT.Sep
