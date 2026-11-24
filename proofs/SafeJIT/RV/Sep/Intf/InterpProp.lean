import SafeJIT.Holds
import SafeJIT.RV.Sep.PropOp
import SafeJIT.RV.Sep.Intf.NewObject
import SafeJIT.RV.Sep.Intf.InterpElem
import SafeJIT.Sep.Model.InterpProp

/-! The interface of `SafeJIT.Sep.InterpProp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

theorem globalsInv_ic : globalsInv ⊢ shapesInv ∗ icLoans ∗ (shapesInv -∗ icLoans -∗ globalsInv) := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %h, H1, H2, H3, #H4, #H5, H6, H7, H8⟩
  iframe H7 H8
  iintro H7 H8
  iexists ns, rest, vals
  iframe; isplitr; · ipureintro; exact h
  isplit <;> iassumption
section wf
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
