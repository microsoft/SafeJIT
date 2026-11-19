import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.GetElem
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Object
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.PropGet`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit J in
theorem shapeAt_frag {s : Addr} {ns : List Nat} : shapeAt s ns ⊢ G.γs ↪◯MAP[s]{.discard} ns := by
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨-, H, -⟩; iexact H
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, -, H, -⟩; iexact H
omit J in
/-- A shape has one list of properties. -/
theorem shapeAt_agree {s : Addr} {ns ns' : List Nat} : ⊢ shapeAt s ns -∗ shapeAt s ns' -∗ ⌜ns = ns'⌝ := by
  iintro H1 H2
  ihave H1 := shapeAt_frag $$ H1
  ihave H2 := shapeAt_frag $$ H2
  iapply ghost_map_elem_agree G.γs s _ _ ns ns'; iframe
omit LY J in
/-- The `%s` of a (possibly null) property name. -/
theorem gpName_str (b : Addr) (args : List (BitVec 64)) {pn : Perm} {t : List Byte} (hpn : pn.r = true) :
    cstrQ b .discard pn t ⊢ ∃ (ss2 : List StrR) (l2 : Nat),
      ⌜DirS (115#8 :: geErrPost) (b :: args) ss2 l2 ∧ l2 ≤ 6 + t.length⌝ ∗ strsAt ss2 := by
  have hp' : parseDir (115#8 :: geErrPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrPost } := by rfl
  unfold cstrQ
  iintro ⟨%h0, H⟩
  by_cases hb : b = 0
  · iexists [], 6
    isplitl []
    · ipureintro
      refine ⟨?_, by omega⟩
      simp [DirS, hp', Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hb]
    · simp only [strsAt]; iempintro
  · iexists [⟨b, .discard, pn, t⟩], t.length
    isplitl []
    · ipureintro
      refine ⟨?_, by omega⟩
      simp [DirS, hp', Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpn]
      exact ⟨hb, fun _ => h0⟩
    · simp only [strsAt]; isplitl; · iexact H
      iempintro
section
variable [HG : HeapGS]
omit J in
instance {n sh nx sl} : Persistent (icOk n sh nx sl) := by unfold icOk; infer_instance
end


end SafeJIT.Sep
