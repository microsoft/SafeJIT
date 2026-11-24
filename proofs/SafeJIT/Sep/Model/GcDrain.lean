import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.GcRoots
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.GcDrain`, shared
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
/-- The mark stack holding `T` in the block `d`. -/
def mstkD (d : Addr) (T : List Addr) : IP := iprop(∃ (cap : Nat) (rest : List Byte),
  ⌜T.length ≤ cap ∧ 0 < cap⌝ ∗ ptsN gcCapA (.own 1) rwPerm 8 (BitVec.ofNat 64 cap) ∗
  ptsN gcNA (.own 1) rwPerm 8 (BitVec.ofNat 64 T.length) ∗ ptsN gcStkA (.own 1) rwPerm 8 d ∗
  mblock d (8 * cap) (wordsBytes T ++ rest))
omit J in
omit HG in
theorem mstk_d {T : List Addr} : mstk T ⊣⊢ ∃ d, mstkD d T := by
  unfold mstk mstkD
  constructor
  · iintro ⟨%cap, %d, %rest, H⟩; iexists d, cap, rest; iexact H
  · iintro ⟨%d, %cap, %rest, H⟩; iexists cap, d, rest; iexact H

end SafeJIT.Sep
