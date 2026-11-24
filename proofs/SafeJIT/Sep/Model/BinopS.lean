import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.BinopE
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.BinopS`, shared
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
theorem objAt_str_open {p : Addr} {cs : List Byte} : objAt p (.str cs) ⊢
    ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47⌝ ∗ ⌜cs.length ≤ maxStrLen⌝ := by
  unfold objAt objRo
  iintro ⟨%hp, -, %hl⟩
  isplitr; · ipureintro; exact hp
  ipureintro; exact hl

end SafeJIT.Sep
