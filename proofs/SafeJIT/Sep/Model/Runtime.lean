import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Perror
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Runtime`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
/-- `"out of memory\n"`. -/
def oomMsg : List Byte := [111, 117, 116, 32, 111, 102, 32, 109, 101, 109, 111, 114, 121, 10]
omit LY J in
/-- `"Uncaught "`. -/
def uncMsg : List Byte := [85, 110, 99, 97, 117, 103, 104, 116, 32]
omit LY J in
/-- The size `xmalloc(n)` asks for: `n`, or `1` if `n = 0`. -/
abbrev xmSize (v : BitVec 64) : Nat := if v = 0 then 1 else v.toNat
omit LY J in
/-- The old block passed to `realloc`. -/
abbrev oldBlk (p : Addr) (bs : List Byte) : IP := iprop(⌜p = 0 ∧ bs = []⌝ ∨ mblock p bs.length bs)
omit LY J in
theorem oldBlk_freeable {p : Addr} {bs : List Byte} : oldBlk p bs ⊢ freeable p := by
  iintro (⟨%h, -⟩ | H)
  · iexists 0, []; ileft; ipureintro; exact h
  · iapply mblock_freeable $$ H
omit LY J in
/-- The callee-saved FP registers `fs0..fs11` are preserved. -/
def FKeep (f f' : Nat → BitVec 64) : Prop := ∀ r, (r = 8 ∨ r = 9 ∨ (18 ≤ r ∧ r ≤ 27)) → f' r = f r
omit LY J in
omit G in
theorem FKeep.rfl' {f : Nat → BitVec 64} : FKeep f f := fun _ _ => rfl

end SafeJIT.Sep
