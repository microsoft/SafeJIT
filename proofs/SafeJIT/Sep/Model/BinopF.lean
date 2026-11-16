import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Binop
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.BinopF`, shared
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
open Lean Meta Elab Tactic
omit LY J in
omit G in
theorem FAgS.fkeep {f g : Nat → BitVec 64} (h : FAgS f g) : FKeep f g := fun r hr => h r (by omega) (by omega) (by omega)
omit LY J in
omit G in
theorem FAg4.fkeep {f g : Nat → BitVec 64} (h : FAg4 f g) : FKeep f g := fun r hr => h r (by omega) (by omega) (by omega) (by omega)
omit LY J in
omit G in
theorem FKeep.trans {f g h : Nat → BitVec 64} (a : FKeep f g) (b : FKeep g h) : FKeep f h := fun r hr =>
  (b r hr).trans (a r hr)
omit J in
theorem isNum_valOk {v : BitVec 64} (h : IsNum v) : ⊢ valOk v := by
  unfold valOk; iintro; ileft; ipureintro; exact h
omit LY J in
/-- `rt_binop`'s stack: its 10-word frame above `to_int32`'s (the deepest callee). -/
def boW (nj : Nat) : Nat := t32W nj + 10
omit LY J in
theorem boW_ge (nj : Nat) : 222 ≤ boW nj := by
  have := tsW_ge nj; unfold boW t32W tnW; omega
omit LY J in
/-- The booleans `true` and `false`. -/
def isBoolV (r : BitVec 64) : Prop := r = 0xFFFA000000000001#64 ∨ r = 0xFFFA000000000000#64

end SafeJIT.Sep
