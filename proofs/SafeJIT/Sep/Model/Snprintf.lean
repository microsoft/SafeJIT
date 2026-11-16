import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Printf
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Snprintf`, shared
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
/-- `buf` (`ws`) after `snprintf(buf, cap, …)` formatted `out`: its first `cap - 1` bytes, then NUL. -/
def SnOut (cap : Nat) (out ws : List Byte) : Prop :=
  ws.length = cap ∧ (∀ j, j < out.length → j < cap - 1 → ws.getD j 0 = out.getD j 0) ∧
    ws.getD (min out.length (cap - 1)) 0 = 0
omit LY J in
/-- What the `printf` family returns after emitting `n` bytes. -/
def pfRet (n : Nat) : BitVec 64 := if 0x7fffffff < n then 0xffffffffffffffff#64 else BitVec.ofNat 64 n

end SafeJIT.Sep
