import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompIncOk
import SafeJIT.Sep.Model.CompPPIOp
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompPPIPost`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
omit LY J in
theorem LvOk.nl {r : BitVec 64} {e e' : Em} {kd : BitVec 32} {i : Nat} (h : LvOk r e kd i)
    (hn : e'.nlocals = e.nlocals) : LvOk r e' kd i := by
  obtain ⟨a, b, c, d, l, g⟩ := h
  exact ⟨a, b, c, d, fun k => hn ▸ l k, g⟩

end SafeJIT.Sep
