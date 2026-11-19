import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.InterpBin
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.InterpCall`, shared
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
omit LY J in
omit G HG in
theorem call_sp {s : BitVec 64} {k : Nat} (h1 : s.toNat % 16 = 0) (h2 : 8 * k + 160 ≤ s.toNat) :
    (s - 160).toNat % 16 = 0 ∧ 8 * k ≤ (s - 160).toNat := by bv_omega

end SafeJIT.Sep
