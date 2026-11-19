import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompPPLoop
import SafeJIT.Sep.Model.CompTokIs
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompObjLit`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
omit LY J in
omit G HG in
theorem nest_slt {n : Nat} (h : n < 1000) : (1000#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.signExtend 64 (BitVec.ofNat 32 n) + 1#64))) = false := by
  have k : ∀ b : BitVec 32, b < 1000#32 → (1000#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 b + 1#64))) = false := by
    intro b; bv_decide
  exact k _ (by rw [BitVec.lt_def]; simp; omega)

end SafeJIT.Sep
