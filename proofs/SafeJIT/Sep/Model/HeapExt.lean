import SafeJIT.Holds
import SafeJIT.Proc.Mem
import SafeJIT.Proc.MemFacts
import SafeJIT.Proc.Syscall
import SafeJIT.Sep.Bytecode
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Ghost
import SafeJIT.Sep.Kind
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Runtime
import SafeJIT.Sep.Model.StrtodTail
import SafeJIT.Sep.PtsN
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Heap`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
section
variable [HG : HeapGS]
omit LY J in
/-- The `malloc` header and padding of the fresh block of a collectible object, for `gc_add`. -/
abbrev newBlk (p : Addr) (k : Kind) : IP :=
  iprop(ptsN (p - 16) (.own 1) rwPerm 8 (BitVec.ofNat _ k.bsz) ∗ mpad p k.bsz)
end


end SafeJIT.Sep
