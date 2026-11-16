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
import SafeJIT.Sep.Model.LibcSys
import SafeJIT.Sep.Model.Malloc
import SafeJIT.Sep.Model.Sys
import SafeJIT.Sep.PtsN
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Alloc`, shared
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
/-- Something `free` accepts at `p`. -/
abbrev freeable (p : Addr) : IP := iprop(∃ (n : Nat) (bs : List Byte), ⌜p = 0⌝ ∨ mblock p n bs)
omit LY J in
theorem mblock_freeable {p : Addr} {n : Nat} {bs : List Byte} : mblock p n bs ⊢ freeable p := by
  iintro H; iexists n, bs; iright; iexact H

end SafeJIT.Sep
