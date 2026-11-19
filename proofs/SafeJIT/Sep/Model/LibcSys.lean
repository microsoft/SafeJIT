import SafeJIT.Holds
import SafeJIT.Proc.Mem
import SafeJIT.Proc.MemFacts
import SafeJIT.Proc.Syscall
import SafeJIT.Sep.Bytecode
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Ghost
import SafeJIT.Sep.Kind
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Errno
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Sys
import SafeJIT.Sep.PtsN
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.LibcSys`, shared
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
/-- `__syscall_ret` reports a kernel error `r ∈ [-4095, -1]`. -/
def sysFailed (r : BitVec 64) : Prop := r + 4095#64 ≤ 4094#64
omit LY J in
instance (r : BitVec 64) : Decidable (sysFailed r) := by unfold sysFailed; infer_instance
omit LY J in
/-- The result of `__syscall_ret r`. -/
def sysRetVal (r : BitVec 64) : BitVec 64 := if sysFailed r then -1 else r
omit LY J in
omit G in
theorem sysFailed_iff (r : BitVec 64) : sysFailed r ↔ Sys.isErr r := by
  unfold sysFailed Sys.isErr
  constructor
  · intro h; exact ⟨(0 - r).toNat, by bv_omega, by bv_omega, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_decide⟩
  · rintro ⟨e, h1, h2, rfl⟩; bv_omega

end SafeJIT.Sep
