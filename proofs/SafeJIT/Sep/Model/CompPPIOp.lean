import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompObjLit
import SafeJIT.Sep.Model.CompPPI
import SafeJIT.Sep.Model.CompPPIE
import SafeJIT.Sep.Model.CompPPLoop
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompPPIOp`, shared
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
@[simp] theorem eoe_nc (e : Em) (op a b : Nat) : (e.emitOpEffect op a b).nconsts = e.nconsts := rfl
omit LY J in
omit G HG in
@[simp] theorem eoe_nl (e : Em) (op a b : Nat) : (e.emitOpEffect op a b).nlocals = e.nlocals := rfl
omit LY J in
omit G HG in
@[simp] theorem eoe_ni (e : Em) (op a b : Nat) : (e.emitOpEffect op a b).nics = e.nics := rfl
omit LY J in
omit G HG in
theorem add1 {p : Nat} (h : p < 2 ^ 16) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 p + 1#64)) = BitVec.ofNat 64 (p + 1) := by
  have k : ∀ b : BitVec 64, b < 0x10000#64 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (b + 1#64)) =
      b + 1#64 := by
    intro b; bv_decide
  rw [k _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp

end SafeJIT.Sep
