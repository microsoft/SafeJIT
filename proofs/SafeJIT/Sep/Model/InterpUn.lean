import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.InterpBin
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.InterpUn`, shared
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
section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit LY J in
/-- The opcodes that replace the top of the stack. -/
def UnOp (op : Nat) : Prop := (27 ≤ op ∧ op ≤ 32) ∨ op = 41
end

section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit LY J in
omit G HG in
theorem u16_v (b1 b2 : Byte) :
    BitVec.setWidth 64 b2 <<< (8#6) ||| BitVec.setWidth 64 b1 =
      BitVec.ofNat 64 (b1.toNat + 256 * b2.toNat) := by
  have h1 := b1.isLt; have h2 := b2.isLt
  have e : BitVec.ofNat 64 (b1.toNat + 256 * b2.toNat) =
      BitVec.setWidth 64 b1 + 256#64 * BitVec.setWidth 64 b2 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]
  rw [e]; bv_decide
end


end SafeJIT.Sep
