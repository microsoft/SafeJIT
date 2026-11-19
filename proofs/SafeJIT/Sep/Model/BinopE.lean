import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.BinopF
import SafeJIT.Sep.Model.Eq
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.BinopE`, shared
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
omit HG in
theorem slots_split_top {a b : Addr} {k : Nat} (j : Nat) (hj : j ≤ k)
    (hb : b = a + BitVec.ofNat 64 (8 * (k - j))) : slots a k ⊣⊢ slots a (k - j) ∗ slots b j := by
  have h := slots_split (a := a) (b := b) (k - j) j hb
  rwa [Nat.sub_add_cancel hj] at h
omit LY J in
omit G HG in
theorem addr_split96 (x2 : BitVec 64) (t : Nat) (ht : 2 ≤ t) (hsl : 8 * (t + 10) ≤ x2.toNat) :
    x2 - 80 - 16 = x2 - BitVec.ofNat 64 (8 * (t + 10)) + BitVec.ofNat 64 (8 * (t - 2)) := by
  bv_omega
omit J in
theorem special_valOk {v : BitVec 64} (h : IsSpecial v) : ⊢ valOk v := by
  unfold valOk; iright; ileft; ipureintro; exact h

end SafeJIT.Sep
