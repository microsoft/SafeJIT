import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.StrtodTail
import SafeJIT.Sep.Model.ToStr
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.ToStrArr`, shared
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
/-- Carve `n` bytes at offset `i` out of a range, to be replaced by any `n` bytes. -/
theorem bytesQ_mid {dq : DFrac} {p : Perm} (bs : List Byte) (i n : Nat) (a : Addr)
    (h : i + n ≤ bs.length) :
    bytesQ a dq p bs ⊢ bytesQ (a + BitVec.ofNat 64 i) dq p ((bs.drop i).take n) ∗
      ∀ ds, ⌜ds.length = n⌝ -∗ bytesQ (a + BitVec.ofNat 64 i) dq p ds -∗
        bytesQ a dq p (bs.take i ++ ds ++ bs.drop (i + n)) := by
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_split bs i a).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_split (bs.drop i) n _).1 $$ H2
  rw [show min i bs.length = i by omega]
  iframe H2
  iintro %ds %hds H
  iapply (bytesQ_append _ _ a).2
  isplitl [H1 H]
  · iapply (bytesQ_append _ _ a).2
    iframe H1
    rw [List.length_take, show min i bs.length = i by omega]
    iexact H
  · rw [List.drop_drop, List.length_append, List.length_take, hds, show min i bs.length = i by omega]
    simp only [List.length_drop, show min n (bs.length - i) = n by omega]
    rw [show a + BitVec.ofNat 64 i + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (i + n) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    iexact H3

end SafeJIT.Sep
