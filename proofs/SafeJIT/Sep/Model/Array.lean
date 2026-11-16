import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.HeapExt
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Array`, shared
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
def undefV : BitVec 64 := 0xFFFA000000000003#64
omit LY J in
omit G in
theorem wordsBytes_replicate_succ (k : Nat) (v : BitVec 64) :
    wordsBytes (List.replicate (k + 1) v) = bytesOf 8 v ++ wordsBytes (List.replicate k v) := by
  simp [wordsBytes, List.replicate_succ]
omit LY J in
theorem words_step {a : Addr} {v : BitVec 64} (k : Nat) :
    ptsN a (.own 1) rwPerm 8 v ∗ bytesAt (a + 8#64) rwPerm (wordsBytes (List.replicate k v)) ⊢
      bytesAt a rwPerm (wordsBytes (List.replicate (k + 1) v)) := by
  rw [wordsBytes_replicate_succ, ptsN_eq_bytes]
  refine .trans ?_ (bytesQ_append _ _ _).2
  simp only [bytesOf_length]; exact .rfl
omit LY J in
theorem ptsN_cast {a b : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w w' : BitVec (8 * n)}
    (ha : a = b) (hw : w = w') : ptsN a dq p n w ⊢ ptsN b dq p n w' := ha ▸ hw ▸ .rfl
omit LY J in
omit G in
theorem wordsBytes_length : ∀ vs : List (BitVec 64), (wordsBytes vs).length = 8 * vs.length
  | [] => rfl
  | v :: vs => by
    have := wordsBytes_length vs
    simp only [wordsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at *
    rw [this]; simp; omega

end SafeJIT.Sep
