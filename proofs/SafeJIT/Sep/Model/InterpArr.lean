import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.InterpUn
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.InterpArr`, shared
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
omit J in
theorem vstk_bytes : ∀ (vs : List (BitVec 64)) (a : Addr),
    vstk a vs ⊢ bytesQ a (.own 1) rwPerm (wordsBytes vs)
  | [], _ => by simp only [vstk, wordsBytes, List.flatMap_nil, bytesQ]; exact .rfl
  | v :: vs, a => by
    simp only [vstk]
    iintro ⟨H, -, Hs⟩
    ihave Hs := vstk_bytes vs (a + 8) $$ Hs
    rw [show wordsBytes (v :: vs) = bytesOf 8 v ++ wordsBytes vs by simp [wordsBytes]]
    iapply (bytesQ_append _ _ a).2
    rw [bytesOf_length, ← ptsN_eq_bytes]
    iframe H; iexact Hs

end SafeJIT.Sep
