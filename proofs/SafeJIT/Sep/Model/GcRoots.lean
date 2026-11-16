import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.GcInv
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.SetElem
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.GcRoots`, shared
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
theorem ptsN_at {a b : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w : BitVec (8 * n)} (h : a = b) :
    ptsN a dq p n w ⊢ ptsN b dq p n w := h ▸ .rfl
omit LY J in
omit HG in
theorem words_cons_iff {dq : DFrac} {p : Perm} (a : Addr) (w : BitVec 64) (ws : List (BitVec 64)) :
    bytesQ a dq p (wordsBytes (w :: ws)) ⊣⊢ ptsN a dq p 8 w ∗ bytesQ (a + 8) dq p (wordsBytes ws) := by
  unfold wordsBytes
  rw [List.flatMap_cons, ptsN_eq_bytes]
  have := bytesQ_append (a := a) (dq := dq) (p := p) (bytesOf 8 w) (ws.flatMap fun w => bytesOf 8 w)
  rw [bytesOf_length] at this; exact this
omit J in
/-- Words with valid values are a `vstk`. -/
theorem vstk_words : ∀ (a : Addr) (vs : List (BitVec 64)),
    bytesQ a (.own 1) rwPerm (wordsBytes vs) ∗ □ ([∗list] v ∈ vs, valOk v) ⊣⊢ vstk a vs
  | a, [] => by
    simp only [vstk, wordsBytes, List.flatMap_nil, bytesQ_nil]
    constructor
    · iintro ⟨-, -⟩; iempintro
    · iintro -; isplitl []; · iempintro
      imodintro; iempintro
  | a, v :: vs => by
    simp only [vstk]
    constructor
    · iintro ⟨Hb, #Hv, #Hvs⟩
      ihave ⟨Hp, Hr⟩ := (words_cons_iff a v vs).1 $$ Hb
      iframe Hp Hv; iapply (vstk_words (a + 8) vs).1; iframe Hr Hvs
    · iintro ⟨Hp, #Hv, Hr⟩
      ihave ⟨Hr, #Hvs⟩ := (vstk_words (a + 8) vs).2 $$ Hr
      isplitl [Hp Hr]
      · iapply (words_cons_iff a v vs).2; iframe Hp Hr
      imodintro; iframe Hv Hvs
omit LY J in
omit HG in
theorem fnReg_nil {c : Addr} : fnReg c [] ⊢ ⌜c = 0⌝ := by rw [fnReg]
omit LY J in
omit HG in
theorem fnReg_ne {c : Addr} {g : Addr} {fs : List Addr} : fnReg c (g :: fs) ⊢ ⌜c ≠ 0⌝ := by
  rw [fnReg]; iintro ⟨%c', %h, -⟩; ipureintro; exact h.1

end SafeJIT.Sep
