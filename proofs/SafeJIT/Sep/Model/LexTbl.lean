import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.BinopT
import SafeJIT.Sep.Model.CompState
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Main
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.LexTbl`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

omit LY J in
/-- `"unexpected character '"`, `%c`, `"'"`. -/
def ucA : List Byte := cMsg "unexpected character '"
omit LY J in
theorem uc_fmt (args : List (BitVec 64)) (h : 1 ≤ args.length) :
    ∃ mr, FmtS (ucA ++ 37 :: [99, 39]) args [] mr ∧ mr < 2 ^ 64 := by
  obtain ⟨a, args, rfl⟩ : ∃ a r, args = a :: r := by
    cases args with
    | nil => simp at h
    | cons a r => exact ⟨a, r, rfl⟩
  exact ⟨_, FmtS.lits ucA (by decide) (FmtS.dC (r := [39]) rfl (FmtS.lit _ _ _ _ _ (by decide) (FmtS.nil _))),
    by simp [ucA, cMsg]⟩

end SafeJIT.Sep
