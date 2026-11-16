import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.UnOp
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.GetElem`, shared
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
/-- `rt_get_elem`'s stack: its 2-word frame above `to_number`'s. -/
def geW (nj : Nat) : Nat := tnW nj + 2
omit LY J in
/-- `"TypeError: Cannot read properties of "` -/
def geErrPre : List Byte := sb "TypeError: Cannot read properties of "
omit LY J in
/-- `" (reading '"` -/
def geErrMid : List Byte := sb " (reading '"
omit LY J in
/-- `"')"` -/
def geErrPost : List Byte := sb "')"
omit LY J in
/-- The format string after its first `%s`. -/
def geErrT : List Byte := geErrMid ++ 37 :: 115 :: geErrPost
omit LY J in
/-- The format string at `4000ec98`. -/
def geErrF : List Byte := geErrPre ++ 37 :: 115 :: geErrT
omit LY J in
omit G HG in
/-- The C string at the start of a NUL-terminated byte list. -/
theorem cstr_prefix : ∀ cs : List Byte, ∃ s t : List Byte, 0 ∉ s ∧ s.length ≤ cs.length ∧
    cs ++ [0] = (s ++ [0]) ++ t
  | [] => ⟨[], [], by simp, by simp, by simp⟩
  | c :: cs => by
    by_cases hc : c = 0
    · exact ⟨[], cs ++ [0], by simp, by simp, by simp [hc]⟩
    · obtain ⟨s, t, h0, hl, he⟩ := cstr_prefix cs
      refine ⟨c :: s, t, ?_, by simp; omega, by rw [List.cons_append, he]; simp⟩
      simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hc, h0⟩

end SafeJIT.Sep
