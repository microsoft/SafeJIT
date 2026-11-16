import SafeJIT.Holds
import SafeJIT.Proc.Mem
import SafeJIT.Proc.MemFacts
import SafeJIT.Proc.Syscall
import SafeJIT.Sep.Bytecode
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Ghost
import SafeJIT.Sep.Kind
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.PtsN
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.String`, shared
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
omit G in
theorem setWidth_byte_inj' {b c : BitVec 8} (h : b.setWidth 64 = c.setWidth 64) : b = c := by
  bv_decide
omit LY J in
omit G in
theorem cstr_getD_lt {s : List Byte} {i : Nat} (h0 : 0 ∉ s) (hi : i < s.length) :
    (s ++ [0]).getD i 0 ≠ 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  exact fun h => h0 (h ▸ List.getElem_mem hi)
omit LY J in
omit G in
theorem cstr_getD_len (s : List Byte) : (s ++ [0]).getD s.length 0 = 0 := by
  simp [List.getD_eq_getElem?_getD]
omit LY J in
omit G in
/-- A NUL inside `s ++ [0]` is the terminator. -/
theorem cstr_getD_zero {s : List Byte} {i : Nat} (h0 : 0 ∉ s) (hi : i ≤ s.length)
    (hz : (s ++ [0]).getD i 0 = 0) : i = s.length := by
  rcases Nat.lt_or_eq_of_le hi with h | h
  · exact absurd hz (cstr_getD_lt h0 h)
  · exact h
omit LY J in
/-- `strncmp`'s result: `0` only if the strings agree on their first `n` bytes. -/
abbrev NcmpRes (n : Nat) (sa sb : List Byte) (r : BitVec 64) : Prop :=
  r = 0 → min n sa.length = min n sb.length
omit LY J in
abbrev mvRegs : List Nat := [12, 13, 14, 15]
omit LY J in
omit G in
@[simp] theorem extract_setWidth_byte (b : Byte) : BitVec.extractLsb' 0 8 (BitVec.setWidth 64 b) = b := by
  bv_decide

end SafeJIT.Sep
