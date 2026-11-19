import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Snprintf
import SafeJIT.Sep.Model.Value
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.ToStr`, shared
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
/-- The stack words `to_string` needs at join depth `nj`. -/
def tsW (nj : Nat) : Nat := 202 + 32 * (1000 - nj)
omit LY J in
omit G HG in
theorem tsW_ge (nj : Nat) : 202 ≤ tsW nj := by unfold tsW; omega
omit LY J in
omit HG in
/-- Take one word out of `slots`, with a wand to put it back. -/
theorem slot_at {a b : Addr} (i k : Nat) (hi : i < k) (hb : b = a + BitVec.ofNat 64 (8 * i)) :
    slots a k ⊢ word8 b ∗ (word8 b -∗ slots a k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = i + (j + 1) := ⟨k - i - 1, by omega⟩
  iintro H
  ihave ⟨H1, H2⟩ := (slots_split (a := a) (b := b) i (j + 1) hb).1 $$ H
  ihave ⟨Hw, H2⟩ := slots_succ.1 $$ H2
  iframe Hw
  iintro Hw
  iapply (slots_split (a := a) (b := b) i (j + 1) hb).2
  iframe H1
  iapply slots_succ.2
  iframe
omit LY J in
omit G HG in
theorem nul_split : ∀ (ws : List Byte), (∃ i, i < ws.length ∧ ws.getD i 0 = 0) →
    ∃ s r, 0 ∉ s ∧ ws = s ++ 0 :: r
  | [], ⟨i, hi, _⟩ => absurd hi (by simp)
  | b :: ws, ⟨i, hi, h⟩ => by
    by_cases hb : b = 0
    · exact ⟨[], ws, by simp, by simp [hb]⟩
    · cases i with
      | zero => simp at h; exact absurd h hb
      | succ i =>
        obtain ⟨s, r, h0, rfl⟩ := nul_split ws ⟨i, by simpa using hi, by simpa using h⟩
        exact ⟨b :: s, r, by simp only [List.mem_cons, not_or]; exact ⟨fun e => hb e.symm, h0⟩, rfl⟩
omit LY J in
omit G HG in
theorem fmt_d (a : List (BitVec 64)) (h : 1 ≤ a.length) : ∃ mr, FmtS [37, 100] a [] mr ∧ mr ≤ 64 := by
  have hd := FmtS.dir [100] a [] [] 26 0 ?_ (FmtS.nil _)
  · exact ⟨_, hd, by decide⟩
  · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
      Dir.nargs, intMax, h]
omit LY J in
/-- The rest of `"function %s() { [bytecode] }"` after `%s(`. -/
def fnQ : List Byte := [41, 32, 123, 32, 91, 98, 121, 116, 101, 99, 111, 100, 101, 93, 32, 125]
omit LY J in
/-- The rest of `"function %s() { [native code] }"` after `%s(`. -/
def natQ : List Byte := [41, 32, 123, 32, 91, 110, 97, 116, 105, 118, 101, 32, 99, 111, 100, 101, 93, 32, 125]

end SafeJIT.Sep
