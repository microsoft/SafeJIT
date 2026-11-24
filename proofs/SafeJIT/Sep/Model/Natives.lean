import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.SetElem
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Natives`, shared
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
/-- Argument `i` of a native. -/
theorem args_elem {dq : DFrac} {p : Perm} (vs : List (BitVec 64)) (i : Nat) (a : Addr) (h : i < vs.length) :
    bytesQ a dq p (wordsBytes vs) ⊢ ptsN (a + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] ∗
      (ptsN (a + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] -∗ bytesQ a dq p (wordsBytes vs)) := by
  have e := arr_elem (dq := dq) (p := p) vs [] i a h
  simp only [List.append_nil] at e
  exact e
omit J in
theorem num_valOk {v : BitVec 64} (h : IsNum v) : ⊢ valOk v := by
  unfold valOk; ileft; ipureintro; exact h
omit J in
theorem int_valOk {v : BitVec 64} (h : v >>> 48 = 0xFFF9#64) : ⊢ valOk v := by
  unfold valOk; ileft; ipureintro; exact Or.inr h
omit LY J in
omit G HG in
theorem mkInt_tag (n : BitVec 32) : (BitVec.setWidth 64 n ||| 18446744073709551609#64 <<< 48#6) >>> 48 = 0xFFF9#64 := by
  bv_decide
omit LY J in
omit G HG in
theorem mkInt_tag0 (n : BitVec 32) :
    (BitVec.setWidth 64 n ||| (0 + 18446744073709551609#64) <<< 48#6) >>> 48 = 0xFFF9#64 := by
  bv_decide
omit LY J in
/-- `nat_push`'s stack: its 2-word frame above `rt_set_elem`'s. -/
def pushW (nj : Nat) : Nat := seW nj + 2
omit LY J in
/-- `nat_floor`'s and `nat_sqrt`'s stack: a 2-word frame above `to_number`'s. -/
def flW (nj : Nat) : Nat := tnW nj + 2
omit LY J in
theorem objTag_or0 (p : BitVec 64) : p ||| (0 + 18446744073709551615#64) <<< 50#6 = objTag ||| p := by
  simp only [objTag]; bv_decide
omit LY J in
/-- `nat_clock`'s stack: its 4-word frame. -/
def clkW : Nat := 4
omit LY J in
/-- `nat_print`'s stack: its 6-word frame above `to_string`'s. -/
def prW (nj : Nat) : Nat := tsW nj + 6
omit LY J in
omit G in
theorem addiw_succ {i : Nat} (h : i + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i + 1#64)) = BitVec.ofNat 64 (i + 1) := by
  have key : ∀ w : BitVec 64, w < 2147483647#64 →
      BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (w + 1#64)) = w + 1#64 := by
    intro w; bv_decide
  rw [key _ (by rw [BitVec.lt_def]; simp; omega)]; bv_omega
omit LY J in
/-- A stack frame large enough for every native. -/
def natW (nj : Nat) : Nat := pushW nj + flW nj + prW nj + clkW

end SafeJIT.Sep
