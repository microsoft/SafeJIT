import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompTok
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompIdent`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
/-- The keywords, in the order of the table `keywords` at `4000f760`. -/
def kwS : List (List Byte) := ["var", "let", "const", "function", "return", "if", "else", "while",
  "for", "break", "continue", "true", "false", "null", "undefined"].map cMsg
omit LY J in
def kw (i : Nat) : List Byte := kwS.getD i []
omit LY J in
omit G HG in
theorem ei_sx {n : Nat} (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h1 : BitVec.ofNat 32 n < 0x80000000#32 := by bv_omega
  have h2 : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [← h2]
  generalize BitVec.ofNat 32 n = w at *
  bv_decide
omit LY J in
omit G HG in
theorem ei_sx1 {m : Nat} (h : m < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m)) = BitVec.ofNat 64 m := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m by
    apply BitVec.eq_of_toNat_eq; simp <;> omega, ei_sx h]
omit LY J in
omit G HG in
theorem ei_lo32 (a b : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.setWidth 64 a ||| BitVec.setWidth 64 b <<< 32#6) = a := by
  bv_decide
omit LY J in
omit HG in
/-- A token's text, as part of the (read-only) source. -/
theorem cstr_sub {a : Addr} {p : Perm} {s : List Byte} (o n : Nat) (h : o + n ≤ s.length) :
    cstrQ a .discard p s ⊢ bytesQ (a + BitVec.ofNat 64 o) .discard p ((s.drop o).take n) := by
  refine (cstr_dropQ o (by omega)).trans ?_
  unfold cstrQ; iintro ⟨-, H⟩
  ihave ⟨H, -⟩ := (bytesQ_split (s.drop o ++ [0]) n _).1 $$ H
  rw [List.take_append_of_le_length (by simp; omega)]; iexact H

end SafeJIT.Sep
