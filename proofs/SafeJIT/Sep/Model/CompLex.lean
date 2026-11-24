import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompState
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Main
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompLex`, shared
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
/-- A token: its `kind`, its text `src[off, off + len)`, `line`, `num`, and for string literals the
decoded bytes `sb` (NUL-terminated, kept forever) at `str`. -/
structure Tok where
  kind : BitVec 32
  off : Nat
  len : Nat
  line : BitVec 32
  num : BitVec 64
  str : Addr
  sb : List Byte
omit LY J in
/-- The `Token` (six words) at `a`, over the source `bs` at `src`. -/
def tokAt (a src : Addr) (bs : List Byte) (t : Tok) : IP :=
  iprop(⌜t.off + t.len ≤ bs.length ∧ t.sb.length ≤ bs.length⌝ ∗
    ptsN a (.own 1) rwPerm 8 (t.kind.setWidth 64) ∗
    ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
    ptsN (a + 16#64) (.own 1) rwPerm 8
      ((BitVec.ofNat 32 t.len).setWidth 64 ||| t.line.setWidth 64 <<< 32#6) ∗
    ptsN (a + 24#64) (.own 1) rwPerm 8 t.num ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 t.str ∗
    ptsN (a + 40#64) (.own 1) rwPerm 8 ((BitVec.ofNat 32 t.sb.length).setWidth 64) ∗
    (⌜t.kind ≠ 2#32⌝ ∨ □ bytesQ t.str .discard rwPerm (t.sb ++ [0])))
omit LY J in
/-- The lexer at `l`: its position `p = src + o` and `line`. -/
def lxAt (l src : Addr) (bs : List Byte) (o : Nat) (ln : BitVec 32) : IP :=
  iprop(⌜o ≤ bs.length⌝ ∗ ptsN (l + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 o) ∗
    ptsN (l + 24#64) (.own 1) rwPerm 4 ln)
omit LY J in
theorem tokAt_eq {a src : Addr} {bs : List Byte} {t : Tok} : tokAt a src bs t ⊣⊢
    ⌜t.off + t.len ≤ bs.length ∧ t.sb.length ≤ bs.length⌝ ∗
    ptsN a (.own 1) rwPerm 8 (t.kind.setWidth 64) ∗
    ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
    ptsN (a + 16#64) (.own 1) rwPerm 8
      ((BitVec.ofNat 32 t.len).setWidth 64 ||| t.line.setWidth 64 <<< 32#6) ∗
    ptsN (a + 24#64) (.own 1) rwPerm 8 t.num ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 t.str ∗
    ptsN (a + 40#64) (.own 1) rwPerm 8 ((BitVec.ofNat 32 t.sb.length).setWidth 64) ∗
    (⌜t.kind ≠ 2#32⌝ ∨ □ bytesQ t.str .discard rwPerm (t.sb ++ [0])) := .rfl
omit LY J in
theorem lxAt_eq {l src : Addr} {bs : List Byte} {o : Nat} {ln : BitVec 32} : lxAt l src bs o ln ⊣⊢
    ⌜o ≤ bs.length⌝ ∗ ptsN (l + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 o) ∗
      ptsN (l + 24#64) (.own 1) rwPerm 4 ln := .rfl
omit LY J in
/-- A zeroed token. -/
abbrev tokZ (a : Addr) : IP :=
  iprop(ptsN a (.own 1) rwPerm 8 0#64 ∗ ptsN (a + 8#64) (.own 1) rwPerm 8 0#64 ∗
    ptsN (a + 16#64) (.own 1) rwPerm 8 0#64 ∗ ptsN (a + 24#64) (.own 1) rwPerm 8 0#64 ∗
    ptsN (a + 32#64) (.own 1) rwPerm 8 0#64 ∗ ptsN (a + 40#64) (.own 1) rwPerm 8 0#64)
omit LY J in
omit G HG in
theorem lb_lt {bs : List Byte} {j : Nat} (hj : j ≤ bs.length) (h : (bs ++ [0]).getD j 0 ≠ 0) :
    j < bs.length := by
  rcases Nat.lt_or_eq_of_le hj with h' | h'
  · exact h'
  · subst h'; exact absurd (cstr_getD_len bs) h

end SafeJIT.Sep
