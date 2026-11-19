import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompTokIs
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompPatch`, shared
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
/-- The bytes of a list of `int`s. -/
def intsBytes (ps : List (BitVec 32)) : List Byte := ps.flatMap (bytesOf 4)
omit LY J in
omit G HG in
theorem intsBytes_length (ps : List (BitVec 32)) : (intsBytes ps).length = 4 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [intsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at ih ⊢; rw [ih]
    simp; omega
omit LY J in
/-- A patch list `int *v, n, cap` at `a` (`v` at `a`, `n` at `a + 8`, `cap` at `a + 12`). -/
def plAt (a : Addr) (ps : List (BitVec 32)) : IP :=
  iprop(∃ (p : Addr) (cap : Nat), ⌜ps.length ≤ cap ∧ cap < 2 ^ 30⌝ ∗
    ptsN a (.own 1) rwPerm 8 p ∗ ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ps.length) ∗
    ptsN (a + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf p (4 * cap) (intsBytes ps))

end SafeJIT.Sep
