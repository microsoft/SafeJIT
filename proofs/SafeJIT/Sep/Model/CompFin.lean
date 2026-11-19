import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompStmtF
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompFin`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
omit LY J in
/-- The fields of a fresh, zeroed `Function` at `p` named `nm`, with `np` parameters. -/
def fnFresh (p nm : Addr) (np : Nat) : IP := iprop(
  ⌜p.toNat % 16 = 0 ∧ 16 ≤ p.toNat⌝ ∗
  (∃ w : BitVec 32, ptsN p (.own 1) rwPerm 4 w) ∗
  (∃ (pn : Perm) (sn : List Byte), ⌜pn.r = true ∧ nm ≠ 0 ∧ sn.length < 2 ^ 32⌝ ∗
    ptsN (p + 8#64) (.own 1) rwPerm 8 nm ∗ □ cstrQ nm .discard pn sn) ∗
  ptsN (p + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 np) ∗
  (∃ w : BitVec 32, ptsN (p + 20#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (p + 24#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (p + 32#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 40#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (p + 48#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 56#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (p + 64#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 64, ptsN (p + 72#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 64, ptsN (p + 80#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 88#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (p + 92#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (p + 96#64) (.own 1) rwPerm 4 w) ∗
  ptsN (p + 104#64) (.own 1) rwPerm 8 0#64 ∗
  (∃ w : BitVec 8, ptsN (p + 112#64) (.own 1) rwPerm 1 w) ∗
  (∃ w : BitVec 64, ptsN (p + 120#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (p + 128#64) (.own 1) rwPerm 4 w))
omit LY J in
/-- The `FnState` fields that `finish_function` hands back (their contents no longer matter). -/
def fsShell (s : Addr) : IP := iprop(
  (∃ w : BitVec 64, ptsN (s + 16#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 28#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (s + 32#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 64, ptsN (s + 40#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (s + 48#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 52#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 8, ptsN (s + 56#64) (.own 1) rwPerm 1 w) ∗
  (∃ w : BitVec 64, ptsN (s + 64#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (s + 72#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 76#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24680#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24684#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24688#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 64, ptsN (s + 24696#64) (.own 1) rwPerm 8 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24704#64) (.own 1) rwPerm 4 w) ∗
  (∃ w : BitVec 32, ptsN (s + 24708#64) (.own 1) rwPerm 4 w))
omit LY J in
omit G HG in
theorem lo32_sext_inc (a : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (a.signExtend 64 + 1#64))) =
      a + 1#32 := by bv_decide
omit LY J in
/-- The native stack (in words) `finish_function` needs: its frame and `disasm_function`'s
(`dfW 0`, which covers `emit_const`'s). -/
def ffW : Nat := 32240

end SafeJIT.Sep
