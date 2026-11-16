import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompStmtD
import SafeJIT.Sep.Model.CompStmtE
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompStmtF`, shared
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
theorem tokAt_tokW {a src : Addr} {bs : List Byte} {t : Tok} : tokAt a src bs t ⊢ tokW a := by
  iintro H
  ihave ⟨%ht, A0, A1, A2, A3, A4, A5, -⟩ := tokAt_eq.1 $$ H
  iexists _, _, _, _, _, _; iframe
omit LY J in
theorem cTk_own {c src : Addr} {bs : List Byte} : cTk c src bs ⊢
    (∃ a : BitVec 64, ptsN (c + 8#64) (.own 1) rwPerm 8 a) ∗
    (∃ a : BitVec 32, ptsN (c + 24#64) (.own 1) rwPerm 4 a) ∗ tokW (c + 32#64) ∗ tokW (c + 80#64) := by
  iintro H
  ihave ⟨%o, %ln, %t1, %t2, HL, T1, T2⟩ := cTk_eq.1 $$ H
  ihave ⟨%h, L8, L24⟩ := lxAt_eq.1 $$ HL
  isplitl [L8]; · iexists _; iexact L8
  isplitl [L24]; · iexists _; iexact L24
  isplitl [T1]; · iapply tokAt_tokW $$ T1
  iapply tokAt_tokW $$ T2
omit LY J in
omit G HG in
theorem sext_lo32F (a : BitVec 32) : (a.signExtend 64).extractLsb' 0 32 = a := by bv_decide

end SafeJIT.Sep
