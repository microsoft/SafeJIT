import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompTok
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompTokIs`, shared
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
omit HG in
theorem ti_unframe (s : Addr) : slots (s - 32) 4 ⊢
    (∃ a, sv (s - 32) a) ∗ (∃ a, sv (s - 24) a) ∗ (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  simp only [slots]
  rw [show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  iintro ⟨H0, H1, H2, H3, -⟩
  iframe
omit LY J in
omit HG in
theorem ti_frame (s : Addr) (b c d e : BitVec 64) :
    sv (s - 32) b ∗ sv (s - 24) c ∗ sv (s - 16) d ∗ sv (s - 8) e ⊢ slots (s - 32) 4 := by
  simp only [slots]
  rw [show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  iintro ⟨H0, H1, H2, H3⟩
  isplitl [H0]; · iexists _; iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  iempintro

end SafeJIT.Sep
