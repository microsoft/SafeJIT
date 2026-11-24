import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompLex
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.LexTbl
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompLexP`, shared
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
theorem lx_s6 (s : Addr) : slots (s - 96) 6 ⊢
    slots (s - 96) 3 ∗ (∃ w, sv (s - 72) w) ∗ (∃ w, sv (s - 64) w) ∗ ∃ w, sv (s - 56) w := by
  iintro H
  ihave ⟨H3, H⟩ := (slots_split (a := s - 96) (b := s - 72) 3 3 (by bv_omega)).1 $$ H
  ihave ⟨A, H⟩ := slots_succ.1 $$ H
  ihave ⟨B, H⟩ := slots_succ.1 $$ H
  ihave ⟨C, -⟩ := slots_succ.1 $$ H
  rw [show s - 72 + 8 = s - 64 by bv_omega, show s - 64 + 8 = s - 56 by bv_omega]
  iframe
omit LY J in
omit HG in
theorem cstr_dropQ {a : Addr} {p : Perm} {s : List Byte} (k : Nat) (hk : k ≤ s.length) :
    cstrQ a .discard p s ⊢ cstrQ (a + BitVec.ofNat 64 k) .discard p (s.drop k) := by
  unfold cstrQ; iintro ⟨%h0, H⟩; isplitr
  · ipureintro; exact fun h => h0 (List.mem_of_mem_drop h)
  ihave ⟨-, H⟩ := (bytesQ_split (s ++ [0]) k a).1 $$ H
  rw [List.drop_append_of_le_length hk, Nat.min_eq_left (by simp; omega)]; iexact H

end SafeJIT.Sep
