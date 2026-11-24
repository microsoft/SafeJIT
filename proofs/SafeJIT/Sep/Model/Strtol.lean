import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Alloc
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.String
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Strtol`, shared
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
/-- The optional `char **end` out-pointer. -/
abbrev endOut (e : Addr) : IP := iprop(⌜e = 0⌝ ∨ (⌜e.toNat % 8 = 0⌝ ∗ word8 e))
omit LY J in
/-- `*end = s + k` for some `k ≤ n` (or no `end`). -/
abbrev endIn (e s : Addr) (n : Nat) : IP :=
  iprop(⌜e = 0⌝ ∨ (⌜e.toNat % 8 = 0⌝ ∗ ∃ k, ⌜k ≤ n⌝ ∗ ptsN e (.own 1) rwPerm 8 (s + BitVec.ofNat 64 k)))
omit LY J in
theorem ptsN_mv {a b : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w : BitVec (8 * n)} (h : a = b) :
    ptsN a dq p n w ⊢ ptsN b dq p n w := h ▸ .rfl
omit LY J in
/-- An 8-byte cell is two 4-byte cells. -/
theorem word8_split (a : Addr) : word8 a ⊣⊢ word4 a ∗ word4 (a + 4) := by
  constructor
  · iintro ⟨%w, H⟩
    rw [ptsN_eq_bytes]
    ihave ⟨H1, H2⟩ := (bytesQ_split (bytesOf 8 w) 4 a).1 $$ H
    obtain ⟨w1, h1⟩ := bytesOf_surj (n := 4) (bs := (bytesOf 8 w).take 4) (by simp)
    obtain ⟨w2, h2⟩ := bytesOf_surj (n := 4) (bs := (bytesOf 8 w).drop 4) (by simp)
    isplitl [H1]
    · iexists w1; rw [ptsN_eq_bytes, h1]; iexact H1
    · iexists w2; rw [ptsN_eq_bytes, h2]
      ihave H2 := bytesAt_mv (b := a + 4) (by simp only [bytesOf_length]; rfl) $$ H2
      iexact H2
  · iintro ⟨⟨%w1, H1⟩, ⟨%w2, H2⟩⟩
    obtain ⟨w, h⟩ := bytesOf_surj (n := 8) (bs := bytesOf 4 w1 ++ bytesOf 4 w2) (by simp)
    iexists w
    rw [ptsN_eq_bytes 8 a w, h]
    iapply (bytesQ_append _ _ a).2
    rw [ptsN_eq_bytes 4 (a + 4) w2]
    isplitl [H1]
    · rw [ptsN_eq_bytes 4 a w1]; iexact H1
    · ihave H2 := bytesAt_mv (b := a + BitVec.ofNat 64 (bytesOf 4 w1).length)
        (by simp only [bytesOf_length]; rfl) $$ H2
      iexact H2

end SafeJIT.Sep
