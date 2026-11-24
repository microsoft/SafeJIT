import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Stdio
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.Bignum`, shared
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
/-- A well-formed `bn` at `a`. -/
abbrev bnAt (a : Addr) : IP :=
  iprop(⌜a.toNat % 4 = 0 ∧ a.toNat + 516 < 2 ^ 64⌝ ∗
    (∃ ds : List Byte, ⌜ds.length = 512⌝ ∗ bytesAt a rwPerm ds) ∗
    ∃ k : BitVec (8 * 4), ⌜k.toNat ≤ 128⌝ ∗ ptsN (a + 512) (.own 1) rwPerm 4 k)
omit LY J in
theorem cnt_pack {a : Addr} {k : BitVec (8 * 4)} (h : k.toNat ≤ 128) :
    ptsN a (.own 1) rwPerm 4 k ⊢ ∃ k : BitVec (8 * 4), ⌜k.toNat ≤ 128⌝ ∗ ptsN a (.own 1) rwPerm 4 k := by
  iintro H; iexists k; isplitr; · ipureintro; exact h
  iexact H
omit LY J in
omit G in
theorem sext32_le128 {k : BitVec 32} (h : k.toNat ≤ 128) :
    BitVec.signExtend 64 k = BitVec.ofNat 64 k.toNat := by
  have : k ≤ 128#32 := by rw [BitVec.le_def]; simpa using h
  have e : BitVec.ofNat 64 k.toNat = k.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]; bv_decide
omit LY J in
omit G in
theorem slt_ofNat {c p : Nat} (hc : c < 2 ^ 63) (h : p ≤ 1000) :
    BitVec.slt (BitVec.ofNat 64 c) (BitVec.ofNat 64 p) = decide (c < p) := by
  simp only [BitVec.slt, BitVec.toInt, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases h0 : c < p <;> simp [h0] <;> omega

end SafeJIT.Sep
