import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompState
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompOps`, shared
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
/-- `op_pops(op)` as compiled. -/
def cPops (op : Nat) : Nat :=
  if 44 < op then 1
  else if op = 0 ∨ op = 4 ∨ op = 6 ∨ op = 33 ∨ op = 42 then 0
  else if op = 3 ∨ op = 39 ∨ op = 44 then 2
  else if op = 40 then 3
  else if 8 ≤ op ∧ op ≤ 26 then 2 else 1
omit LY J in
/-- `op_pushes(op)` as compiled. -/
def cPushes (op : Nat) : Nat :=
  if op = 1 ∨ op = 5 ∨ op = 7 ∨ op = 33 ∨ op = 34 ∨ op = 35 ∨ op = 37 then 0
  else if op = 2 then 2 else if op = 3 then 4 else 1
omit LY J in
theorem emAt_len {s : Addr} {e : Em} :
    emAt s e ⊢ ⌜e.len < 0x10000⌝ ∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) ∗
      (ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.len) -∗ emAt s e) := by
  unfold emAt bufAt Em.len
  iintro ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  isplitr
  · ipureintro; omega
  isplitl [Hlen]; · iexact Hlen
  iintro Hlen
  isplitr; · ipureintro; exact hb
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap; isplitr; · ipureintro; exact hinv
    iframe
  iframe
omit LY J in
omit G HG in
theorem cs_addw2 {L : Nat} (h1 : 2 ≤ L) (h2 : L < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 L) + 18446744073709551614#64)) = BitVec.ofNat 64 (L - 2) := by
  have e1 : ∀ v : BitVec 32, 2#32 ≤ v → v < 0x80000000#32 → BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 v + 18446744073709551614#64)) = BitVec.setWidth 64 (v - 2#32) := by
    intro v; bv_decide
  rw [e1 _ (by apply BitVec.le_def.2; simp; omega) (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
omit LY J in
omit HG in
/-- Overwrite one byte inside the contents of a growable buffer. -/
theorem gbuf_setB {p : Addr} {cap : Nat} {bs : List Byte} (i : Nat) (h : i < bs.length) (hc : bs.length ≤ cap) :
    gbuf p cap bs ⊢ ∃ w : BitVec (8 * 1),
      ⌜(p + BitVec.ofNat 64 i).toNat = p.toNat + i⌝ ∗
      ptsN (p + BitVec.ofNat 64 i) (.own 1) rwPerm 1 w ∗
      ∀ w' : Byte, ptsN (p + BitVec.ofNat 64 i) (.own 1) rwPerm 1 w' -∗ gbuf p cap (bs.set i w') := by
  iintro H
  ihave ⟨%w, %⟨h1, -, -⟩, Hw, K⟩ := gbuf_set i 1 (by omega) (by omega) hc $$ H
  iexists w
  isplitr
  · ipureintro; exact h1
  iframe Hw
  iintro %w' Hw'
  ihave HB := K $$ %w' Hw'
  rw [show bs.take i ++ bytesOf 1 w' ++ bs.drop (i + 1) = bs.set i w' by
    rw [List.set_eq_take_append_cons_drop, if_pos h]; simp [bytesOf]]
  iexact HB
omit LY J in
omit G HG in
theorem cs_b0 {L : Nat} (h : L < 2 ^ 16) :
    BitVec.extractLsb' 0 8 (BitVec.signExtend 64 (BitVec.ofNat 32 L)) = BitVec.ofNat 8 L := by
  have e1 : ∀ v : BitVec 32, BitVec.extractLsb' 0 8 (BitVec.signExtend 64 v) = BitVec.extractLsb' 0 8 v := by
    intro v; bv_decide
  rw [e1]; apply BitVec.eq_of_toNat_eq; simp; try omega
omit LY J in
omit G HG in
theorem cs_b1 {L : Nat} (h : L < 2 ^ 16) :
    BitVec.extractLsb' 0 8 (BitVec.signExtend 64
      ((BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 L))).sshiftRight 8)) =
      BitVec.ofNat 8 (L / 256) := by
  have e1 : ∀ v : BitVec 32, v < 0x10000#32 → BitVec.extractLsb' 0 8 (BitVec.signExtend 64
      ((BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v)).sshiftRight 8)) = BitVec.extractLsb' 8 8 v := by
    intro v; bv_decide
  rw [e1 _ (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega
omit LY J in
omit G HG in
theorem cs_zb0 (n : Nat) : BitVec.setWidth 8 (BitVec.ofNat 64 n &&& 255#64) = BitVec.ofNat 8 n := by
  have e1 : ∀ v : BitVec 64, BitVec.setWidth 8 (v &&& 255#64) = BitVec.setWidth 8 v := by intro v; bv_decide
  rw [e1]; apply BitVec.eq_of_toNat_eq; simp; try omega
omit LY J in
omit G HG in
theorem cs_zb1 (n : Nat) : BitVec.setWidth 8 (BitVec.signExtend 64
    ((BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n)).sshiftRight 8) &&& 255#64) = BitVec.ofNat 8 (n / 256) := by
  have e1 : ∀ v : BitVec 64, BitVec.setWidth 8 (BitVec.signExtend 64
      ((BitVec.extractLsb' 0 32 v).sshiftRight 8) &&& 255#64) = BitVec.extractLsb' 8 8 v := by intro v; bv_decide
  rw [e1]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow]; omega

end SafeJIT.Sep
