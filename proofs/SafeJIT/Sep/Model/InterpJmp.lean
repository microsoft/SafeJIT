import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.InterpCall
import SafeJIT.Sep.Model.InterpUn
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.InterpJmp`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit J in
/-- `fn->nlocals`. -/
theorem fn_nl {p : Addr} {fi : FnInfo} :
    objAt p (.fn fi) ⊢ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold objAt objRo objRest fnRo
  iintro ⟨-, -, -, -, ⟨-, -, H, -⟩, -⟩
  iexact H
omit LY J in
omit G HG in
theorem bytesOf_84 (w : BitVec (8 * 8)) :
    bytesOf 8 w = bytesOf 4 (w.extractLsb' 0 32) ++ bytesOf 4 (w.extractLsb' 32 32) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq]
  revert w; simp only [Nat.reduceMul]; intro w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> bv_decide
omit LY J in
omit HG in
/-- An 8-byte cell as its two 4-byte halves. -/
theorem ptsN_84 {a : Addr} {w : BitVec (8 * 8)} :
    ptsN a (.own 1) rwPerm 8 w ⊢ ptsN a (.own 1) rwPerm 4 (w.extractLsb' 0 32) ∗
      ptsN (a + 4) (.own 1) rwPerm 4 (w.extractLsb' 32 32) := by
  iintro H
  rw [ptsN_eq_bytes, bytesOf_84]
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ a).1 $$ H
  rw [ptsN_eq_bytes, ptsN_eq_bytes]
  iframe H1
  iapply bytesQ_mv (by simp only [bytesOf_length]; rfl) $$ H2
omit LY in
theorem jitOk_code {p : Addr} {fi : FnInfo} {j : Addr} (hj : j ≠ 0) : jitOk p fi j ⊢ jitCode p fi j := by
  unfold jitOk; iintro (%h | H)
  · exact absurd h hj
  · iexact H
section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit LY J in
omit G HG in
theorem sext32_small {u : Nat} (h : u < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 u) = BitVec.ofNat 64 u := by
  have : BitVec.ofNat 32 u < 2147483648#32 := by
    rw [BitVec.lt_def]; simp; omega
  have key : ∀ v : BitVec 32, v < 2147483648#32 → BitVec.signExtend 64 v = BitVec.setWidth 64 v := by
    intro v; bv_decide
  rw [key _ this]; apply BitVec.eq_of_toNat_eq; simp; omega
end

section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit LY J in
omit HG in
theorem ptsN_84' {a : Addr} {w : BitVec (8 * 8)} {u v : BitVec 32} (h1 : w.extractLsb' 0 32 = u)
    (h2 : w.extractLsb' 32 32 = v) :
    ptsN a (.own 1) rwPerm 8 w ⊢ ptsN a (.own 1) rwPerm 4 u ∗ ptsN (a + 4) (.own 1) rwPerm 4 v :=
  h1 ▸ h2 ▸ ptsN_84
end

section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit LY J in
omit G HG in
theorem osr_addr (X : BitVec 64) {k K : Nat} (h : 8 * K = 8 * k + 160) (hX : 8 * K ≤ X.toNat) :
    X - BitVec.ofNat 64 (8 * K) = X - 160 - BitVec.ofNat 64 (8 * k) := by bv_omega
end


end SafeJIT.Sep
