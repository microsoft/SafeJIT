import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.InterpRun
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.InterpBin`, shared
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
section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit J in
/-- The operands on top of the VM stack are valid. -/
theorem vstk_ops {a : Addr} {vs : List (BitVec 64)} {va vb : BitVec 64} :
    vstk a (vs ++ [va, vb]) ⊢ vstk a (vs ++ [va, vb]) ∗ □ valOk va ∗ □ valOk vb := by
  rw [show vs ++ [va, vb] = vs ++ [va] ++ [vb] by simp]
  iintro H
  ihave ⟨H, Hb, #Hvb⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * (vs.length + 1))) (by simp) $$ H
  ihave ⟨H, Ha, #Hva⟩ := vstk_pop (a := a) (b := a + BitVec.ofNat 64 (8 * vs.length)) rfl $$ H
  isplitl [H Ha Hb]
  · iapply vstk_push (a := a) (b := a + BitVec.ofNat 64 (8 * (vs.length + 1))) (by simp)
    iframe Hb Hvb
    iapply vstk_push (a := a) rfl
    iframe; iexact Hva
  isplitr
  · imodintro; iexact Hva
  · imodintro; iexact Hvb
end

section
variable {x f : Nat → BitVec 64} {nj d m : Nat} {Φ : Byte → IP} {pm : Perm} {E : Addr}
  {ob : List Byte} {p : Addr} {fi : FnInfo} {a : Addr}
omit LY J in
omit G HG in
theorem pop2 {st : List (BitVec 64)} (h : 2 ≤ st.length) : ∃ s va vb, st = s ++ [va, vb] := by
  obtain ⟨s1, vb, rfl⟩ := pop1 (by omega : 1 ≤ st.length)
  obtain ⟨s, va, rfl⟩ := pop1 (by simp at h; omega : 1 ≤ s1.length)
  exact ⟨s, va, vb, by simp⟩
end


end SafeJIT.Sep
