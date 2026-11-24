/-
Shared lemmas of the natives' proofs (`nativeFns_spec`, `SafeJIT.X86.Sep.Intf.Natives`): the
frame split of `natWx` and the first arguments.
-/
import SafeJIT.X86.Sep.Intf.Natives
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.X86.Sep.Intf.Math
import SafeJIT.X86.Sep.LeafPtsN
import SafeJIT.X86.Sep.JsError
import SafeJIT.X86.Bridges
import SafeJIT.Sep.Model.BinopF
import SafeJIT.Sep.Model.Natives

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

open Lean Elab Tactic in
/-- Run `t` unless the goal is an Iris entailment (the continuation of `xstep`). -/
elab "nat_noniris " t:tactic : tactic => do
  let g ← getMainGoal
  if (← instantiateMVars (← g.getType)).consumeMData.isAppOfArity ``Iris.ProofMode.Entails' 4 then
    pure ()
  else evalTactic t

theorem nat_slot {a : Addr} {w : BitVec 64} : bytesAt a rwPerm (qword w) ⊢ slots a 1 := by
  iintro H
  rw [← bytesOf_qword]
  ihave H := ptsN_of_bytes $$ H
  iapply slots_of_ptsN $$ H

/-- Split a native's frame into the rest, a callee's block of `w` words below `b` and the
`d` words just below the return address (`b = sp - 8 d`). -/
theorem nat_split {sp b : Addr} {N : Nat} (w d : Nat) (hb : b = sp - BitVec.ofNat 64 (8 * d))
    (h : w + d ≤ N) :
    slots (sp - BitVec.ofNat 64 (8 * N)) N ⊣⊢ slots (sp - BitVec.ofNat 64 (8 * N)) (N - w - d) ∗
      slots (b - BitVec.ofNat 64 (8 * w)) w ∗ slots b d := by
  subst hb
  have e : N = (N - w - d) + w + d := by omega
  have h1 := slots_split (a := sp - BitVec.ofNat 64 (8 * N)) (b := sp - BitVec.ofNat 64 (8 * d))
    ((N - w - d) + w) d (by bv_omega)
  have h2 := slots_split (a := sp - BitVec.ofNat 64 (8 * N))
    (b := sp - BitVec.ofNat 64 (8 * d) - BitVec.ofNat 64 (8 * w)) (N - w - d) w (by bv_omega)
  rw [← e] at h1
  exact h1.trans ((sep_congr_left h2).trans sep_assoc)

/-- Split off the `d` words just below the return address (`b = sp - 8 d`). -/
theorem nat_top {sp b : Addr} {N : Nat} (d : Nat) (hb : b = sp - BitVec.ofNat 64 (8 * d))
    (h : d ≤ N) :
    slots (sp - BitVec.ofNat 64 (8 * N)) N ⊣⊢ slots (sp - BitVec.ofNat 64 (8 * N)) (N - d) ∗
      slots b d := by
  subst hb
  have h1 := slots_split (a := sp - BitVec.ofNat 64 (8 * N)) (b := sp - BitVec.ofNat 64 (8 * d))
    (N - d) d (by bv_omega)
  rwa [Nat.sub_add_cancel h] at h1

omit G in
theorem nat_bytesOf_16 (w : BitVec 128) :
    bytesOf 16 w = bytesOf 8 (w.extractLsb' 0 64) ++ bytesOf 8 (w.extractLsb' 64 64) := by
  simp only [bytesOf, Nat.reduceMul, List.cons_append, List.nil_append, List.cons.injEq]
  and_intros <;> first | trivial | bv_decide

/-- A 16-byte buffer is two 8-byte words. -/
theorem nat_ptsN_16 {a : Addr} {dq : DFrac} {p : Perm} (w : BitVec (8 * 16)) :
    ptsN a dq p 16 w ⊣⊢ ptsN a dq p 8 (w.extractLsb' 0 64) ∗ ptsN (a + 8) dq p 8 (w.extractLsb' 64 64) := by
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes]
  rw [nat_bytesOf_16 w]
  exact (bytesQ_append _ _ _).trans (by simp only [bytesOf_length]; exact .rfl)

theorem nat_ptsN_8_8 {a : Addr} {dq : DFrac} {p : Perm} (w0 w1 : BitVec 64) :
    ptsN a dq p 8 w0 ∗ ptsN (a + 8) dq p 8 w1 ⊢ ptsN a dq p 16 (w1 ++ w0) := by
  refine .trans ?_ (nat_ptsN_16 (w1 ++ w0)).2
  rw [show (w1 ++ w0).extractLsb' 0 64 = w0 by bv_decide,
    show (w1 ++ w0).extractLsb' 64 64 = w1 by bv_decide]

section heap
variable [HG : HeapGS] [J : SafeJIT.Sep.JitModel]

/-- The OS state and `errno` of the runtime's world (for `clock_gettime`). -/
theorem nat_world_os : rtWorld ⊢ ∃ os, osIs os ∗ errno ∗ (osIs os -∗ errno -∗ rtWorld) := by
  unfold rtWorld
  iintro ⟨%os, Hos, HS, He, HR⟩
  iexists os; iframe Hos He
  iintro Hos He
  iexists os; iframe

theorem nat_undef : ⊢ valOk 0xfffa000000000003#64 := by
  unfold valOk
  iright; ileft; ipureintro; unfold IsSpecial ptrMask; constructor <;> decide

/-- The first argument of a native. -/
theorem nat_arg0 {dq : DFrac} {p : Perm} (vs : List (BitVec 64)) (a : Addr) (h : 0 < vs.length) :
    □ ([∗list] v ∈ vs, valOk v) ∗ bytesQ a dq p (wordsBytes vs) ⊢
      □ valOk vs[0] ∗ ptsN a dq p 8 vs[0] ∗ (ptsN a dq p 8 vs[0] -∗ bytesQ a dq p (wordsBytes vs)) := by
  iintro ⟨#Hvs, Hb⟩
  have e := args_elem (dq := dq) (p := p) vs 0 a h
  simp only [Nat.mul_zero, BitVec.add_zero] at e
  ihave ⟨Hp, Hcl⟩ := e $$ Hb
  ihave #Hv := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem h)) $$ Hvs
  isplitr
  · iexact Hv
  iframe Hp; iexact Hcl

/-- The second argument of a native. -/
theorem nat_arg1 {dq : DFrac} {p : Perm} (vs : List (BitVec 64)) (a : Addr) (h : 1 < vs.length) :
    □ ([∗list] v ∈ vs, valOk v) ∗ bytesQ a dq p (wordsBytes vs) ⊢
      □ valOk vs[1] ∗ ptsN (a + 8) dq p 8 vs[1] ∗
        (ptsN (a + 8) dq p 8 vs[1] -∗ bytesQ a dq p (wordsBytes vs)) := by
  iintro ⟨#Hvs, Hb⟩
  have e := args_elem (dq := dq) (p := p) vs 1 a h
  ihave ⟨Hp, Hcl⟩ := e $$ Hb
  ihave #Hv := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem h)) $$ Hvs
  isplitr
  · iexact Hv
  iframe Hp; iexact Hcl

end heap

end SafeJIT.X86.Sep
