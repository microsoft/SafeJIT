/-
Accesses to `ptsN` cells of any width in `xstep`'s side conditions (`pside`).
-/
import SafeJIT.X86.Sep.Lemmas

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

theorem leBytes_bytesOf : ∀ (n : Nat) (w : BitVec (8 * n)),
    leBytes n (fun j => (bytesOf n w).getD j 0) = w
  | 0, w => by apply BitVec.eq_of_toNat_eq; simp [leBytes]; omega
  | n + 1, w => by
    simp only [leBytes, bytesOf, List.getD_cons_succ, List.getD_cons_zero]
    rw [leBytes_bytesOf n]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h : i < 8
    · simp [h]
    · simp [h]; rw [show 8 + (i - 8) = i by omega]; simp; omega

/-- A word held at `a` loads. -/
theorem Holds.loadW {μ : Mem} {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)}
    (h : Holds μ a p (bytesOf n w)) (hw : a.toNat + (bytesOf n w).length < 2 ^ 64) :
    μ.load a n = some w := by
  have := h.load hw (n := n) (off := 0) (by simp)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add] at this
  exact this.trans (congrArg some (leBytes_bytesOf n w))

set_option hygiene false in
/-- The side conditions of a whole-word access to owned bytes `bytesOf n w`. -/
macro "pside" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp)).canonical)
  | (simpa using hdat.readable hfit rfl (off := 0) (by simp))
  | (simpa using hdat.writable hfit rfl (off := 0) (by simp))
  | exact writes_store _
  | exact hdat.loadW hfit
  | exact hdat.store (by simp) (by decide) _)

end SafeJIT.X86.Sep
