import SafeJIT.X86.Jit.Xh14Lemmas

/-! Tactics for the straight-line parts of `gen_ic_check`, `load_double` and `gen_binop`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

theorem x14_writes {μ : Mem} {a b : Addr} {n m : Nat} (w : BitVec (8 * n)) (h : a = b)
    (hm : m = n) : Writes b m μ (μ.store a n w) := by subst h hm; exact writes_store w

set_option hygiene false in
/-- Side goals of a memory access whose address equals the resource's up to `bv_omega`. -/
macro "xq" : tactic => `(tactic| first
  | (apply x14_canon huser (by simp); bv_omega)
  | (apply x14_readable hdat hfit rfl (by simp [bytesOf_qword, qword]); bv_omega)
  | (apply x14_writable hdat hfit rfl (by simp [bytesOf_qword, qword]); bv_omega)
  | (apply x14_load8 hdat hfit; bv_omega)
  | (apply x14_loadW hdat hfit; bv_omega)
  | (apply x14_writes _ (by bv_omega) (by simp))
  | (apply x14_store hdat (by simp) (by decide); bv_omega))

set_option hygiene false in
/-- A register fact from the current `hgpr`. -/
macro "xrg" : tactic => `(tactic| (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
  vector_set!_getElem!_self, BitVec.xor_self]; (try simp); (try decide)))

theorem x14_cs_set {G G0 : Vector (BitVec 64) 16} {j : Nat} {v : BitVec 64}
    (h : ∀ i ∈ calleeSaved, G[i]! = G0[i]!) (hj : j ∉ calleeSaved := by decide) :
    ∀ i ∈ calleeSaved, (G.set! j v)[i]! = G0[i]! := by
  intro i hi
  rw [vector_set!_getElem!_ne _ _ _ _ (by intro e; subst e; exact hj hi)]
  exact h i hi

set_option hygiene false in
/-- `xpK` from the current `hgpr` and the callee-saved facts `hr`. -/
macro "xkr" : tactic => `(tactic| (
  intro i hi
  revert i hi
  rw [hgpr]
  repeat (first | refine x14_cs_set ?_ | exact hr)))

end SafeJIT.X86.Sep
