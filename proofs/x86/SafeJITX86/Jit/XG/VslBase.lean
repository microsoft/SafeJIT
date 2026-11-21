import SafeJITX86.Jit.XG.Arr
import SafeJITX86.Jit.XG.LeafBase

/-! Shared lemmas of the virtual-stack generators (`gen_get_local`, `gen_dup`, `gen_dup2`,
`gen_set_local`, `gen_stub`): the invariant `XVInv` after `setPending`, and the flags of the
`pb` comparison. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem vsl_getD_set {α} (L : List α) (k j : Nat) (x d : α) :
    (L.set k x).getD j d = if j = k ∧ k < L.length then x else L.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = j
  · subst h; by_cases hk : k < L.length <;> simp [hk]
  · simp [h, Ne.symm h]

/-- `XVInv` after `setPending k kind a`. -/
theorem vsl_sp_inv {i : Jit.JIn} {s : Jit.JS} {k kind : Nat} {a : BitVec 64}
    (h : XVInv i s) (hkd : kind < 4) (ha : kind = Jit.P_LOCAL → a.toNat < i.fc.nlocals)
    (hk : k < 2 ^ 31) :
    XVInv i { s with pkind := s.pkind.set k kind, parg := s.parg.set k a,
                     pb := if k < s.pb then k else s.pb } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, h2, by simp [h3], by simp [h4], h5, h6, ?_, h8, ?_, h10⟩
  · split <;> omega
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · exact h7 x hx
    · exact hkd
  · intro j hj
    simp only [vsl_getD_set] at hj ⊢
    have hl : s.pkind.length = s.parg.length := by rw [h3, h4]
    by_cases hjk : j = k ∧ k < s.pkind.length
    · rw [if_pos hjk] at hj; rw [if_pos ⟨hjk.1, hl ▸ hjk.2⟩]; exact ha hj
    · rw [if_neg hjk] at hj; rw [if_neg (by rw [← hl]; exact hjk)]; exact h9 j hj

/-- `jge` after `cmp pb, d` (`d - pb`, 32-bit, both below `2^31`). -/
theorem vsl_ge {d pb : Nat} (hd : d < 2 ^ 31) (hpb : pb < 2 ^ 31) :
    (BitVec.ofBool (BitVec.ofNat 32 d - BitVec.ofNat 32 pb).msb =
      BitVec.ofBool ((BitVec.ofNat 32 d).ssubOverflow (BitVec.ofNat 32 pb))) ↔ pb ≤ d := by
  have key : ∀ x y : BitVec 32, x < 0x80000000#32 → y < 0x80000000#32 →
      ((BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y)) ↔ y ≤ x) := by
    intro x y; bv_decide
  rw [key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega),
    BitVec.le_def]
  simp; omega

end SafeJIT.X86.Sep
