import SafeJIT.X86.Sep.StepTac

/-! Lemmas and tactics shared by the x86 function proofs. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem ofBool_sub_eq_zero {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofBool (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = 0#1) ↔ a ≠ b := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a - BitVec.ofNat 64 b ≠ 0 := by
      intro e; apply h
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_sub, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      omega
    simp only [h, ne_eq, not_false_eq_true, iff_true]
    rw [show (BitVec.ofNat 64 a - BitVec.ofNat 64 b == 0) = false from beq_eq_false_iff_ne.2 this]
    rfl

theorem take_succ_eq {sa sb : List Byte} {i : Nat} (ha : i < sa.length) (hb : i < sb.length)
    (ht : sa.take i = sb.take i) (he : (sa ++ [0]).getD i 0 = (sb ++ [0]).getD i 0) :
    sa.take (i + 1) = sb.take (i + 1) := by
  rw [List.take_add_one, List.take_add_one, ht]
  congr 1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ha,
    List.getElem?_append_left hb] at he
  simp [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at he ⊢
  exact he

theorem eq_of_take_len {sa sb : List Byte} {n : Nat} (ha : sa.length = n) (hb : sb.length = n)
    (ht : sa.take n = sb.take n) : sa = sb := by
  rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at ht; exact ht

theorem sub_byte_eq_zero {a b : BitVec 8}
    (h : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 a) -
      BitVec.setWidth 32 (BitVec.setWidth 64 b)) = 0) : a = b := by
  bv_decide

theorem bytesOf_qword (w : BitVec 64) : bytesOf 8 w = qword w := by
  simp only [bytesOf, qword, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem writes_store {μ : Mem} {a : Addr} {n : Nat} (w : BitVec (8 * n)) :
    Writes a n μ (μ.store a n w) := by
  intro x hx
  rw [Mem.store_apply, if_neg]
  simp only [Mem.inRange, decide_eq_true_eq]
  intro hl
  apply hx _ hl
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_sub]
  omega

/-- Proves equalities of register files built by `Vector.set!` at the registers
`memset` touches. -/
macro "vset_ext" : tactic => `(tactic| (
  ext j hj
  simp only [Vector.getElem_set! hj]
  repeat' split
  all_goals (try subst j)
  all_goals first | rfl | omega | simp))

set_option hygiene false in
/-- The side conditions of an 8-byte access to owned bytes. -/
macro "mside" : tactic => `(tactic| first
  | (simpa using (huser 0 (by simp [bytesOf_qword, qword])).canonical)
  | (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  | (simpa using hdat.writable hfit rfl (n := 8) (off := 0) (by simp [bytesOf_qword, qword]))
  | exact writes_store _
  | (simp only [bytesOf_qword] at hdat hfit; exact hdat.load8 hfit)
  | exact hdat.store (n := 8) (by simp) (by decide) _)

theorem bytesOf_getD : ∀ (n : Nat) (w : BitVec (8 * n)) (i : Nat), i < n →
    (bytesOf n w).getD i 0 = w.extractLsb' (8 * i) 8
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w, 0, _ => by simp [bytesOf]
  | n + 1, w, i + 1, h => by
    simp only [bytesOf, List.getD_cons_succ]
    rw [bytesOf_getD n _ i (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [show 8 * (i + 1) = 8 + 8 * i by omega]
    simp [BitVec.getLsbD_extractLsb', show 8 * i + j < 8 * n by omega, Nat.add_assoc]

theorem Holds.store {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ a p bs)
    {n : Nat} (hl : bs.length = n) (hn : n < 2 ^ 64) (w : BitVec (8 * n)) :
    Holds (μ.store a n w) a p (bytesOf n w) := by
  intro j hj
  rw [bytesOf_length] at hj
  rw [Mem.store_apply, if_pos (by simp [Mem.inRange, Mem.sub_add_ofNat a (show j < 2 ^ 64 by omega), hj]),
    h j (by omega), Mem.sub_add_ofNat a (show j < 2 ^ 64 by omega), bytesOf_getD n w j hj]
  rfl

theorem leBytes_bytesOf4 (w : BitVec 32) : leBytes 4 (fun j => (bytesOf 4 w).getD j 0) = w := by
  have key : ∀ w : BitVec 32, leBytes 4 (fun j => (bytesOf 4 w).getD j 0) = w := by
    intro w; simp [bytesOf, leBytes]; bv_decide
  exact key w

/-- A 4-byte word held at `a` loads. -/
theorem Holds.load4 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 32} (h : Holds μ a p (bytesOf 4 w))
    (hw : a.toNat + (bytesOf 4 w).length < 2 ^ 64) : μ.load a 4 = some w := by
  have := h.load hw (n := 4) (off := 0) (by simp)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add] at this
  exact this.trans (congrArg some (leBytes_bytesOf4 w))

variable [G : EngineGS]

theorem ptsN_of_bytes {a : Addr} {p : Perm} {n : Nat} {w : BitVec (8 * n)} :
    bytesAt a p (bytesOf n w) ⊢ ptsN a (.own 1) p n w := by rw [ptsN_eq_bytes]

end SafeJIT.X86.Sep

/-- `bv_decide`'s enum preprocessing realizes `Iris.Stuckness.enumToBitVec` (and friends) in
whichever module first needs them; realizing them in two sibling modules makes their common
importer fail. Realize them here, in a shared ancestor, so downstream modules reuse them. -/
theorem bvDecide_realize_stuckness (s t : Iris.Stuckness) (x : BitVec 8) (_ : s = t) (_ : s ≠ .NotStuck → t = .MaybeStuck) :
    x &&& x = x := by bv_decide
