/-
Owned 8-byte stack slots, and the lemmas the stack tactics of `Sep.Tactic` use to
split a block of slots at an accessed address and to join pieces back together.
-/
import JuicySteak.Sep.Bytes

namespace JuicySteak.Sep
open JuicySteak.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

/-- `k` owned 8-byte stack slots from `a` up. -/
def slots : Addr → Nat → IP
  | _, 0 => emp
  | a, k + 1 => iprop((∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w) ∗ slots (a + 8) k)

theorem slots_succ {a : Addr} {k : Nat} :
    slots a (k + 1) ⊣⊢ (∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w) ∗ slots (a + 8) k := .rfl

theorem slots_mv {a b : Addr} {k : Nat} (h : a = b) : slots a k ⊢ slots b k := h ▸ .rfl

theorem slots_add : ∀ (k j : Nat) (a : Addr),
    slots a (k + j) ⊣⊢ slots a k ∗ slots (a + BitVec.ofNat 64 (8 * k)) j
  | 0, j, a => by simp only [Nat.zero_add, slots, Nat.mul_zero, BitVec.add_zero]; exact emp_sep.symm
  | k + 1, j, a => by
    rw [Nat.add_right_comm]
    simp only [slots]
    rw [show a + BitVec.ofNat 64 (8 * (k + 1)) = a + 8 + BitVec.ofNat 64 (8 * k) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact (sep_congr .rfl (slots_add k j (a + 8))).trans sep_assoc.symm

/-- Split `k + j` slots at an address `b` given up to `bv_omega`. -/
theorem slots_split {a b : Addr} (k j : Nat) (hb : b = a + BitVec.ofNat 64 (8 * k)) :
    slots a (k + j) ⊣⊢ slots a k ∗ slots b j := hb ▸ slots_add k j a

/-- Take slot `i` out of a block of `k = i + 1 + j` slots (for `sl_step`). -/
theorem slots_pick {a b c : Addr} {k : Nat} (i j : Nat) (hk : k = i + 1 + j)
    (hb : b = a + BitVec.ofNat 64 (8 * i)) (hc : c = b + 8) :
    ⊢ slots a k -∗ slots a i ∗ (∃ w : BitVec (8 * 8), ptsN b (.own 1) rwPerm 8 w) ∗ slots c j := by
  subst hk hc
  rw [Nat.add_assoc, Nat.add_comm 1 j]
  iintro H
  ihave ⟨Hl, Hr⟩ := (slots_split (b := b) i (j + 1) hb).1 $$ H
  ihave ⟨Hm, Hr⟩ := slots_succ.1 $$ Hr
  iframe Hl; iframe Hm; iexact Hr

/-- Join two adjacent blocks (for `sl_slots`). -/
theorem slots_cat {a b : Addr} (i j : Nat) (hb : b = a + BitVec.ofNat 64 (8 * i)) :
    ⊢ slots a i -∗ slots b j -∗ slots a (i + j) := by
  iintro Ha Hb
  iapply (slots_split (b := b) i j hb).2
  iframe Ha; iexact Hb

/-- An empty block. -/
theorem slots_zero {a : Addr} : ⊢ slots a 0 := by simp only [slots]; exact .rfl

/-- A word is a slot. -/
theorem slots_of_ptsN {a : Addr} {w : BitVec (8 * 8)} : ⊢ ptsN a (.own 1) rwPerm 8 w -∗ slots a 1 := by
  iintro H
  iapply slots_succ.2
  isplitl [H]
  · iexists w; iexact H
  · iapply slots_zero

/-- A word of unknown contents is a slot. -/
theorem slots_of_word {a : Addr} : ⊢ (∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w) -∗ slots a 1 := by
  iintro ⟨%w, H⟩
  iapply slots_of_ptsN $$ H

theorem slots_mvk {a b : Addr} {k k' : Nat} (h : a = b) (hk : k = k') : slots a k ⊢ slots b k' := by
  subst h hk; exact .rfl

end JuicySteak.Sep
