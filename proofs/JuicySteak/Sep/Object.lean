import JuicySteak.Sep.Array

/-! Reading objects: array elements and object slots, and facts about shapes. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

omit G HG in
theorem shl3 (n : Nat) : BitVec.ofNat 64 n <<< 3#6 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem wordsBytes_split (vs : List (BitVec 64)) (i : Nat) (h : i < vs.length) :
    wordsBytes vs = wordsBytes (vs.take i) ++ bytesOf 8 (vs[i]) ++ wordsBytes (vs.drop (i + 1)) := by
  have e := List.take_append_drop i vs
  rw [List.drop_eq_getElem_cons h] at e
  conv => lhs; rw [← e]
  simp only [wordsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- Element `i` of an array's data block. -/
theorem arr_elem {dq : DFrac} {p : Perm} (vs : List (BitVec 64)) (rest : List Byte) (i : Nat) (d : Addr)
    (h : i < vs.length) :
    bytesQ d dq p (wordsBytes vs ++ rest) ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] ∗
      (ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] -∗ bytesQ d dq p (wordsBytes vs ++ rest)) := by
  have hl : (wordsBytes (vs.take i)).length = 8 * i := by rw [wordsBytes_length]; simp; omega
  rw [wordsBytes_split vs i h, List.append_assoc, List.append_assoc]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ d).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iframe H2
  iintro H2
  iapply (bytesQ_append _ _ d).2
  iframe H1
  rw [hl]
  iapply (bytesQ_append _ _ _).2
  rw [ptsN_eq_bytes]
  iframe

omit HG in
/-- A shape's property count. -/
theorem shapeAt_nprops {s : Addr} {ns : List Nat} {n : Nat} (h : ns.length = n) :
    shapeAt s ns ⊢ ptsN (s + 12#64) .discard rwPerm 4 (BitVec.ofNat 32 n) := by
  subst h
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨-, -, -, H⟩; iexact H
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, -, -, -, -, -, H, -⟩; iexact H

omit HG in
theorem shapeAt_al {s : Addr} {ns : List Nat} : shapeAt s ns ⊢ ⌜s.toNat % 8 = 0⌝ := by
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨%h, -⟩; ipureintro; subst h; decide
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, %h, -⟩; ipureintro; exact h.2.1

omit G HG in
theorem al12 {s : Addr} (h : s.toNat % 8 = 0) : (s + 12#64).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; simp; omega

omit HG in
theorem shapeAt_ne0 {s : Addr} {ns : List Nat} : shapeAt s ns ⊢ ⌜s ≠ 0⌝ := by
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨%h, -⟩; ipureintro; subst h; decide
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, %h, -⟩; ipureintro; exact h.1

omit G HG in
theorem al8 {s : Addr} (h : s.toNat % 8 = 0) : (s + 8#64).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; simp; omega

omit G HG in
theorem addiw_dec_bv (v : BitVec 32) (h : v < 0x7FFFFFFF#32) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (v + 1#32) + 18446744073709551615#64)) =
      BitVec.setWidth 64 v := by
  bv_decide

omit G HG in
/-- `addiw a, a, -1` on the count `k + 1` read with `lw`. -/
theorem addiw_dec {k : Nat} (h : k < 2 ^ 31 - 1) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32
      (BitVec.signExtend 64 (BitVec.ofNat 32 (k + 1)) + 18446744073709551615#64)) = BitVec.ofNat 64 k := by
  have e : BitVec.ofNat 32 (k + 1) = BitVec.ofNat 32 k + 1#32 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, addiw_dec_bv _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

end JuicySteak.Sep
