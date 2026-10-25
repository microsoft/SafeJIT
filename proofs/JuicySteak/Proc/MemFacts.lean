/-
Lemmas about the process memory model (`JuicySteak.Proc.Mem`).
-/
import JuicySteak.Proc.Mem

namespace JuicySteak.Proc.Mem

/-- `μ'` has the same mapping and protections as `μ`. -/
def SamePerm (μ μ' : Mem) : Prop := ∀ x, (μ' x).map Cell.perm = (μ x).map Cell.perm

theorem SamePerm.refl (μ : Mem) : SamePerm μ μ := fun _ => rfl

theorem SamePerm.trans {μ₁ μ₂ μ₃ : Mem} (h₁ : SamePerm μ₁ μ₂) (h₂ : SamePerm μ₂ μ₃) :
    SamePerm μ₁ μ₃ := fun x => (h₂ x).trans (h₁ x)

theorem samePerm_store (μ : Mem) (a : Addr) (n : Nat) (w : BitVec (8 * n)) :
    SamePerm μ (μ.store a n w) := by
  intro x; unfold store; split <;> cases μ x <;> rfl

theorem samePerm_storeList (μ : Mem) (a : Addr) (bs : List Byte) :
    SamePerm μ (μ.storeList a bs) := by
  intro x; unfold storeList; split <;> cases μ x <;> rfl

theorem SamePerm.can {μ μ' : Mem} (h : SamePerm μ μ') {p : Perm → Bool} {a : Addr} {n : Nat}
    (hc : μ.can p a n) : μ'.can p a n := by
  refine ⟨hc.1, fun i hi => ?_⟩
  obtain ⟨c, hc, hp⟩ := hc.2 i hi
  have := h (a + BitVec.ofNat 64 i)
  rw [hc] at this
  cases h' : μ' (a + BitVec.ofNat 64 i) with
  | none => simp [h'] at this
  | some c' =>
    simp only [h', Option.map_some, Option.some.injEq] at this
    exact ⟨c', rfl, this ▸ hp⟩

theorem ofNat_add_ofNat (a : Addr) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

/-- A sub-range of an accessible range is accessible. -/
theorem can_sub {μ : Mem} {p : Perm → Bool} {a : Addr} {n : Nat} (h : μ.can p a n)
    (i m : Nat) (him : i + m ≤ n) : μ.can p (a + BitVec.ofNat 64 i) m := by
  refine ⟨?_, fun j hj => ?_⟩
  · have := h.1; simp [BitVec.toNat_add]; omega
  · rw [ofNat_add_ofNat]; exact h.2 (i + j) (by omega)

theorem storeList_nil (μ : Mem) (a : Addr) : μ.storeList a [] = μ := by
  funext x; simp [storeList, inRange]

theorem toNat_sub_lt_one (x a : Addr) : (x - a).toNat < 1 ↔ x = a := by
  constructor <;> intro h <;> bv_omega

theorem toNat_sub_add (x d : Addr) (i : Nat) (hi : i < 2 ^ 64) :
    x = d + BitVec.ofNat 64 i ↔ (x - d).toNat = i := by
  constructor
  · rintro rfl; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  · intro h; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_add] at h ⊢; omega

/-- Storing one more byte extends a `replicate` fill. -/
theorem storeList_replicate_succ (μ : Mem) (d : Addr) (i : Nat) (c : Byte) (w : BitVec (8 * 1))
    (hw : w = c) (h : i < 2 ^ 64) :
    (μ.storeList d (List.replicate i c)).store (d + BitVec.ofNat 64 i) 1 w =
      μ.storeList d (List.replicate (i + 1) c) := by
  funext x
  simp only [store, storeList, inRange, List.length_replicate, decide_eq_true_eq,
    toNat_sub_lt_one, toNat_sub_add x d i h]
  by_cases ht : (x - d).toNat = i
  · simp only [ht, Nat.lt_irrefl, if_false, if_true, Nat.lt_succ_self]
    have : x - (d + BitVec.ofNat 64 i) = 0 := by
      rw [(toNat_sub_add x d i h).mpr ht]; simp
    cases μ x <;> simp [this, hw, List.getD_eq_getElem?_getD]
  · simp only [ht, if_false]
    by_cases hl : (x - d).toNat < i
    · have hl' : (x - d).toNat < i + 1 := by omega
      generalize (x - d).toNat = t at *
      simp only [hl, hl', if_true]
      cases μ x <;> simp [List.getD_eq_getElem?_getD, hl, hl']
    · have hl' : ¬ (x - d).toNat < i + 1 := by omega
      generalize (x - d).toNat = t at *
      simp [hl, hl']

theorem storeList_outside (μ : Mem) (d : Addr) (bs : List Byte) (x : Addr)
    (h : ¬ (x - d).toNat < bs.length) : μ.storeList d bs x = μ x := by
  simp only [storeList, inRange, decide_eq_true_eq, h, if_false]

/-- Storing one more byte extends a `storeList`. -/
theorem storeList_snoc (μ : Mem) (d : Addr) (l : List Byte) (c : Byte) (w : BitVec (8 * 1))
    (hw : w = c) (h : l.length < 2 ^ 64) :
    (μ.storeList d l).store (d + BitVec.ofNat 64 l.length) 1 w = μ.storeList d (l ++ [c]) := by
  funext x
  simp only [store, storeList, inRange, List.length_append, List.length_singleton,
    decide_eq_true_eq, toNat_sub_lt_one, toNat_sub_add x d l.length h]
  by_cases ht : (x - d).toNat = l.length
  · simp only [ht, Nat.lt_irrefl, if_false, if_true, Nat.lt_succ_self]
    have : x - (d + BitVec.ofNat 64 l.length) = 0 := by
      rw [(toNat_sub_add x d l.length h).mpr ht]; simp
    cases μ x <;> simp [this, hw, List.getD_eq_getElem?_getD]
  · simp only [ht, if_false]
    by_cases hl : (x - d).toNat < l.length
    · have hl' : (x - d).toNat < l.length + 1 := by omega
      generalize (x - d).toNat = t at *
      simp only [hl, hl', if_true]
      cases μ x <;> simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
    · have hl' : ¬ (x - d).toNat < l.length + 1 := by omega
      generalize (x - d).toNat = t at *
      simp [hl, hl']

theorem load_one {μ : Mem} {a : Addr} {c : Cell} (h : μ a = some c) :
    ((μ.load a 1).getD 0).setWidth 64 = c.val.setWidth 64 := by
  simp [load, h]
  bv_decide

theorem load_one_some {μ : Mem} {a : Addr} {c : Cell} (h : μ a = some c) :
    ∃ v, μ.load a 1 = some v := by
  simp [load, h]

theorem loadList_get {μ : Mem} : ∀ {n : Nat} {a : Addr} {l : List Byte}, μ.loadList a n = some l →
    ∀ i, i < n → ∃ c, μ (a + BitVec.ofNat 64 i) = some c ∧ l[i]? = some c.val
  | 0, _, _, _, _, hi => absurd hi (by omega)
  | n + 1, a, l, h, i, hi => by
    simp only [loadList, Option.bind_eq_bind] at h
    cases hc : μ a with
    | none => simp [hc] at h
    | some c =>
      cases hr : μ.loadList (a + 1#64) n with
      | none => simp [hc, hr] at h
      | some r =>
        simp [hc, hr] at h
        subst h
        cases i with
        | zero => exact ⟨c, by simpa using hc, rfl⟩
        | succ i =>
          obtain ⟨c', h1, h2⟩ := loadList_get hr i (by omega)
          refine ⟨c', ?_, by simpa using h2⟩
          rw [← h1, ofNat_add_ofNat]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

/-- The bytes of a C string: nonzero before the terminator, zero at it. -/
theorem cstring_byte {μ : Mem} {a : Addr} {s : List Byte} (hs : μ.cstring a s) (i : Nat)
    (hi : i ≤ s.length) :
    ∃ c, μ (a + BitVec.ofNat 64 i) = some c ∧ (c.val = 0 ↔ i = s.length) := by
  obtain ⟨c, h1, h2⟩ := loadList_get hs.2.1 i (by omega)
  refine ⟨c, h1, ?_⟩
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, Option.some.injEq] at h2
    rw [← h2]
    constructor
    · intro h0; exact absurd (h0 ▸ List.getElem_mem hlt) hs.2.2
    · intro h; omega
  · simp at h2; simp [← h2]

theorem cstring_readable {μ : Mem} {a : Addr} {s : List Byte} (hs : μ.cstring a s) (i : Nat)
    (hi : i ≤ s.length) : μ.readable (a + BitVec.ofNat 64 i) 1 :=
  can_sub hs.1 i 1 (by omega)

end JuicySteak.Proc.Mem
