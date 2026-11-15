/-
Lemmas about the process memory model (`SafeJIT.Proc.Mem`).
-/
import SafeJIT.Proc.Mem

namespace SafeJIT.Proc.Mem

@[simp] theorem store_apply (μ : Mem) (a : Addr) (n : Nat) (w : BitVec (8 * n)) (x : Addr) :
    μ.store a n w x = if inRange a n x then
      (μ x).map fun c => { c with val := w.extractLsb' (8 * (x - a).toNat) 8 } else μ x := rfl

@[simp] theorem storeList_apply (μ : Mem) (a : Addr) (bs : List Byte) (x : Addr) :
    μ.storeList a bs x = if inRange a bs.length x then
      (μ x).map fun c => { c with val := bs.getD (x - a).toNat 0 } else μ x := rfl

@[simp] theorem mapZero_apply (μ : Mem) (a : Addr) (n : Nat) (p : Perm) (x : Addr) :
    μ.mapZero a n p x = if inRange a n x then some ⟨p, 0⟩ else μ x := rfl

@[simp] theorem protect_apply (μ : Mem) (a : Addr) (n : Nat) (p : Perm) (x : Addr) :
    μ.protect a n p x = if inRange a n x then (μ x).map fun c => { c with perm := p } else μ x := rfl

@[simp] theorem unmap_apply (μ : Mem) (a : Addr) (n : Nat) (x : Addr) :
    μ.unmap a n x = if inRange a n x then none else μ x := rfl

@[simp] theorem flushICache_apply (μ : Mem) (x : Addr) : μ.flushICache x = μ x := rfl

@[simp] theorem store_dirty (μ : Mem) (a : Addr) (n : Nat) (w : BitVec (8 * n)) (x : Addr) :
    (μ.store a n w).dirty x = (inRange a n x || μ.dirty x) := rfl

@[simp] theorem storeList_dirty (μ : Mem) (a : Addr) (bs : List Byte) (x : Addr) :
    (μ.storeList a bs).dirty x = (inRange a bs.length x || μ.dirty x) := rfl

@[simp] theorem mapZero_dirty (μ : Mem) (a : Addr) (n : Nat) (p : Perm) :
    (μ.mapZero a n p).dirty = μ.dirty := rfl
@[simp] theorem protect_dirty (μ : Mem) (a : Addr) (n : Nat) (p : Perm) :
    (μ.protect a n p).dirty = μ.dirty := rfl
@[simp] theorem unmap_dirty (μ : Mem) (a : Addr) (n : Nat) : (μ.unmap a n).dirty = μ.dirty := rfl
@[simp] theorem flushICache_dirty (μ : Mem) (x : Addr) : μ.flushICache.dirty x = false := rfl

/-- `μ'` has the same mapping and protections as `μ`. -/
def SamePerm (μ μ' : Mem) : Prop := ∀ x, (μ' x).map Cell.perm = (μ x).map Cell.perm

theorem SamePerm.refl (μ : Mem) : SamePerm μ μ := fun _ => rfl

theorem SamePerm.trans {μ₁ μ₂ μ₃ : Mem} (h₁ : SamePerm μ₁ μ₂) (h₂ : SamePerm μ₂ μ₃) :
    SamePerm μ₁ μ₃ := fun x => (h₂ x).trans (h₁ x)

theorem samePerm_store (μ : Mem) (a : Addr) (n : Nat) (w : BitVec (8 * n)) :
    SamePerm μ (μ.store a n w) := by
  intro x; rw [store_apply]; split <;> cases μ x <;> rfl

theorem samePerm_storeList (μ : Mem) (a : Addr) (bs : List Byte) :
    SamePerm μ (μ.storeList a bs) := by
  intro x; rw [storeList_apply]; split <;> cases μ x <;> rfl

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
  ext x <;> simp [inRange]

theorem toNat_sub_lt_one (x a : Addr) : (x - a).toNat < 1 ↔ x = a := by
  constructor <;> intro h <;> bv_omega

theorem toNat_sub_add (x d : Addr) (i : Nat) (hi : i < 2 ^ 64) :
    x = d + BitVec.ofNat 64 i ↔ (x - d).toNat = i := by
  constructor
  · rintro rfl; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  · intro h; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_add] at h ⊢; omega

theorem inRange_snoc (d x : Addr) (i : Nat) (h : i < 2 ^ 64) :
    (inRange (d + BitVec.ofNat 64 i) 1 x || inRange d i x) = inRange d (i + 1) x := by
  have := toNat_sub_add x d i h
  simp only [inRange, ← Bool.decide_or, decide_eq_decide, toNat_sub_lt_one, this]
  omega

/-- Storing one more byte extends a `replicate` fill. -/
theorem storeList_replicate_succ (μ : Mem) (d : Addr) (i : Nat) (c : Byte) (w : BitVec (8 * 1))
    (hw : w = c) (h : i < 2 ^ 64) :
    (μ.storeList d (List.replicate i c)).store (d + BitVec.ofNat 64 i) 1 w =
      μ.storeList d (List.replicate (i + 1) c) := by
  refine Mem.ext (fun x => ?_) (fun x => ?_)
  rotate_left
  · simp only [store_dirty, storeList_dirty, List.length_replicate, ← Bool.or_assoc,
      inRange_snoc d x i h]
  simp only [store_apply, storeList_apply, inRange, List.length_replicate, decide_eq_true_eq,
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
  simp only [storeList_apply, inRange, decide_eq_true_eq, h, if_false]

/-- Storing one more byte extends a `storeList`. -/
theorem storeList_snoc (μ : Mem) (d : Addr) (l : List Byte) (c : Byte) (w : BitVec (8 * 1))
    (hw : w = c) (h : l.length < 2 ^ 64) :
    (μ.storeList d l).store (d + BitVec.ofNat 64 l.length) 1 w = μ.storeList d (l ++ [c]) := by
  refine Mem.ext (fun x => ?_) (fun x => ?_)
  rotate_left
  · simp only [store_dirty, storeList_dirty, List.length_append, List.length_singleton,
      ← Bool.or_assoc, inRange_snoc d x l.length h]
  simp only [store_apply, storeList_apply, inRange, List.length_append, List.length_singleton,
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

/-! ## Multi-byte loads, stores and fresh mappings -/

theorem load_congr {μ μ' : Mem} : ∀ {n : Nat} {a : Addr},
    (∀ i < n, μ (a + BitVec.ofNat 64 i) = μ' (a + BitVec.ofNat 64 i)) → μ.load a n = μ'.load a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    have h0 := h 0 (by omega); simp only [BitVec.add_zero] at h0
    have ih : μ.load (a + 1) n = μ'.load (a + 1) n := load_congr fun i hi => by
      rw [show (1 : Addr) = BitVec.ofNat 64 1 from rfl, ofNat_add_ofNat, Nat.add_comm]; exact h (i + 1) (by omega)
    simp only [load, h0, ih]

theorem load_of_bytes {μ : Mem} : ∀ {n : Nat} {a : Addr} (w : BitVec (8 * n)),
    (∀ i < n, ∃ c, μ (a + BitVec.ofNat 64 i) = some c ∧ c.val = w.extractLsb' (8 * i) 8) →
    μ.load a n = some w
  | 0, _, w, _ => by simp [load]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_of_zero_length]
  | n + 1, a, w, h => by
    obtain ⟨c, hc, hv⟩ := h 0 (by omega); simp only [BitVec.add_zero, BitVec.ofNat_eq_ofNat] at hc
    have ih := load_of_bytes (n := n) (a := a + 1) (w.extractLsb' 8 (8 * n)) fun i hi => by
      obtain ⟨c', hc', hv'⟩ := h (i + 1) (by omega)
      refine ⟨c', ?_, ?_⟩
      · rw [show (1 : Addr) = BitVec.ofNat 64 1 from rfl, ofNat_add_ofNat, Nat.add_comm]; exact hc'
      · rw [hv']; apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp [BitVec.getLsbD_extractLsb', hj, show 8 * i + j < 8 * n by omega,
          show 8 * (i + 1) + j = 8 + (8 * i + j) by omega]
    simp only [load, hc, ih]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, hv, BitVec.getLsbD_extractLsb']
    by_cases hj8 : j < 8
    · simp [hj8]
    · simp [hj8, show j - 8 < 8 * n by omega, show 8 + (j - 8) = j by omega]

theorem inRange_false {a b : Addr} {m n : Nat} (ha : a.toNat + m ≤ 2 ^ 64) (hb : b.toNat + n ≤ 2 ^ 64)
    (h : a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) {i : Nat} (hi : i < m) :
    inRange b n (a + BitVec.ofNat 64 i) = false := by
  simp only [inRange, decide_eq_false_iff_not, Nat.not_lt]
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (a := a.toNat + i) (by omega)]
  rcases h with h | h
  · rw [show 2 ^ 64 - b.toNat + (a.toNat + i) = 2 ^ 64 - (b.toNat - (a.toNat + i)) by omega,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - b.toNat + (a.toNat + i) = 2 ^ 64 + (a.toNat + i - b.toNat) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

theorem load_store_disjoint {μ : Mem} {a b : Addr} {m n : Nat} (w : BitVec (8 * n))
    (ha : a.toNat + m ≤ 2 ^ 64) (hb : b.toNat + n ≤ 2 ^ 64)
    (h : a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) :
    (μ.store b n w).load a m = μ.load a m :=
  load_congr fun i hi => by simp [store, inRange_false ha hb h hi]

theorem load_mapZero_disjoint {μ : Mem} {a b : Addr} {m n : Nat} (p : Perm)
    (ha : a.toNat + m ≤ 2 ^ 64) (hb : b.toNat + n ≤ 2 ^ 64)
    (h : a.toNat + m ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) :
    (μ.mapZero b n p).load a m = μ.load a m :=
  load_congr fun i hi => by simp [mapZero, inRange_false ha hb h hi]

theorem sub_add_ofNat (a : Addr) {i : Nat} (hi : i < 2 ^ 64) : (a + BitVec.ofNat 64 i - a).toNat = i := by
  simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

theorem load_store_same {μ : Mem} {a : Addr} {n : Nat} (w : BitVec (8 * n)) (hm : μ.mapped a n) :
    (μ.store a n w).load a n = some w := by
  apply load_of_bytes; intro i hi
  obtain ⟨c, hc, -⟩ := hm.2 i hi
  have hr : (a + BitVec.ofNat 64 i - a).toNat = i := sub_add_ofNat a (by have := hm.1; omega)
  exact ⟨⟨c.perm, w.extractLsb' (8 * i) 8⟩, by simp only [store_apply, inRange, hr]; simp [hi, hc], rfl⟩

theorem can_store_iff {μ : Mem} {p : Perm → Bool} {a b : Addr} {m n : Nat} (w : BitVec (8 * n)) :
    (μ.store b n w).can p a m ↔ μ.can p a m := by
  have h := samePerm_store μ b n w
  have h' : SamePerm (μ.store b n w) μ := fun x => (h x).symm
  exact ⟨h'.can, h.can⟩

theorem mem_free_none {μ : Mem} {b x : Addr} {n : Nat} (hf : μ.free b n) (hx : inRange b n x = true) :
    μ x = none := by
  simp only [inRange, decide_eq_true_eq] at hx
  have := hf.2 _ hx
  rwa [show b + BitVec.ofNat 64 (x - b).toNat = x by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at this

theorem can_mapZero {μ : Mem} {q : Perm → Bool} {a b : Addr} {m n : Nat} {p : Perm} (hf : μ.free b n)
    (h : μ.can q a m) : (μ.mapZero b n p).can q a m := by
  refine ⟨h.1, fun i hi => ?_⟩
  obtain ⟨c, hc, hq⟩ := h.2 i hi
  refine ⟨c, ?_, hq⟩
  rw [mapZero_apply]
  split
  · next hr => rw [mem_free_none hf hr] at hc; cases hc
  · exact hc

theorem mapZero_apply_of_some {μ : Mem} {b x : Addr} {n : Nat} {p : Perm} (hf : μ.free b n) {c : Cell}
    (hc : μ x = some c) : μ.mapZero b n p x = some c := by
  rw [mapZero_apply]
  split
  · next hr => rw [mem_free_none hf hr] at hc; cases hc
  · exact hc

theorem load_isSome {μ : Mem} {q : Perm → Bool} : ∀ {n : Nat} {a : Addr}, μ.can q a n → ∃ v, μ.load a n = some v
  | 0, _, _ => ⟨0, rfl⟩
  | n + 1, a, h => by
    obtain ⟨c, hc, -⟩ := h.2 0 (by omega); simp only [BitVec.add_zero] at hc
    obtain ⟨v, hv⟩ := load_isSome (n := n) (a := a + 1)
      (by have := can_sub h 1 n (by omega); simpa using this)
    rw [show (1 : Addr) = 1#64 from rfl] at hv
    simp [load, hc, hv]

/-- A sub-range `[b, b+m)` of an accessible range `[a, a+L)`. -/
theorem can_in {μ : Mem} {p : Perm → Bool} {a b : Addr} {L m : Nat} (h : μ.can p a L)
    (h1 : a.toNat ≤ b.toNat) (h2 : b.toNat + m ≤ a.toNat + L) : μ.can p b m := by
  have := can_sub h (b.toNat - a.toNat) m (by omega)
  rwa [show a + BitVec.ofNat 64 (b.toNat - a.toNat) = b by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega] at this

end SafeJIT.Proc.Mem
