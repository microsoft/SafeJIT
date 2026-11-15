/-
Start-up, generic part: the initial ghost heap of memory cells.

`cellsOf a p bs` lists the cells of the bytes `bs` at `a`.  The initial owned
cells `h0` of `sep_adequacy` are `ofList` of the cells of a few disjoint,
non-wrapping ranges; this file shows they have no duplicate keys, that their
separating conjunction is `bytesAt` of each range, and how loads from memory
read back the bytes of a range.  Architecture-neutral; the RV64 `bootCell`
facts are in `Sep/BootCells`.
-/
import SafeJIT.Sep.Slots

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The cells of the bytes `bs` at `a`, with protection `p`. -/
def cellsOf (a : Addr) (p : Perm) : List Byte → List (Addr × Cell)
  | [] => []
  | b :: bs => (a, ⟨p, b⟩) :: cellsOf (a + 1) p bs

theorem mem_cellsOf : ∀ {a : Addr} {p : Perm} {bs : List Byte} {x : Addr} {c : Cell},
    (x, c) ∈ cellsOf a p bs → ∃ i < bs.length, x = a + BitVec.ofNat 64 i ∧ c = ⟨p, bs.getD i 0⟩
  | _, _, [], _, _, h => by simp [cellsOf] at h
  | a, p, b :: bs, x, c, h => by
    simp only [cellsOf, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨0, by simp, by simp, by simp⟩
    · obtain ⟨i, hi, rfl, rfl⟩ := mem_cellsOf h
      refine ⟨i + 1, by simp; omega, ?_, by simp⟩
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem cellsOf_key {a : Addr} {p : Perm} {bs : List Byte} {x : Addr} {c : Cell}
    (h : (x, c) ∈ cellsOf a p bs) (hw : a.toNat + bs.length ≤ 2 ^ 64) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + bs.length := by
  obtain ⟨i, hi, rfl, -⟩ := mem_cellsOf h
  have : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  omega

theorem mem_keys {L : List (Addr × Cell)} {x : Addr} (h : x ∈ L.map (·.1)) : ∃ c, (x, c) ∈ L := by
  obtain ⟨⟨y, c⟩, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨c, hm⟩

theorem toNat_add_ofNat {a : Addr} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem toNat_add_one {a : Addr} (h : a.toNat + 1 < 2 ^ 64) : (a + 1).toNat = a.toNat + 1 := by
  have h1 : (1 : Addr).toNat = 1 := rfl
  rw [BitVec.toNat_add, h1]; omega

theorem cellsOf_nodup : ∀ (a : Addr) (p : Perm) (bs : List Byte), a.toNat + bs.length ≤ 2 ^ 64 →
    ((cellsOf a p bs).map (·.1)).Nodup
  | _, _, [], _ => by simp [cellsOf]
  | a, p, [b], hw => by simp [cellsOf]
  | a, p, b :: b' :: bs', hw => by
    generalize hbs : b' :: bs' = bs at hw ⊢
    have hb : bs.length ≥ 1 := by subst hbs; simp
    simp only [cellsOf, List.map_cons, List.nodup_cons]
    have hw' : (a + 1).toNat + bs.length ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hw
      rw [toNat_add_one (by omega)]; omega
    refine ⟨fun hm => ?_, cellsOf_nodup (a + 1) p bs hw'⟩
    obtain ⟨c, hc⟩ := mem_keys hm
    have := cellsOf_key hc hw'
    simp only [List.length_cons] at hw
    rw [toNat_add_one (by omega)] at this
    omega

/-- Cells of disjoint ranges have distinct keys. -/
theorem cellsOf_nodup_append {L : List (Addr × Cell)} {a : Addr} {p : Perm} {bs : List Byte}
    (hL : (L.map (·.1)).Nodup) (hw : a.toNat + bs.length ≤ 2 ^ 64)
    (hd : ∀ x c, (x, c) ∈ L → x.toNat < a.toNat ∨ a.toNat + bs.length ≤ x.toNat) :
    ((L ++ cellsOf a p bs).map (·.1)).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨hL, cellsOf_nodup a p bs hw, fun x hx y hy hxy => ?_⟩
  subst hxy
  obtain ⟨c, hc⟩ := mem_keys hx
  obtain ⟨c', hc'⟩ := mem_keys hy
  have := cellsOf_key hc' hw
  rcases hd x c hc with h | h <;> omega

theorem cellsOf_ok {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (h : ∀ i < bs.length, μ (a + BitVec.ofNat 64 i) = some ⟨p, bs.getD i 0⟩) :
    ∀ x c, (x, c) ∈ cellsOf a p bs → μ x = some c := by
  intro x c hm
  obtain ⟨i, hi, rfl, rfl⟩ := mem_cellsOf hm
  exact h i hi

theorem cellsOf_length : ∀ (a : Addr) (p : Perm) (bs : List Byte), (cellsOf a p bs).length = bs.length
  | _, _, [] => rfl
  | a, p, _ :: bs => by simp only [cellsOf, List.length_cons, cellsOf_length (a + 1) p bs]

theorem get?_ofList_mem {L : List (Addr × Cell)} {x : Addr} {c : Cell}
    (h : get? (PartialMap.ofList (M := MemF) L) x = some c) : (x, c) ∈ L := by
  induction L with
  | nil => simp [PartialMap.ofList, get?_empty] at h
  | cons kv L ih =>
    obtain ⟨k, v⟩ := kv
    rw [LawfulPartialMap.ofList_cons, LawfulPartialMap.get?_insert_some_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-! ## Loads read the bytes of memory -/

theorem loadList_get {μ : Mem} : ∀ {n : Nat} {a : Addr} {s : List Byte}, μ.loadList a n = some s →
    s.length = n ∧ ∀ j < n, ∃ c : Cell, μ (a + BitVec.ofNat 64 j) = some c ∧ c.val = s.getD j 0
  | 0, a, s, h => by simp [Mem.loadList] at h; subst h; simp
  | n + 1, a, s, h => by
    simp only [Mem.loadList, Option.bind_eq_bind, Option.pure_def] at h
    cases h0 : μ a with
    | none => simp [h0] at h
    | some c =>
      cases h1 : μ.loadList (a + 1) n with
      | none => simp only [h0, h1, Option.bind_some, Option.bind_none] at h; cases h
      | some r =>
        simp only [h0, h1, Option.bind_some, Option.some.injEq] at h
        subst h
        obtain ⟨hl, hr⟩ := loadList_get h1
        refine ⟨by simp [hl], fun j hj => ?_⟩
        cases j with
        | zero => exact ⟨c, by simpa using h0, rfl⟩
        | succ j =>
          obtain ⟨c', hc', hv⟩ := hr j (by omega)
          refine ⟨c', ?_, by simpa using hv⟩
          rw [← hc']; congr 1
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem load_loadList {μ : Mem} : ∀ {n : Nat} {a : Addr} {w : BitVec (8 * n)}, μ.load a n = some w →
    μ.loadList a n = some (bytesOf n w)
  | 0, a, w, h => rfl
  | n + 1, a, w, h => by
    simp only [Mem.load, Option.bind_eq_bind, Option.pure_def] at h
    cases h0 : μ a with
    | none => simp [h0] at h
    | some c =>
      cases h1 : μ.load (a + 1) n with
      | none => simp only [h0, h1, Option.bind_some, Option.bind_none] at h; cases h
      | some r =>
        simp only [h0, h1, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [Mem.loadList, h0, load_loadList h1, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, bytesOf, Option.some.injEq, List.cons.injEq]
        constructor
        · apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.getLsbD_append, hi]
        · congr 1
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.getLsbD_append, hi]

/-- The bytes `[lo, lo + n)` of memory (`0` where unmapped). -/
def memBytes (μ : Mem) (lo : Addr) (n : Nat) : List Byte :=
  (List.range n).map fun i => ((μ (lo + BitVec.ofNat 64 i)).map Cell.val).getD 0

theorem memBytes_length (μ : Mem) (lo : Addr) (n : Nat) : (memBytes μ lo n).length = n := by
  simp [memBytes]

theorem memBytes_getD {μ : Mem} {lo : Addr} {n i : Nat} (hi : i < n) :
    (memBytes μ lo n).getD i 0 = ((μ (lo + BitVec.ofNat 64 i)).map Cell.val).getD 0 := by
  simp [memBytes, List.getD_eq_getElem?_getD, hi]

/-- Bytes read from inside `[lo, lo + n)` are a slice of `memBytes`. -/
theorem memBytes_slice_of {μ : Mem} {lo a : Addr} {n k : Nat} {s : List Byte}
    (hl : s.length = k)
    (hg : ∀ j < k, ∃ c : Cell, μ (a + BitVec.ofNat 64 j) = some c ∧ c.val = s.getD j 0)
    (hlo : lo.toNat ≤ a.toNat) (hhi : a.toNat + k ≤ lo.toNat + n) :
    s = ((memBytes μ lo n).drop (a.toNat - lo.toNat)).take k := by
  apply List.ext_getElem
  · simp [memBytes_length]; omega
  intro j h1 h2
  obtain ⟨c, hc, hv⟩ := hg j (by omega)
  have e : lo + BitVec.ofNat 64 (a.toNat - lo.toNat + j) = a + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have := memBytes_getD (μ := μ) (lo := lo) (n := n) (i := a.toNat - lo.toNat + j) (by omega)
  rw [e, hc] at this
  have h3 : a.toNat - lo.toNat + j < (memBytes μ lo n).length := by simp [memBytes_length]; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3] at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at hv
  simp only [Option.getD_some, Option.map_some] at this hv
  simp only [List.getElem_take, List.getElem_drop]
  exact hv.symm.trans this.symm

/-- Bytes loaded from inside `[lo, lo + n)` are a slice of `memBytes`. -/
theorem memBytes_slice {μ : Mem} {lo a : Addr} {n k : Nat} {s : List Byte}
    (hs : μ.loadList a k = some s) (hlo : lo.toNat ≤ a.toNat) (hhi : a.toNat + k ≤ lo.toNat + n) :
    s = ((memBytes μ lo n).drop (a.toNat - lo.toNat)).take k :=
  let ⟨hl, hg⟩ := loadList_get hs
  memBytes_slice_of hl hg hlo hhi

/-- A load reads the bytes of its value. -/
theorem load_get {μ : Mem} : ∀ {n : Nat} {a : Addr} {w : BitVec (8 * n)}, μ.load a n = some w →
    ∀ i < n, ∃ c : Cell, μ (a + BitVec.ofNat 64 i) = some c ∧ c.val = w.extractLsb' (8 * i) 8
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | n + 1, a, w, h, i, hi => by
    simp only [Mem.load, Option.bind_eq_bind] at h
    cases hc : μ a with
    | none => simp [hc] at h
    | some c =>
      simp only [hc, Option.bind_some] at h
      generalize hr : μ.load (a + 1) n = o at h
      cases o with
      | none => simp at h
      | some r =>
        simp only [hr, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        cases i with
        | zero =>
          refine ⟨c, by simpa using hc, ?_⟩
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj]
        | succ i =>
          obtain ⟨c', h1, h2⟩ := load_get hr i (by omega)
          refine ⟨c', ?_, ?_⟩
          · rw [← h1]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
          · rw [h2]; apply BitVec.eq_of_getLsbD_eq; intro j hj
            simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj,
              show 8 * i + j < 8 * n by omega, show ¬ 8 * (i + 1) + j < 8 by omega,
              show 8 * (i + 1) + j - 8 = 8 * i + j by omega]

variable [G : EngineGS]

theorem cellsOf_sep : ∀ (a : Addr) (p : Perm) (bs : List Byte),
    ([∗list] kv ∈ cellsOf a p bs, kv.1 ↦ₘ kv.2) ⊣⊢ bytesAt a p bs
  | _, _, [] => .rfl
  | a, p, b :: bs => by
    simp only [cellsOf, bytesQ]
    exact BigSepL.bigSepL_cons.trans (sep_congr .rfl (cellsOf_sep (a + 1) p bs))

/-- Cut the slice `[i, i + n)` out of a range, dropping the bytes before it. -/
theorem bytesQ_carve {dq : DFrac} {p : Perm} {a b : Addr} {bs piece : List Byte} (i n : Nat)
    (hb : b = a + BitVec.ofNat 64 i) (hp : (bs.drop i).take n = piece) (h : i + n ≤ bs.length) :
    bytesQ a dq p bs ⊢ bytesQ b dq p piece ∗ bytesQ (b + BitVec.ofNat 64 n) dq p (bs.drop (i + n)) := by
  subst hb hp
  refine (bytesQ_split bs i a).1.trans (sep_elim_right.trans ?_)
  rw [Nat.min_eq_left (by omega)]
  refine (bytesQ_split _ n _).1.trans ?_
  rw [List.drop_drop, Nat.min_eq_left (by simp; omega)]

/-- A persistent range contains each of its slices. -/
theorem bytesQ_slice {p : Perm} {a b : Addr} {bs piece : List Byte} (i : Nat)
    (hb : b = a + BitVec.ofNat 64 i) (hp : (bs.drop i).take piece.length = piece)
    (h : i + piece.length ≤ bs.length) :
    bytesQ a .discard p bs ⊢ bytesQ b .discard p piece :=
  (bytesQ_carve i piece.length hb hp h).trans sep_elim_left

omit G in
theorem bytesOf_zero : ∀ n, bytesOf n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by
    simp only [bytesOf, List.replicate_succ]
    rw [show (0 : BitVec (8 * (n + 1))).extractLsb' 8 (8 * n) = 0 by simp, bytesOf_zero n]
    simp

theorem zeros_ptsN {dq : DFrac} {p : Perm} {a : Addr} (n : Nat) :
    bytesQ a dq p (List.replicate n 0) ⊢ ptsN a dq p n 0 := by
  rw [ptsN_eq_bytes, bytesOf_zero]

theorem zeros_slots : ∀ (k : Nat) (a : Addr), bytesAt a rwPerm (List.replicate (8 * k) 0) ⊢ slots a k
  | 0, _ => by simp [slots]
  | k + 1, a => by
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, ← List.replicate_append_replicate]
    refine (bytesQ_append _ _ a).1.trans (sep_mono ?_ ?_)
    · exact (zeros_ptsN 8).trans (exists_intro (Ψ := fun w => ptsN a (.own 1) rwPerm 8 w) 0)
    · simp only [List.length_replicate]; exact zeros_slots k _

/-- Split a zero range. -/
theorem zeros_split {dq : DFrac} {p : Perm} {a b : Addr} (n i : Nat) (hi : i ≤ n)
    (hb : b = a + BitVec.ofNat 64 i) :
    bytesQ a dq p (List.replicate n 0) ⊣⊢
      bytesQ a dq p (List.replicate i 0) ∗ bytesQ b dq p (List.replicate (n - i) 0) := by
  subst hb
  conv => lhs; rw [show n = i + (n - i) by omega, ← List.replicate_append_replicate]
  refine (bytesQ_append _ _ a).trans ?_
  simp only [List.length_replicate]; exact .rfl

end SafeJIT.Sep
