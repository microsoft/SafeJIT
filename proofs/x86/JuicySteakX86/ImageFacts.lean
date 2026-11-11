/-
Facts about the image: byte lookup in the paged segment data, and loads and
fetches from a loaded segment.
-/
import JuicySteakX86.Image
import JuicySteak.Proc.MemFacts
import JuicySteakX86.Symbols

namespace JuicySteak.X86
open JuicySteak.Proc

/-- The little-endian value of the `n` bytes `f 0, …, f (n-1)`, assembled as `Mem.load` does. -/
def leBytes : (n : Nat) → (Nat → Byte) → BitVec (8 * n)
  | 0, _ => 0
  | n + 1, f => ((leBytes n fun j => f (j + 1)) ++ f 0).cast (by omega)

/-- **Loads from a loaded segment.** `n` bytes at offset `off` load as the segment's
data there, with any access the segment's protection allows. -/
theorem Segment.load {s : Segment} {μ : Mem} (h : s.loaded μ) (hw : s.vaddr.toNat + s.memsz ≤ 2 ^ 64) :
    ∀ {n off : Nat}, off + n ≤ s.memsz →
    μ.load (s.vaddr + BitVec.ofNat 64 off) n = some (leBytes n fun j => s.data.getD (off + j) 0)
  | 0, _, _ => rfl
  | n + 1, off, hn => by
    have h0 := h off (by omega)
    have ih := Segment.load h hw (n := n) (off := off + 1) (by omega)
    rw [← Mem.ofNat_add_ofNat] at ih
    simp only [Mem.load, h0, show (1 : Addr) = BitVec.ofNat 64 1 from rfl, ih, leBytes,
      Option.bind_eq_bind, Option.bind_some, Option.pure_def, Nat.add_zero,
      show ∀ j, off + 1 + j = off + (j + 1) from fun j => by omega]

theorem Segment.can {s : Segment} {μ : Mem} (h : s.loaded μ) (hw : s.vaddr.toNat + s.memsz ≤ 2 ^ 64)
    {q : Perm → Bool} (hq : q s.perm = true) {n off : Nat} (hn : off + n ≤ s.memsz) :
    μ.can q (s.vaddr + BitVec.ofNat 64 off) n := by
  refine ⟨?_, fun i hi => ⟨⟨s.perm, s.data.getD (off + i) 0⟩, ?_, hq⟩⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [Mem.ofNat_add_ofNat]; exact h (off + i) (by omega)

namespace Image

theorem u64Bytes_length (ws : List Nat) : (u64Bytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [u64Bytes, List.flatMap_cons] at ih ⊢; omega

theorem paged_length {pg : Nat → List Byte} (hpg : ∀ p, (pg p).length = 4096) (n : Nat) :
    (paged pg n).length = 4096 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [paged, List.range_succ, List.flatMap_append, hpg] at ih ⊢; omega

/-- Byte `i` of page `p`. -/
theorem paged_getD {pg : Nat → List Byte} (hpg : ∀ p, (pg p).length = 4096) {n p i : Nat}
    (hp : p < n) (hi : i < 4096) : (paged pg n).getD (4096 * p + i) 0 = (pg p).getD i 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : paged pg (n + 1) = paged pg n ++ pg n := by
      simp [paged, List.range_succ, List.flatMap_append]
    rw [e]
    simp only [List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge p n with h | h
    · rw [List.getElem?_append_left (by rw [paged_length hpg]; omega)]
      have := ih h; simp only [List.getD_eq_getElem?_getD] at this; exact this
    · obtain rfl : p = n := by omega
      rw [List.getElem?_append_right (by rw [paged_length hpg]; omega), paged_length hpg,
        Nat.add_sub_cancel_left]

/-- Byte `k` of a paged segment, as a lookup in page `k / 4096`. -/
theorem paged_getD' {pg : Nat → List Byte} (hpg : ∀ p, (pg p).length = 4096) {n : Nat} (k : Nat)
    (hk : k < 4096 * n) : (paged pg n).getD k 0 = (pg (k / 4096)).getD (k % 4096) 0 := by
  conv => lhs; rw [← Nat.div_add_mod k 4096]
  exact paged_getD hpg (by omega) (Nat.mod_lt _ (by omega))

theorem mkPage_length (ws : List Nat) : (mkPage ws).length = 4096 := by
  simp only [mkPage, List.length_take, u64Bytes_length, List.length_append, List.length_replicate]
  omega

theorem u64Bytes_getD (ws : List Nat) (k : Nat) :
    (u64Bytes ws).getD k 0 = BitVec.ofNat 8 (ws.getD (k / 8) 0 >>> (8 * (k % 8))) := by
  induction ws generalizing k with
  | nil => simp [u64Bytes]
  | cons w ws ih =>
    have e : u64Bytes (w :: ws) =
        ((List.range 8).map fun i => BitVec.ofNat 8 (w >>> (8 * i))) ++ u64Bytes ws := by
      simp [u64Bytes, List.flatMap_cons]
    rw [e]
    simp only [List.getD_eq_getElem?_getD] at ih ⊢
    rcases Nat.lt_or_ge k 8 with hk | hk
    · rw [List.getElem?_append_left (by simpa using hk)]
      simp [List.getElem?_map, List.getElem?_range hk, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
    · rw [List.getElem?_append_right (by simpa using hk), List.length_map, List.length_range, ih]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
      simp [Nat.add_div_right, Nat.add_mod_right]

/-- Byte `k` of a page is byte `k % 8` of word `k / 8`. -/
theorem mkPage_getD (ws : List Nat) {k : Nat} (hk : k < 4096) :
    (mkPage ws).getD k 0 = BitVec.ofNat 8 (ws.getD (k / 8) 0 >>> (8 * (k % 8))) := by
  have h1 : (mkPage ws).getD k 0 =
      (u64Bytes (ws ++ List.replicate (512 - ws.length) 0)).getD k 0 := by
    simp only [mkPage, List.getD_eq_getElem?_getD, List.getElem?_take, hk, if_true]
  rw [h1, u64Bytes_getD]
  congr 2
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge (k / 8) ws.length with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_eq_none h, List.getElem?_replicate]
    split <;> rfl

end Image
end JuicySteak.X86

namespace JuicySteak.X86.Image
open JuicySteak.Proc

theorem s0Page_length (p : Nat) : (s0Page p).length = 4096 := mkPage_length _
theorem s1Page_length (p : Nat) : (s1Page p).length = 4096 := mkPage_length _
theorem s2Page_length (p : Nat) : (s2Page p).length = 4096 := mkPage_length _
theorem s3Page_length (p : Nat) : (s3Page p).length = 4096 := mkPage_length _

theorem entry_toNat : entry.toNat = &_start := rfl

/-- A fetch from the text: `_start` begins with `xor %ebp,%ebp` (`31 ed`). -/
example (μ : Mem) (h : seg1.loaded μ) : μ.load entry 2 = some 0xed31 ∧ μ.executable entry 2 := by
  have hl := Segment.load h (by decide) (off := 0xee32) (n := 2) (by decide)
  have hx := Segment.can h (q := Perm.x) (by decide) rfl (off := 0xee32) (n := 2) (by decide)
  rw [show seg1.vaddr + BitVec.ofNat 64 0xee32 = entry from rfl] at hl hx
  refine ⟨?_, hx⟩
  rw [hl]; congr 1
  simp only [leBytes, seg1, s1Data, s1Pages, Nat.reduceAdd]
  rw [paged_getD' s1Page_length _ (by decide), paged_getD' s1Page_length _ (by decide)]
  simp only [s1Page, Nat.reduceDiv, Nat.reduceMod]
  rw [mkPage_getD _ (by decide), mkPage_getD _ (by decide)]
  decide +kernel

end JuicySteak.X86.Image
