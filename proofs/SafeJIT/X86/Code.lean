/-
Helpers for proofs about code in the image: code bytes in memory (`codeSeg`)
and how instructions are fetched from them (`code_fetch`), byte loads from
strings (`Mem.load_of_loadList`), and the per-instruction rule `safeN_cycle`.
-/
import SafeJIT.X86.Logic
import SafeJIT.X86.ImageFacts
import SafeJIT.X86.Bridge

namespace SafeJIT.X86

open Sail Sail.ConcurrencyInterfaceV1
open LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm)

instance (pc : BitVec 64) : Decidable (TextPC pc) := inferInstanceAs (Decidable (_ < _))

/-- **The instruction rule** in `SafeN` form, at the same index: a bridge
lemma for `σ.regs`, whose memory events `σ.mem` serves into a state that is
safe for `n` more steps. -/
theorem safeN_cycle {n : Nat} {σ : PState} {ans : List Ans} {P : Regs → List MemEv → Prop}
    (hns : ¬ atSyscall σ) (h : ∀ orc, TFin (fun _ f' _ evs => P f' evs) orc ans σ.regs cycle)
    (hQ : ∀ f' evs, P f' evs → ∃ μ', Serves σ.mem evs μ' ∧ SafeN n ⟨f', μ', σ.os⟩) :
    SafeN n σ :=
  safeN_step (stepOK_cycle hns h hQ)

/-- The code bytes `bs` at `a`, mapped read-execute like the text segment. -/
def codeSeg (a : Addr) (bs : List Byte) : Segment := ⟨a, bs.length, bs, ⟨true, false, true⟩⟩

/-- A slice of a loaded segment is loaded. -/
theorem Segment.loaded_slice {s : Segment} {μ : Mem} (h : s.loaded μ) (off : Nat) (bs : List Byte)
    (hp : s.perm = ⟨true, false, true⟩) (hn : off + bs.length ≤ s.memsz)
    (hbs : ∀ i < bs.length, s.data.getD (off + i) 0 = bs.getD i 0) :
    (codeSeg (s.vaddr + BitVec.ofNat 64 off) bs).loaded μ := by
  intro i hi
  have := h (off + i) (by simp [codeSeg] at hi; omega)
  rw [← Mem.ofNat_add_ofNat] at this
  simp only [codeSeg] at hi ⊢
  rw [this, hp, hbs i hi]

/-- A code slice of the text segment, checked word by word in the page data
(`decide +kernel` on `hbs` only builds the pages it touches). -/
theorem seg1_slice {μ : Mem} (h : Image.seg1.loaded μ) (off : Nat) (bs : List Byte)
    (hn : off + bs.length ≤ Image.seg1.memsz)
    (hbs : ∀ i < bs.length, BitVec.ofNat 8 ((Image.s1Words ((off + i) / 4096)).getD
      ((off + i) % 4096 / 8) 0 >>> (8 * ((off + i) % 4096 % 8))) = bs.getD i 0) :
    (codeSeg (Image.seg1.vaddr + BitVec.ofNat 64 off) bs).loaded μ := by
  refine Segment.loaded_slice h off bs rfl hn fun i hi => ?_
  simp only [Image.seg1]
  unfold Image.s1Data
  rw [Image.paged_getD' Image.s1Page_length _ (by simp [Image.seg1] at hn; simp [Image.s1Pages]; omega)]
  simp only [Image.s1Page]
  rw [Image.mkPage_getD _ (Nat.mod_lt _ (by omega)), ← hbs i hi]

/-- **Instruction fetches from code.** The `n` bytes at `x` inside the code
load as the code's bytes there and are executable; for concrete `x` and
code both side conditions are closed by `decide`. -/
theorem code_fetch {a : Addr} {bs : List Byte} {μ : Mem} (h : (codeSeg a bs).loaded μ)
    (hw : a.toNat + bs.length ≤ 2 ^ 64) {x : Addr} {n : Nat} {v : BitVec (8 * n)}
    (hk : (x - a).toNat + n ≤ bs.length)
    (hv : leBytes n (fun j => bs.getD ((x - a).toNat + j) 0) = v) :
    μ.load x n = some v ∧ μ.executable x n := by
  have hx : x = a + BitVec.ofNat 64 (x - a).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [hx, ← hv]
  exact ⟨Segment.load h hw hk, Segment.can h hw rfl hk⟩

/-- Single bytes of a string loaded with `loadList`. -/
theorem Mem.load_of_loadList {μ : Mem} :
    ∀ {n : Nat} {a : Addr} {l : List Byte}, μ.loadList a n = some l →
      ∀ i < n, μ.load (a + BitVec.ofNat 64 i) 1 = some (l.getD i 0)
  | 0, _, _, _, i, hi => absurd hi (by omega)
  | n + 1, a, l, h, i, hi => by
    simp only [Mem.loadList, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨c, hc, r, hr, rfl⟩ := h
    cases i with
    | zero =>
      simp only [Mem.load, BitVec.ofNat_eq_ofNat, BitVec.add_zero, hc, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, Option.some.injEq, List.getD_cons_zero]
      rw [BitVec.append_of_zero_width _ _ rfl]; rfl
    | succ i =>
      have := Mem.load_of_loadList hr i (by omega)
      rw [show a + BitVec.ofNat 64 (i + 1) = a + 1 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq; simp; omega, this]
      simp

theorem Mem.readable_one {μ : Mem} {a : Addr} {n : Nat} (h : μ.readable a n) {i : Nat} (hi : i < n) :
    μ.readable (a + BitVec.ofNat 64 i) 1 := by
  obtain ⟨hw, hc⟩ := h
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : a.toNat + i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt this]; omega
  · obtain rfl : j = 0 := by omega
    simpa using hc i hi

/-- The bytes of a C string, with their terminator, as single-byte loads. -/
theorem Mem.cstring_load {μ : Mem} {a : Addr} {s : List Byte} (h : μ.cstring a s) {i : Nat}
    (hi : i ≤ s.length) :
    μ.load (a + BitVec.ofNat 64 i) 1 = some ((s ++ [0]).getD i 0) ∧
      μ.readable (a + BitVec.ofNat 64 i) 1 :=
  ⟨Mem.load_of_loadList h.2.1 i (by omega), Mem.readable_one h.1 (by omega)⟩

theorem not_atSyscall_of {f : Regs} {μ : Mem} {os : SafeJIT.Proc.OS} {x : Addr} {b : BitVec 8}
    (hx : f .RIP = x) (hb : μ.load x 1 = some b) (hne : b ≠ 0x0f#8) : ¬ atSyscall ⟨f, μ, os⟩ :=
  not_atSyscall (σ := ⟨f, μ, os⟩) (by simpa [hx] using hb) hne

/-- The two-byte check, for instructions whose first byte is `0F`. -/
theorem not_atSyscall_of2 {f : Regs} {μ : Mem} {os : SafeJIT.Proc.OS} {x : Addr} {w : BitVec 16}
    (hx : f .RIP = x) (hb : μ.load x 2 = some w) (hne : w ≠ syscallInsn) : ¬ atSyscall ⟨f, μ, os⟩ := by
  rintro ⟨-, h⟩
  simp only at h; rw [hx] at h
  exact hne (Option.some.inj (hb.symm.trans h))

@[simp] theorem vector_set!_set! {α : Type} {n : Nat} (G : Vector α n) (x y : α) (i : Nat) :
    (G.set! i x).set! i y = G.set! i y := by
  unfold Vector.set!; simp

@[simp] theorem bv_ofNat_add_one (w i : Nat) : BitVec.ofNat w i + 1#w = BitVec.ofNat w (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

/-- The bytes of a C string are nonzero up to the terminator. -/
theorem cstr_getD_eq_zero {s : List Byte} (h0 : (0 : Byte) ∉ s) {j : Nat} (hj : j ≤ s.length) :
    (s ++ [0]).getD j 0 = 0 ↔ j = s.length := by
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
      Option.getD_some]
    refine ⟨fun h => absurd (h ▸ List.getElem_mem hj) h0, fun h => by omega⟩
  · simp

end SafeJIT.X86
