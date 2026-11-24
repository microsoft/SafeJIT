/-
The text segment in the separation logic, as on RV64 (`SafeJIT.Sep.Text`).

`textCode` owns all of `.text` (the image's `seg1`) read-only; it is persistent,
so a proof holds it in its intuitionistic context throughout.  Function
specifications take `textCode` and start at `&f#64`; a proof cuts its own code
out of it with `textCode_code`, whose side condition `TextHas a bs` (`bs` is the
image's text at `a`) is closed by `decide +kernel`, which only builds the pages
of the image it touches.
-/
import SafeJIT.X86.Sep.Rules
import SafeJIT.Sep.BootMem

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of a loaded segment (its data, zero-filled to `memsz`). -/
def segBytes (s : Segment) : List Byte := (List.range s.memsz).map fun i => s.data.getD i 0

@[simp] theorem segBytes_length (s : Segment) : (segBytes s).length = s.memsz := by simp [segBytes]

theorem segBytes_getD {s : Segment} {i : Nat} (h : i < s.memsz) :
    (segBytes s).getD i 0 = s.data.getD i 0 := by
  simp [segBytes, List.getD_eq_getElem?_getD, h]

variable [G : EngineGS]

/-- Read-only ownership of `.text`. -/
def textCode : IP := codeAt Image.seg1.vaddr (segBytes Image.seg1)

instance : Persistent textCode := by unfold textCode; infer_instance

/-- Byte `k` of `.text`, read off the image's pages. -/
def textByte (k : Nat) : Byte :=
  BitVec.ofNat 8 ((Image.s1Words (k / 4096)).getD (k % 4096 / 8) 0 >>> (8 * (k % 4096 % 8)))

/-- The bytes `bs` lie in `.text` at `a`. -/
def TextHas (a : Addr) (bs : List Byte) : Prop :=
  0x401000 ≤ a.toNat ∧ a.toNat - 0x401000 + bs.length ≤ 0x17000 ∧
    ∀ i < bs.length, textByte (a.toNat - 0x401000 + i) = bs.getD i 0

instance (a : Addr) (bs : List Byte) : Decidable (TextHas a bs) := by
  unfold TextHas; infer_instance

omit G in
theorem segBytes_seg1_getD {k : Nat} (hk : k < 0x17000) :
    (segBytes Image.seg1).getD k 0 = textByte k := by
  rw [segBytes_getD (by simpa [Image.seg1] using hk)]
  simp only [Image.seg1]
  unfold Image.s1Data
  rw [Image.paged_getD' Image.s1Page_length _ (by simp [Image.s1Pages]; omega)]
  simp only [Image.s1Page]
  rw [Image.mkPage_getD _ (Nat.mod_lt _ (by omega))]
  rfl

/-- The bytes `bs`, found in a persistent range at offset `a - base`. -/
theorem bytesQ_of_getD {L : List Byte} {p : Perm} {base a : Addr} {bs : List Byte}
    (hlo : base.toNat ≤ a.toNat) (hn : a.toNat - base.toNat + bs.length ≤ L.length)
    (hb : ∀ i < bs.length, L.getD (a.toNat - base.toNat + i) 0 = bs.getD i 0) :
    bytesQ base .discard p L ⊢ bytesQ a .discard p bs := by
  refine bytesQ_slice (a.toNat - base.toNat) ?_ ?_ hn
  · apply BitVec.eq_of_toNat_eq
    have := a.isLt
    simp [BitVec.toNat_add]
    omega
  · apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have e := hb i h2
      rw [List.getElem_take, List.getElem_drop]
      simpa [List.getD_eq_getElem?_getD, h2, show a.toNat - base.toNat + i < L.length by omega] using e

/-- **A function's code**, cut out of `.text`. -/
theorem textCode_code {a : Addr} {bs : List Byte} (h : TextHas a bs) : textCode ⊢ codeAt a bs := by
  obtain ⟨hlo, hn, hb⟩ := h
  have hlen : (segBytes Image.seg1).length = 0x17000 := segBytes_length _
  have hget : ∀ i < bs.length, (segBytes Image.seg1).getD (a.toNat - (0x401000#64 : Addr).toNat + i) 0
      = bs.getD i 0 := fun i hi => by
    rw [segBytes_seg1_getD (by simp; omega)]; simpa using hb i hi
  unfold textCode codeAt
  show bytesQ 0x401000#64 _ _ _ ⊢ _
  generalize segBytes Image.seg1 = L at hlen hget ⊢
  exact bytesQ_of_getD (by simp; omega) (by simp; omega) hget

end SafeJIT.X86.Sep
