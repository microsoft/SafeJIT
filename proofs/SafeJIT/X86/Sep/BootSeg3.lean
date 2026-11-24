/-
The data segment at start-up, byte by byte.

`seg3Main` (`Sep/Boot.lean`) is the data segment when `main` starts.  Below its top
three words its bytes are the image's (`s3Byte`, read off the pages), and from page 3
on they are all zero (`.data`'s tail of unused `FILE`s, `.bss` and the static stack).
`bt_cut` cuts a piece out of the owned range; its side conditions are closed by
`decide +kernel` (for pieces of `.data`) or by `bt_zeros` (for zero pieces).
-/
import SafeJIT.X86.Sep.Boot

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- Byte `k` of the data segment's file image (zero past it). -/
def s3Byte (k : Nat) : Byte :=
  BitVec.ofNat 8 ((Image.s3Words (k / 4096)).getD (k % 4096 / 8) 0 >>> (8 * (k % 4096 % 8)))

theorem bt_s3Words_nil {p : Nat} (h : 3 ≤ p) : Image.s3Words p = [] := by
  unfold Image.s3Words
  repeat' split
  all_goals first | rfl | omega

theorem bt_s3Byte_zero {k : Nat} (h : 0x3000 ≤ k) : s3Byte k = 0 := by
  unfold s3Byte
  rw [bt_s3Words_nil (by omega)]
  simp

theorem bt_seg3_getD {k : Nat} (hk : k < 0x4026290) : (segBytes Image.seg3).getD k 0 = s3Byte k := by
  rw [segBytes_getD (by simpa [Image.seg3] using hk)]
  simp only [Image.seg3]
  by_cases hp : k < 0xc000
  · unfold Image.s3Data
    rw [Image.paged_getD' Image.s3Page_length _ (by simp [Image.s3Pages]; omega)]
    simp only [Image.s3Page]
    rw [Image.mkPage_getD _ (Nat.mod_lt _ (by omega))]
    rfl
  · have hl : Image.s3Data.length = 0xc000 := by
      unfold Image.s3Data; rw [Image.paged_length Image.s3Page_length]; rfl
    rw [bt_s3Byte_zero (by omega)]
    simp [List.getD_eq_getElem?_getD, hl, show ¬ k < 0xc000 from hp]

theorem bt_seg3Main_getD {k : Nat} (hk : k < 0x4026290 - 24) : seg3Main.getD k 0 = s3Byte k := by
  have hm : Image.seg3.memsz = 0x4026290 := rfl
  rw [seg3Main, getD_append_left' (by simp [hm]; omega), hm, getD_take' hk, bt_seg3_getD (by omega)]

/-- What the carving lemmas need of the data segment's bytes.  They are stated for any such
`L` rather than for `seg3Main` itself: the proof mode would try to evaluate the latter. -/
structure BtL (L : List Byte) : Prop where
  len : L.length = 0x4026290
  getD : ∀ k < 0x4026290 - 24, L.getD k 0 = s3Byte k
  top : L.drop 0x4026278 = qword 0x40b87b#64 ++ (qword 0#64 ++ qword 0x40b931#64)

theorem bt_seg3Main : BtL seg3Main where
  len := seg3Main_length
  getD _ hk := bt_seg3Main_getD hk
  top := by
    have hm : Image.seg3.memsz = 0x4026290 := rfl
    rw [seg3Main, List.append_assoc, List.drop_left' (by rw [List.length_take, segBytes_length, hm]; rfl)]

/-- A piece of a list, from `getD`. -/
theorem bt_piece {L piece : List Byte} {off n : Nat} (hl : piece.length = n) (hn : off + n ≤ L.length)
    (h : ∀ i < n, L.getD (off + i) 0 = piece.getD i 0) : (L.drop off).take n = piece := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have e := h i (by omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show off + i < L.length by omega),
      List.getElem?_eq_getElem h2, Option.getD_some] at e
    simp [e]

/-- The base of the data segment. -/
abbrev s3Base : Addr := 0x422000#64

variable [G : EngineGS]

/-- Cut the piece `[i, i + n)` off a range whose first `s ≤ i` bytes are gone. -/
theorem bt_carve_at {dq : DFrac} {p : Perm} {a : Addr} {bs : List Byte} (s i n e : Nat) {b : Addr}
    {piece : List Byte} (hb : a + BitVec.ofNat 64 i = b) (hs : s ≤ i) (he : i + n = e)
    (hp : (bs.drop i).take n = piece) (h : e ≤ bs.length) :
    bytesQ (a + BitVec.ofNat 64 s) dq p (bs.drop s) ⊢
      bytesQ b dq p piece ∗ bytesQ (a + BitVec.ofNat 64 e) dq p (bs.drop e) := by
  have hd : (bs.drop s).drop (i - s) = bs.drop i := by rw [List.drop_drop]; congr 1; omega
  have hd2 : (bs.drop s).drop (i - s + n) = bs.drop e := by rw [List.drop_drop]; congr 1; omega
  refine (bytesQ_carve (i - s) n (b := b) ?_ (by rw [hd, hp]) (by simp; omega)).trans ?_
  · rw [add_ofNat_add, ← hb]; congr 2; omega
  · rw [hd2, ← hb, add_ofNat_add, he]

/-- Cut the piece `piece` at `b` off the rest of the data segment from offset `s`. -/
theorem bt_cut {p : Perm} {L : List Byte} (hL : BtL L) (s : Nat) (b : Addr) (piece : List Byte)
    (hs : s + 0x422000 ≤ b.toNat) (hn : b.toNat - 0x422000 + piece.length ≤ 0x4026290 - 24)
    (hp : ∀ i < piece.length, s3Byte (b.toNat - 0x422000 + i) = piece.getD i 0) :
    bytesAt (s3Base + BitVec.ofNat 64 s) p (L.drop s) ⊢
      bytesAt b p piece ∗
        bytesAt (s3Base + BitVec.ofNat 64 (b.toNat - 0x422000 + piece.length)) p
          (L.drop (b.toNat - 0x422000 + piece.length)) :=
  bt_carve_at s _ piece.length _ (by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := b.isLt
    simp only [s3Base, BitVec.toNat_ofNat]
    omega) (by omega) rfl
    (bt_piece rfl (by rw [hL.len]; exact Nat.le_trans hn (by decide))
      fun i hi => by rw [hL.getD _ (by omega)]; exact hp i hi)
    (by rw [hL.len]; exact Nat.le_trans hn (by decide))

/-- `bt_cut` for a piece of zeros past the image's data. -/
theorem bt_cutz {p : Perm} {L : List Byte} (hL : BtL L) (s n : Nat) (b : Addr)
    (hs : s + 0x422000 ≤ b.toNat) (h3 : 0x425000 ≤ b.toNat) (hn : b.toNat - 0x422000 + n ≤ 0x4026290 - 24) :
    bytesAt (s3Base + BitVec.ofNat 64 s) p (L.drop s) ⊢
      bytesAt b p (List.replicate n 0) ∗
        bytesAt (s3Base + BitVec.ofNat 64 (b.toNat - 0x422000 + n)) p
          (L.drop (b.toNat - 0x422000 + n)) := by
  have e := bt_cut (p := p) hL s b (List.replicate n 0) hs (by simpa using hn) (fun i hi => by
    rw [bt_s3Byte_zero (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp at hi; simp [hi])
  simpa using e

/-- `bt_cut` for a piece of zeros in the image's data. -/
theorem bt_cutd {p : Perm} {L : List Byte} (hL : BtL L) (s n : Nat) (b : Addr)
    (hs : s + 0x422000 ≤ b.toNat) (hn : b.toNat - 0x422000 + n ≤ 0x4026290 - 24)
    (hz : ∀ i < n, s3Byte (b.toNat - 0x422000 + i) = 0) :
    bytesAt (s3Base + BitVec.ofNat 64 s) p (L.drop s) ⊢
      bytesAt b p (List.replicate n 0) ∗
        bytesAt (s3Base + BitVec.ofNat 64 (b.toNat - 0x422000 + n)) p
          (L.drop (b.toNat - 0x422000 + n)) := by
  have e := bt_cut (p := p) hL s b (List.replicate n 0) hs (by simpa using hn) (fun i hi => by
    rw [hz i (by simpa using hi)]; simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp at hi; simp [hi])
  simpa using e

theorem bt_carve0 {dq : DFrac} {p : Perm} {a : Addr} {bs : List Byte} :
    bytesQ a dq p bs ⊢ bytesQ (a + BitVec.ofNat 64 0) dq p (bs.drop 0) := by
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.drop_zero]; exact .rfl

end SafeJIT.X86.Sep
