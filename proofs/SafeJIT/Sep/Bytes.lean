/-
Byte-level ownership: lists of bytes, words as bytes, C strings.

`bytesQ a dq p bs` owns the cells `[a, a + bs.length)` holding `bs` with
protection `p`; `bytesAt` is the full-ownership case.  A word `ptsN a dq p n w`
is exactly `bytesQ a dq p (bytesOf n w)`, so a word can be cut out of a byte
range (`bytes_word`) and put back.
-/
import SafeJIT.Sep.PtsN

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The read-write protection of data, stack and heap memory. -/
abbrev rwPerm : Perm := ⟨true, true, false⟩

/-- The little-endian bytes of a word. -/
def bytesOf : (n : Nat) → BitVec (8 * n) → List Byte
  | 0, _ => []
  | n + 1, w => w.extractLsb' 0 8 :: bytesOf n (w.extractLsb' 8 (8 * n))

@[simp] theorem bytesOf_length : ∀ n (w : BitVec (8 * n)), (bytesOf n w).length = n
  | 0, _ => rfl
  | n + 1, w => by simp only [bytesOf, List.length_cons, bytesOf_length n]

/-- The little-endian word of a byte list. -/
def wordOf : (bs : List Byte) → BitVec (8 * bs.length)
  | [] => 0#0
  | b :: bs => ((wordOf bs ++ b).cast (by omega) : BitVec (8 * (bs.length + 1)))

theorem bytesOf_wordOf : ∀ bs : List Byte, bytesOf bs.length (wordOf bs) = bs
  | [] => rfl
  | b :: bs => by
    simp only [List.length_cons, bytesOf, wordOf, List.cons.injEq]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_append, hi]
    · conv => rhs; rw [← bytesOf_wordOf bs]
      congr 1
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_append, hi]

theorem bytesOf_cast {m n : Nat} (w : BitVec (8 * m)) (h : 8 * m = 8 * n) (h' : m = n) :
    bytesOf n (w.cast h) = bytesOf m w := by
  subst h'; rfl

theorem bytesOf_surj {n : Nat} {bs : List Byte} (h : bs.length = n) :
    ∃ w : BitVec (8 * n), bytesOf n w = bs := by
  subst h; exact ⟨_, bytesOf_wordOf bs⟩

theorem add_ofNat_add (a : Addr) (i n : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (i + n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

variable [G : EngineGS]

/-- An owned, writable 4-byte cell. -/
abbrev word4 (a : Addr) : IP := iprop(∃ w : BitVec (8 * 4), ptsN a (.own 1) rwPerm 4 w)
/-- An owned, writable 8-byte cell. -/
abbrev word8 (a : Addr) : IP := iprop(∃ w : BitVec (8 * 8), ptsN a (.own 1) rwPerm 8 w)

/-- Ownership (with fraction `dq`) of the bytes `bs` at `a`. -/
def bytesQ (a : Addr) (dq : DFrac) (p : Perm) : List Byte → IP
  | [] => iprop(emp)
  | b :: bs => iprop(a ↦ₘ{dq} ⟨p, b⟩ ∗ bytesQ (a + 1) dq p bs)

/-- Full ownership of the bytes `bs` at `a`. -/
abbrev bytesAt (a : Addr) (p : Perm) (bs : List Byte) : IP := bytesQ a (.own 1) p bs

@[simp] theorem bytesQ_nil {a : Addr} {dq : DFrac} {p : Perm} : bytesQ a dq p [] = iprop(emp) := rfl

/-- Owning no bytes is the same at every address. -/
theorem bytesQ_nil_move {a b : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} (h : bs = []) :
    bytesQ a dq p bs ⊢ bytesQ b dq p bs := by
  subst h; exact .rfl

theorem bytesQ_cons {a : Addr} {dq : DFrac} {p : Perm} {b : Byte} {bs : List Byte} :
    bytesQ a dq p (b :: bs) = iprop(a ↦ₘ{dq} ⟨p, b⟩ ∗ bytesQ (a + 1) dq p bs) := rfl

instance bytesQ_persistent {p : Perm} : ∀ {a bs}, Persistent (bytesQ a .discard p bs)
  | _, [] => by simp only [bytesQ]; infer_instance
  | _, _ :: _ => by
    simp only [bytesQ, ptsC]
    haveI := @bytesQ_persistent p; infer_instance

theorem cell_ptsN1 {a : Addr} {dq : DFrac} {p : Perm} {b : Byte} :
    a ↦ₘ{dq} ⟨p, b⟩ ⊢ ptsN a dq p 1 b := by
  simp only [ptsN]
  have : BitVec.extractLsb' 0 8 b = b := by bv_decide
  rw [this]; exact sep_emp.2

theorem ptsN1_cell {a : Addr} {dq : DFrac} {p : Perm} {b : BitVec (8 * 1)} :
    ptsN a dq p 1 b ⊢ a ↦ₘ{dq} ⟨p, b⟩ := by
  simp only [ptsN]
  have : BitVec.extractLsb' 0 8 b = b := by bv_decide
  rw [this]; exact sep_emp.1

/-- A word is its bytes. -/
theorem ptsN_eq_bytes {dq : DFrac} {p : Perm} :
    ∀ (n : Nat) (a : Addr) (w : BitVec (8 * n)), ptsN a dq p n w = bytesQ a dq p (bytesOf n w)
  | 0, _, _ => rfl
  | n + 1, a, w => by simp only [ptsN, bytesOf, bytesQ, ptsN_eq_bytes n]

theorem bytesQ_append {dq : DFrac} {p : Perm} :
    ∀ (bs cs : List Byte) (a : Addr),
    bytesQ a dq p (bs ++ cs) ⊣⊢ bytesQ a dq p bs ∗ bytesQ (a + BitVec.ofNat 64 bs.length) dq p cs
  | [], cs, a => by simp only [List.nil_append, bytesQ, List.length_nil, BitVec.add_zero]; exact emp_sep.symm
  | b :: bs, cs, a => by
    simp only [List.cons_append, bytesQ, List.length_cons]
    rw [show a + BitVec.ofNat 64 (bs.length + 1) = a + 1 + BitVec.ofNat 64 bs.length by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    exact (sep_congr .rfl (bytesQ_append bs cs (a + 1))).trans sep_assoc.symm

/-- Cut `bs` at `i`. -/
theorem bytesQ_split {dq : DFrac} {p : Perm} (bs : List Byte) (i : Nat) (a : Addr) :
    bytesQ a dq p bs ⊣⊢
      bytesQ a dq p (bs.take i) ∗ bytesQ (a + BitVec.ofNat 64 (min i bs.length)) dq p (bs.drop i) := by
  conv => lhs; rw [← List.take_append_drop i bs]
  rw [← List.length_take]
  exact bytesQ_append _ _ a

/-- The `n`-byte word at offset `i` of a byte range, and the rest. -/
theorem bytes_word {dq : DFrac} {p : Perm} (bs : List Byte) (i n : Nat) (a : Addr)
    (h : i + n ≤ bs.length) :
    bytesQ a dq p bs ⊣⊢
      bytesQ a dq p (bs.take i) ∗
      ptsN (a + BitVec.ofNat 64 i) dq p n (wordOf ((bs.drop i).take n) |>.cast (by simp; omega)) ∗
      bytesQ (a + BitVec.ofNat 64 (i + n)) dq p (bs.drop (i + n)) := by
  have hl : ((bs.drop i).take n).length = n := by simp; omega
  rw [ptsN_eq_bytes]
  rw [bytesOf_cast _ _ hl, bytesOf_wordOf]
  refine (bytesQ_split bs i a).trans (sep_congr .rfl ?_)
  rw [Nat.min_eq_left (by omega)]
  refine (bytesQ_split (bs.drop i) n _).trans (sep_congr .rfl ?_)
  rw [List.drop_drop, Nat.min_eq_left (by simp; omega), add_ofNat_add]
  exact .rfl

omit G in
/-- Replace the `n`-byte word at offset `i`. -/
theorem bytes_set_word (bs : List Byte) (i n : Nat) (w : BitVec (8 * n)) (h : i + n ≤ bs.length) :
    (bs.take i ++ bytesOf n w ++ bs.drop (i + n)).length = bs.length := by
  simp; omega

theorem bytesQ_set_word {dq : DFrac} {p : Perm} (bs : List Byte) (i n : Nat) (a : Addr)
    (w : BitVec (8 * n)) (h : i + n ≤ bs.length) :
    bytesQ a dq p (bs.take i) ∗ ptsN (a + BitVec.ofNat 64 i) dq p n w ∗
      bytesQ (a + BitVec.ofNat 64 (i + n)) dq p (bs.drop (i + n)) ⊣⊢
    bytesQ a dq p (bs.take i ++ bytesOf n w ++ bs.drop (i + n)) := by
  rw [ptsN_eq_bytes, List.append_assoc]
  refine .symm ((bytesQ_append _ _ a).trans (sep_congr .rfl ?_))
  rw [List.length_take, Nat.min_eq_left (by omega)]
  refine (bytesQ_append _ _ _).trans (sep_congr .rfl ?_)
  rw [bytesOf_length, add_ofNat_add]
  exact .rfl

/-- `n` owned bytes at `a`, contents unknown (e.g. a stack frame). -/
def anyBytes (a : Addr) (n : Nat) : IP := iprop(∃ bs : List Byte, ⌜bs.length = n⌝ ∗ bytesAt a rwPerm bs)

/-- The NUL-free string `s` at `a`, NUL-terminated. -/
def cstrQ (a : Addr) (dq : DFrac) (p : Perm) (s : List Byte) : IP :=
  iprop(⌜0 ∉ s⌝ ∗ bytesQ a dq p (s ++ [0]))

instance {a p s} : Persistent (cstrQ a .discard p s) := by unfold cstrQ; infer_instance

/-- A read-only 8-byte constant at `a` (shared, never written). -/
def roWord (a : Addr) : IP := iprop(∃ w : BitVec (8 * 8), ptsN a .discard rwPerm 8 w)

instance {a} : Persistent (roWord a) := by unfold roWord; simp only [ptsN_eq_bytes]; infer_instance

/-- The byte at index `i`, cut out of a range. -/
theorem bytesQ_get {dq : DFrac} {p : Perm} (bs : List Byte) (i : Nat) (a : Addr) (h : i < bs.length) :
    bytesQ a dq p bs ⊣⊢
      bytesQ a dq p (bs.take i) ∗ (a + BitVec.ofNat 64 i) ↦ₘ{dq} ⟨p, bs.getD i 0⟩ ∗
      bytesQ (a + BitVec.ofNat 64 (i + 1)) dq p (bs.drop (i + 1)) := by
  refine (bytesQ_split bs i a).trans (sep_congr .rfl ?_)
  rw [Nat.min_eq_left (by omega), List.drop_eq_getElem_cons h, bytesQ_cons,
    show bs.getD i 0 = bs[i] by simp [List.getD_eq_getElem?_getD, h], ← add_ofNat_add]
  exact .rfl

/-- Read access to the byte at index `i`. -/
theorem bytesQ_read {dq : DFrac} {p : Perm} (bs : List Byte) (i : Nat) (a : Addr) (h : i < bs.length) :
    bytesQ a dq p bs ⊢ (a + BitVec.ofNat 64 i) ↦ₘ{dq} ⟨p, bs.getD i 0⟩ ∗
      ((a + BitVec.ofNat 64 i) ↦ₘ{dq} ⟨p, bs.getD i 0⟩ -∗ bytesQ a dq p bs) := by
  iintro H
  ihave ⟨H1, Hb, H2⟩ := (bytesQ_get bs i a h).1 $$ H
  iframe Hb
  iintro Hb
  iapply (bytesQ_get bs i a h).2
  iframe H1 Hb H2

/-- Write access to the byte at index `i`. -/
theorem bytesQ_write {dq : DFrac} {p : Perm} (bs : List Byte) (i : Nat) (a : Addr) (h : i < bs.length) :
    bytesQ a dq p bs ⊢ (a + BitVec.ofNat 64 i) ↦ₘ{dq} ⟨p, bs.getD i 0⟩ ∗
      (∀ b, (a + BitVec.ofNat 64 i) ↦ₘ{dq} ⟨p, b⟩ -∗ bytesQ a dq p (bs.set i b)) := by
  iintro H
  ihave ⟨H1, Hb, H2⟩ := (bytesQ_get bs i a h).1 $$ H
  iframe Hb
  iintro %b Hb
  have h' : i < (bs.set i b).length := by simpa using h
  iapply (bytesQ_get (bs.set i b) i a h').2
  rw [List.take_set_of_le (Nat.le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _),
    show (bs.set i b).getD i 0 = b by simp [List.getD_eq_getElem?_getD, h]]
  iframe H1 Hb H2

theorem bytesQ_persist {p : Perm} :
    ∀ (bs : List Byte) (a : Addr) (dq : DFrac), ⊢ bytesQ a dq p bs ==∗ bytesQ a .discard p bs
  | [], _, _ => by iintro _; imodintro; simp only [bytesQ]; iempintro
  | b :: bs, a, dq => by
    simp only [bytesQ]
    iintro ⟨H0, Hr⟩
    imod ptsC_persist $$ H0 with H0
    imod bytesQ_persist bs (a + 1) dq $$ Hr with Hr
    imodintro; iframe

end SafeJIT.Sep
