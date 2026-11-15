import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompTok

/-! The interface of `SafeJIT.Sep.CompIdent`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The keywords, in the order of the table `keywords` at `4000f760`. -/
def kwS : List (List Byte) := ["var", "let", "const", "function", "return", "if", "else", "while",
  "for", "break", "continue", "true", "false", "null", "undefined"].map cMsg
/-- The table's entries (the last one is the terminating `NULL`). -/
def kwPL : List Nat := [&"var", &"let", &"const", &"function", &"return", &"if",
  &"else", &"while", &"for", &"break", &"continue", &"true", &"false", &"null",
  &"undefined", 0]
def kwP (i : Nat) : Addr := BitVec.ofNat 64 (kwPL.getD i 0)
def kw (i : Nat) : List Byte := kwS.getD i []
omit G HG in
theorem kw_tbl_img : ∀ i < 16, (postText.drop (6160 + 8 * i)).take 8 = bytesOf 8 (kwP i) := by
  decide +kernel
omit G HG in
theorem kw_str_img : ∀ i < 15, (postText.drop (kwPL.getD i 0 - &_etext)).take ((kw i).length + 1) =
    kw i ++ [0] := by
  decide +kernel
omit G HG in
theorem kw_facts : ∀ i < 15, &_etext ≤ kwPL.getD i 0 ∧ kwPL.getD i 0 - &_etext ≤ postTextLen ∧
    0 ∉ kw i ∧ (kw i).length < 16 ∧ kwPL.getD i 0 < 2 ^ 64 ∧ kwP i ≠ 0 := by
  decide +kernel
omit HG in
theorem kw_tbl {pm : Perm} (i : Nat) (hi : i < 16) :
    roImg pm ⊢ ptsN (&keywords#64 + BitVec.ofNat 64 (8 * i)) .discard pm 8 (kwP i) := by
  refine (roImg_bytes (6160 + 8 * i) (bytesOf 8 (kwP i)) (by rw [bytesOf_length]; exact kw_tbl_img i hi) (by unfold postTextLen; omega)).trans ?_
  rw [ptsN_eq_bytes, show (&_etext#64 + BitVec.ofNat 64 (6160 + 8 * i)) =
    &keywords#64 + BitVec.ofNat 64 (8 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
omit HG in
theorem kw_str {pm : Perm} (i : Nat) (hi : i < 15) :
    roImg pm ⊢ cstrQ (kwP i) .discard pm (kw i) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := kw_facts i hi
  have ha : (&_etext#64 + BitVec.ofNat 64 (kwPL.getD i 0 - &_etext)) = kwP i := by
    unfold kwP; rw [← BitVec.ofNat_add, Nat.add_sub_cancel' h1]
  refine (roImg_str _ _ (kw_str_img i hi) h2).trans ?_
  rw [ha]; unfold cstrQ; generalize kw i = s at h3
  iintro H; isplitr; · ipureintro; exact h3
  iexact H
/-- The continuation of `expect_ident(c)`: the name is a fresh (leaked, read-only) string. -/
abbrev eiK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) : IP :=
  iprop(∀ x' f' nm, ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ nm.length ≤ bs.length ∧ x' 10 ≠ 0⌝ -∗
    cstrQ (x' 10) .discard rwPerm nm -∗ slots (x 2 - 1632) 204 -∗ rtWorld -∗ cpVarsF fa -∗
    cTk (x 10) src bs -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
omit G HG in
theorem ei_sx {n : Nat} (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h1 : BitVec.ofNat 32 n < 0x80000000#32 := by bv_omega
  have h2 : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [← h2]
  generalize BitVec.ofNat 32 n = w at *
  bv_decide
omit G HG in
theorem ei_sx1 {m : Nat} (h : m < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m)) = BitVec.ofNat 64 m := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m) = BitVec.ofNat 32 m by
    apply BitVec.eq_of_toNat_eq; simp <;> omega, ei_sx h]
omit G HG in
theorem ei_lo32 (a b : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.setWidth 64 a ||| BitVec.setWidth 64 b <<< 32#6) = a := by
  bv_decide
omit HG in
/-- A token's text, as part of the (read-only) source. -/
theorem cstr_sub {a : Addr} {p : Perm} {s : List Byte} (o n : Nat) (h : o + n ≤ s.length) :
    cstrQ a .discard p s ⊢ bytesQ (a + BitVec.ofNat 64 o) .discard p ((s.drop o).take n) := by
  refine (cstr_dropQ o (by omega)).trans ?_
  unfold cstrQ; iintro ⟨-, H⟩
  ihave ⟨H, -⟩ := (bytesQ_split (s.drop o ++ [0]) n _).1 $$ H
  rw [List.take_append_of_le_length (by simp; omega)]; iexact H
section eid
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1632 ≤ (x 2).toNat)
  (hal : (x 10).toNat % 8 = 0) (hbs : bs.length ≤ 2 ^ 30)
  (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64)
include hx0 hgp hsp hsl hal hbs hsrc

/-- `expect_ident(c)` at `40000e28`: on an identifier, a fresh copy of its name; otherwise a
syntax error. -/
spec_theorem expect_ident_spec :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗ eiK x f Φ fa src bs -∗
      slots (x 2 - 1632) 204 -∗ rtWorld -∗ cpVarsF fa -∗ cTk (x 10) src bs -∗
      WP (AExpr.run ⟨&expect_ident#64, x, f⟩) {{ Φ }}

end eid

end SafeJIT.Sep
