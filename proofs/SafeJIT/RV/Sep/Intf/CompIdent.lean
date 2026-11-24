import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompTok
import SafeJIT.Sep.Model.CompIdent

/-! The interface of `SafeJIT.Sep.CompIdent`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The table's entries (the last one is the terminating `NULL`). -/
def kwPL : List Nat := [&"var", &"let", &"const", &"function", &"return", &"if",
  &"else", &"while", &"for", &"break", &"continue", &"true", &"false", &"null",
  &"undefined", 0]
def kwP (i : Nat) : Addr := BitVec.ofNat 64 (kwPL.getD i 0)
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
