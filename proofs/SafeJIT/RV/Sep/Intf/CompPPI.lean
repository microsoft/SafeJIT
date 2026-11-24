import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompPPLoop
import SafeJIT.Sep.Model.CompPPI

/-! The interface of `SafeJIT.Sep.CompPPI`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-! ## The operator tables -/

/-- The binary operators, in the order of the table `binops` at `4000f8b0`. -/
def binS : List (List Byte) := ["?", "||", "&&", "|", "^", "&", "==", "!=", "===", "!==", "<", "<=",
  ">", ">=", "<<", ">>", ">>>", "+", "-", "*", "/", "%"].map cMsg
/-- Their string pointers (the last one is the terminating `NULL`). -/
def binPL : List Nat := [&"?", &"||", &"&&", &"|", &"^", &"&",
  &"==", &"!=", &"===", &"!==", &"<", &"<=", &">", &">=",
  &"<<", &">>", &">>>", &"+", &"-", &"*", &"/", &"%", 0]
def binP (i : Nat) : Addr := BitVec.ofNat 64 (binPL.getD i 0)
def bin (i : Nat) : List Byte := binS.getD i []
omit G HG in
theorem bin_tbl_img : ∀ i < 23, (postText.drop (6496 + 16 * i)).take 8 = bytesOf 8 (binP i) := by
  decide +kernel
omit G HG in
theorem bin_pr_img : ∀ i < 22, (postText.drop (6504 + 16 * i)).take 4 =
    bytesOf 4 (BitVec.ofNat 32 (bprec i)) := by
  decide +kernel
omit G HG in
theorem bin_op_img : ∀ i < 22, (postText.drop (6508 + 16 * i)).take 4 =
    bytesOf 4 (BitVec.ofInt 32 (bop i)) := by
  decide +kernel
omit G HG in
theorem bin_str_img : ∀ i < 22, (postText.drop (binPL.getD i 0 - &_etext)).take ((bin i).length + 1) =
    bin i ++ [0] := by
  decide +kernel
omit G HG in
theorem bin_facts : ∀ i < 22, &_etext ≤ binPL.getD i 0 ∧ binPL.getD i 0 - &_etext ≤ postTextLen ∧
    0 ∉ bin i ∧ binPL.getD i 0 < 2 ^ 64 ∧ binP i ≠ 0 ∧ 2 ≤ bprec i ∧ bprec i ≤ 12 ∧
    (bprec i = 2 ↔ i = 0) ∧ (bprec i = 3 ↔ i = 1) ∧ (bprec i = 4 ↔ i = 2) ∧
    (5 ≤ bprec i → 8 ≤ bop i ∧ bop i ≤ 26) := by
  decide +kernel
def asgPL : List Nat := [&"=", &"+=", &"-=", &"*=", &"/=", &"%=",
  &"&=", &"|=", &"^=", &"<<=", &">>=", &">>>=", 0]
def asgP (i : Nat) : Addr := BitVec.ofNat 64 (asgPL.getD i 0)
omit G HG in
theorem asg_tbl_img : ∀ i < 13, (postText.drop (6288 + 16 * i)).take 8 = bytesOf 8 (asgP i) := by
  decide +kernel
omit G HG in
theorem asg_op_img : ∀ i < 12, (postText.drop (6296 + 16 * i)).take 4 =
    bytesOf 4 (BitVec.ofInt 32 (aop i)) := by
  decide +kernel
omit G HG in
theorem asg_str_img : ∀ i < 12, (postText.drop (asgPL.getD i 0 - &_etext)).take ((asg i).length + 1) =
    asg i ++ [0] := by
  decide +kernel
omit G HG in
theorem asg_facts : ∀ i < 12, &_etext ≤ asgPL.getD i 0 ∧ asgPL.getD i 0 - &_etext ≤ postTextLen ∧
    0 ∉ asg i ∧ asgPL.getD i 0 < 2 ^ 64 ∧ asgP i ≠ 0 ∧ (aop i = -1 ∨ (8 ≤ aop i ∧ aop i ≤ 18)) := by
  decide +kernel
omit HG in
theorem bin_tbl {pm : Perm} (i : Nat) (hi : i < 23) :
    roImg pm ⊢ ptsN (&binops#64 + BitVec.ofNat 64 (16 * i)) .discard pm 8 (binP i) := by
  refine (roImg_bytes (6496 + 16 * i) (bytesOf 8 (binP i)) (by rw [bytesOf_length]; exact bin_tbl_img i hi) (by unfold postTextLen; omega)).trans ?_
  rw [ptsN_eq_bytes, show (&_etext#64 + BitVec.ofNat 64 (6496 + 16 * i)) =
    &binops#64 + BitVec.ofNat 64 (16 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
omit HG in
theorem bin_pr {pm : Perm} (i : Nat) (hi : i < 22) :
    roImg pm ⊢ ptsN (&binops+0x8#64 + BitVec.ofNat 64 (16 * i)) .discard pm 4 (BitVec.ofNat 32 (bprec i)) := by
  refine (roImg_bytes (6504 + 16 * i) (bytesOf 4 (BitVec.ofNat 32 (bprec i)))
    (by rw [bytesOf_length]; exact bin_pr_img i hi) (by unfold postTextLen; omega)).trans ?_
  rw [ptsN_eq_bytes, show (&_etext#64 + BitVec.ofNat 64 (6504 + 16 * i)) =
    &binops+0x8#64 + BitVec.ofNat 64 (16 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
omit HG in
theorem bin_op {pm : Perm} (i : Nat) (hi : i < 22) :
    roImg pm ⊢ ptsN (&binops+0xc#64 + BitVec.ofNat 64 (16 * i)) .discard pm 4 (BitVec.ofInt 32 (bop i)) := by
  refine (roImg_bytes (6508 + 16 * i) (bytesOf 4 (BitVec.ofInt 32 (bop i)))
    (by rw [bytesOf_length]; exact bin_op_img i hi) (by unfold postTextLen; omega)).trans ?_
  rw [ptsN_eq_bytes, show (&_etext#64 + BitVec.ofNat 64 (6508 + 16 * i)) =
    &binops+0xc#64 + BitVec.ofNat 64 (16 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
omit HG in
theorem bin_str {pm : Perm} (i : Nat) (hi : i < 22) :
    roImg pm ⊢ cstrQ (binP i) .discard pm (bin i) := by
  obtain ⟨h1, h2, h3, h5, -⟩ := bin_facts i hi
  have ha : (&_etext#64 + BitVec.ofNat 64 (binPL.getD i 0 - &_etext)) = binP i := by
    unfold binP; rw [← BitVec.ofNat_add, Nat.add_sub_cancel' h1]
  refine (roImg_str _ _ (bin_str_img i hi) h2).trans ?_
  rw [ha]; unfold cstrQ; generalize bin i = s at h3
  iintro H; isplitr; · ipureintro; exact h3
  iexact H
omit HG in
theorem asg_tbl {pm : Perm} (i : Nat) (hi : i < 13) :
    roImg pm ⊢ ptsN (&assignops#64 + BitVec.ofNat 64 (16 * i)) .discard pm 8 (asgP i) := by
  refine (roImg_bytes (6288 + 16 * i) (bytesOf 8 (asgP i)) (by rw [bytesOf_length]; exact asg_tbl_img i hi) (by unfold postTextLen; omega)).trans ?_
  rw [ptsN_eq_bytes, show (&_etext#64 + BitVec.ofNat 64 (6288 + 16 * i)) =
    &assignops#64 + BitVec.ofNat 64 (16 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
omit HG in
theorem asg_op {pm : Perm} (i : Nat) (hi : i < 12) :
    roImg pm ⊢ ptsN (&assignops+0x8#64 + BitVec.ofNat 64 (16 * i)) .discard pm 4 (BitVec.ofInt 32 (aop i)) := by
  refine (roImg_bytes (6296 + 16 * i) (bytesOf 4 (BitVec.ofInt 32 (aop i)))
    (by rw [bytesOf_length]; exact asg_op_img i hi) (by unfold postTextLen; omega)).trans ?_
  rw [ptsN_eq_bytes, show (&_etext#64 + BitVec.ofNat 64 (6296 + 16 * i)) =
    &assignops+0x8#64 + BitVec.ofNat 64 (16 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
omit HG in
theorem asg_str {pm : Perm} (i : Nat) (hi : i < 12) :
    roImg pm ⊢ cstrQ (asgP i) .discard pm (asg i) := by
  obtain ⟨h1, h2, h3, h5, -⟩ := asg_facts i hi
  have ha : (&_etext#64 + BitVec.ofNat 64 (asgPL.getD i 0 - &_etext)) = asgP i := by
    unfold asgP; rw [← BitVec.ofNat_add, Nat.add_sub_cancel' h1]
  refine (roImg_str _ _ (asg_str_img i hi) h2).trans ?_
  rw [ha]; unfold cstrQ; generalize asg i = s at h3
  iintro H; isplitr; · ipureintro; exact h3
  iexact H
omit G HG in
theorem bang_img : (postText.drop 696).take ((cMsg "!").length + 1) = cMsg "!" ++ [0] := by
  decide +kernel
omit G HG in
theorem tilde_img : (postText.drop 704).take ((cMsg "~").length + 1) = cMsg "~" ++ [0] := by
  decide +kernel
omit G HG in
theorem plus_img : (postText.drop 712).take ((cMsg "+").length + 1) = cMsg "+" ++ [0] := by
  decide +kernel
omit G HG in
theorem minus_img : (postText.drop 720).take ((cMsg "-").length + 1) = cMsg "-" ++ [0] := by
  decide +kernel
omit G HG in
theorem colon_img : (postText.drop 728).take ((cMsg ":").length + 1) = cMsg ":" ++ [0] := by
  decide +kernel
/-! ## The frame -/

/-- The registers `parse_prec_inner` changes: `ra`, `sp`, `s0`-`s11` and the caller-saved ones. -/
abbrev piL : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: 26 :: 27 ::
  callerSaved
/-- `parse_prec_inner`'s body registers: `sp` is lowered by its frame and `s0 = c`. -/
def PIR (x v : Nat → BitVec 64) : Prop := Clobbers x v piL ∧ v 2 = x 2 - 192 ∧ v 8 = x 10
omit G HG in
theorem pir_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : PIR x v) (hj : j ∈ piL)
    (h2 : j ≠ 2) (h8 : j ≠ 8) : PIR x (updX v j w) := by
  obtain ⟨hc, e2, e8⟩ := h
  refine ⟨clob_upd hc hj, ?_, ?_⟩ <;> simp only [updX] <;>
    (rw [if_neg (by omega)]; assumption)
omit G HG in
theorem pir_cl {x v v' : Nat → BitVec 64} {L : List Nat} (h : PIR x v) (hc : Clobbers v v' L)
    (hL : ∀ j ∈ L, j ∈ piL ∧ j ≠ 2 ∧ j ≠ 8) : PIR x v' := by
  obtain ⟨h1, e2, e8⟩ := h
  refine ⟨h1.trans (hc.mono fun j hj => (hL j hj).1), ?_, ?_⟩
  · rw [hc 2 (fun h' => (hL 2 h').2.1 rfl)]; exact e2
  · rw [hc 8 (fun h' => (hL 8 h').2.2 rfl)]; exact e8
omit G HG in
theorem PIR.r0 {x v : Nat → BitVec 64} (h : PIR x v) (hx0 : x 0 = 0) : v 0 = 0 :=
  (h.1 0 (by decide)).trans hx0
omit G HG in
theorem PIR.r3 {x v : Nat → BitVec 64} (h : PIR x v) (hgp : x 3 = gpAddr) : v 3 = gpAddr :=
  (h.1 3 (by decide)).trans hgp
/-- `parse_prec_inner`'s frame at `x 2 - 192` once all registers are saved: the `lex` buffer,
the `lv` spills, three free words (`fs0`'s slot among them) and the saved registers. -/
abbrev piFr (x : Nat → BitVec 64) : IP :=
  iprop(tokW (x 2 - 192) ∗ (∃ a, sv (x 2 - 144) a) ∗ (∃ a, sv (x 2 - 136) a) ∗ (∃ a, sv (x 2 - 128) a) ∗
    (∃ a, sv (x 2 - 120) a) ∗ (∃ a, sv (x 2 - 112) a) ∗ sv (x 2 - 104) (x 27) ∗ sv (x 2 - 96) (x 26) ∗
    sv (x 2 - 88) (x 25) ∗ sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗
    sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗
    sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1))
/-- The stack below `parse_prec_inner`'s frame. -/
abbrev piLo (x : Nat → BitVec 64) (n : Nat) : IP :=
  slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n - 24)
omit HG in
/-- Carve `k` words for a callee off the top of the stack below the frame. -/
theorem pi_carve {x : Nat → BitVec 64} {n : Nat} (k : Nat) (hk : k ≤ 236)
    (_hs : 8 * ppW n ≤ (x 2).toNat) :
    piLo x n ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n - 24 - k) ∗
      slots (x 2 - 192 - BitVec.ofNat 64 (8 * k)) k := by
  have h1 := ppW_ge n
  have h2 := ppW_le n
  exact slots_split_top k (by omega) (by bv_omega)
omit HG in
/-- The stack below the frame is what `primary_postfix` needs at the same nesting. -/
theorem piLo_pp {x : Nat → BitVec 64} {n : Nat} (_hs : 8 * ppW n ≤ (x 2).toNat) :
    piLo x n ⊣⊢ slots (x 2 - 192 - BitVec.ofNat 64 (8 * (ppW n - 24))) (ppW n - 24) := by
  have h1 := ppW_ge n
  have h2 := ppW_le n
  unfold piLo
  rw [show x 2 - 192 - BitVec.ofNat 64 (8 * (ppW n - 24)) = x 2 - BitVec.ofNat 64 (8 * ppW n) by
    rw [show 8 * ppW n = 192 + 8 * (ppW n - 24) by omega, BitVec.ofNat_add]; bv_omega]
  exact .rfl
omit HG in
/-- The stack below the frame holds what `parse_prec_inner` needs one level deeper. -/
theorem piLo_ppi {x : Nat → BitVec 64} {n : Nat} (hn : n ≤ 1000) (_hs : 8 * ppW n ≤ (x 2).toNat) :
    piLo x n ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) 30 ∗
      slots (x 2 - 192 - BitVec.ofNat 64 (8 * ppW (n + 1))) (ppW (n + 1)) := by
  have h := ppW_succ hn
  have h1 := ppW_ge (n + 1)
  have hl := ppW_le n
  unfold piLo
  rw [show ppW n - 24 = 30 + ppW (n + 1) by omega]
  exact slots_split 30 _ (by
    rw [show x 2 - 192 - BitVec.ofNat 64 (8 * ppW (n + 1)) =
      x 2 - BitVec.ofNat 64 (8 * ppW n) + BitVec.ofNat 64 (8 * 30) by
        rw [show 8 * ppW n = 432 + 8 * ppW (n + 1) by omega]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega]
    )
omit HG in
theorem pi_lo_frame {x : Nat → BitVec 64} {n : Nat} (_hs : 8 * ppW n ≤ (x 2).toNat) :
    ⊢ piLo x n -∗ slots (x 2 - 192) 24 -∗ slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) := by
  have h1 := ppW_ge n
  have h2 := ppW_le n
  exact slots_join _ _ _ (by bv_omega) (by omega)
/-- The resources `parse_prec_inner` holds in its body (besides the parser state). -/
abbrev piBd (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(piLo x n ∗ piFr x ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ nestAt (x 10) n ∗
    ppiK x f Φ fa src bs s e opn ls n)
/-- The registers at the operator loop head `400022b0`. -/
def PIL (x f v g : Nat → BitVec 64) (e e' : Em) (opn : List (Nat × Nat)) : Prop :=
  PIR x v ∧ FKeep f g ∧ v 21 = &puncts#64 ∧ v 23 = &"?"#64 ∧ v 20 = 1#64 ∧ v 25 = 2#64 ∧
    v 24 = 1000#64 ∧ ExprOk e e' opn 1
/-- The operator loop head `400022b0` (the Löb hypothesis). -/
abbrev piLH (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ v g e', ⌜PIL x f v g e e' opn⌝ -∗ piBd x f Φ fa src bs s e opn ls n -∗
    pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨&parse_prec_inner+0x19c#64, v, g⟩) {{ Φ }})
section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

/-- `400022d4`: restore the registers and return. -/
spec_theorem pi_ret {v g : Nat → BitVec 64} {e' : Em} (R : PIR x v) (hF : FKeep f g)
    (hok : ExprOk e e' opn 1) :
    ⊢ textCode -∗ piBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨&parse_prec_inner+0x1c0#64, v, g⟩) {{ Φ }}

/-- `40002b64`: `syntax_error("nesting too deep")`, spilling `fs0` first. -/
spec_theorem pi_err64 {u g : Nat → BitVec 64} (h2 : u 2 = x 2 - 192) (hu0 : u 0 = 0) (hu3 : u 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ piLo x n -∗ rtWorld -∗ (∃ a, sv (x 2 - 120) a) -∗
      WP (AExpr.run ⟨&parse_prec_inner+0xa4c#64, u, g⟩) {{ Φ }}

end pi

end SafeJIT.Sep
