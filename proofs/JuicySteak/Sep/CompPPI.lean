/-
`parse_prec_inner` (`40002114`): the operator tables, the frame, and the shared steps.
-/
import JuicySteak.Sep.CompPPLoop

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]
open Em

/-! ## The operator tables -/

/-- The binary operators, in the order of the table `binops` at `4000f8b0`. -/
def binS : List (List Byte) := ["?", "||", "&&", "|", "^", "&", "==", "!=", "===", "!==", "<", "<=",
  ">", ">=", "<<", ">>", ">>>", "+", "-", "*", "/", "%"].map cMsg

/-- Their string pointers (the last one is the terminating `NULL`). -/
def binPL : List Nat := [0x4000e2d0, 0x4000e4a0, 0x4000e4a8, 0x4000e4b0, 0x4000e4b8, 0x4000e4c0,
  0x4000e4c8, 0x4000e4d0, 0x4000e4d8, 0x4000e4e0, 0x4000e4e8, 0x4000e4f0, 0x4000e4f8, 0x4000e500,
  0x4000e508, 0x4000e510, 0x4000e518, 0x4000e2e8, 0x4000e2f0, 0x4000e520, 0x4000e528, 0x4000e530, 0]

/-- Their precedences. -/
def binPr : List Nat := [2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 11, 11, 12, 12, 12]

/-- Their opcodes (`-1` for `?`, `||`, `&&`). -/
def binOpL : List Int := [-1, -1, -1, 14, 15, 13, 23, 24, 25, 26, 19, 20, 21, 22, 16, 17, 18, 8, 9,
  10, 11, 12]

def binP (i : Nat) : Addr := BitVec.ofNat 64 (binPL.getD i 0)
def bin (i : Nat) : List Byte := binS.getD i []
def bprec (i : Nat) : Nat := binPr.getD i 0
def bop (i : Nat) : Int := binOpL.getD i 0

omit G HG in
theorem bin_tbl_img : ∀ i < 23, (postText.drop (6204 + 16 * i)).take 8 = bytesOf 8 (binP i) := by
  decide +kernel

omit G HG in
theorem bin_pr_img : ∀ i < 22, (postText.drop (6212 + 16 * i)).take 4 =
    bytesOf 4 (BitVec.ofNat 32 (bprec i)) := by
  decide +kernel

omit G HG in
theorem bin_op_img : ∀ i < 22, (postText.drop (6216 + 16 * i)).take 4 =
    bytesOf 4 (BitVec.ofInt 32 (bop i)) := by
  decide +kernel

omit G HG in
theorem bin_str_img : ∀ i < 22, (postText.drop (binPL.getD i 0 - 0x4000e074)).take ((bin i).length + 1) =
    bin i ++ [0] := by
  decide +kernel

omit G HG in
theorem bin_facts : ∀ i < 22, 0x4000e074 ≤ binPL.getD i 0 ∧ binPL.getD i 0 - 0x4000e074 ≤ 18560 ∧
    0 ∉ bin i ∧ binPL.getD i 0 < 2 ^ 64 ∧ binP i ≠ 0 ∧ 2 ≤ bprec i ∧ bprec i ≤ 12 ∧
    (bprec i = 2 ↔ i = 0) ∧ (bprec i = 3 ↔ i = 1) ∧ (bprec i = 4 ↔ i = 2) ∧
    (5 ≤ bprec i → 8 ≤ bop i ∧ bop i ≤ 26) := by
  decide +kernel

omit G HG in
theorem binP_22 : binP 22 = 0 := rfl

omit G HG in
theorem binP_0 : binP 0 = 0x4000e2d0#64 := rfl

/-- The assignment operators, in the order of the table `assignops` at `4000f7e0`. -/
def asgS : List (List Byte) := ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
  ">>>="].map cMsg

def asgPL : List Nat := [0x4000e2c8, 0x4000e450, 0x4000e458, 0x4000e460, 0x4000e468, 0x4000e470,
  0x4000e478, 0x4000e480, 0x4000e488, 0x4000e490, 0x4000e498, 0x4000e090, 0]

def asgOpL : List Int := [-1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]

def asgP (i : Nat) : Addr := BitVec.ofNat 64 (asgPL.getD i 0)
def asg (i : Nat) : List Byte := asgS.getD i []
def aop (i : Nat) : Int := asgOpL.getD i 0

omit G HG in
theorem asg_tbl_img : ∀ i < 13, (postText.drop (5996 + 16 * i)).take 8 = bytesOf 8 (asgP i) := by
  decide +kernel

omit G HG in
theorem asg_op_img : ∀ i < 12, (postText.drop (6004 + 16 * i)).take 4 =
    bytesOf 4 (BitVec.ofInt 32 (aop i)) := by
  decide +kernel

omit G HG in
theorem asg_str_img : ∀ i < 12, (postText.drop (asgPL.getD i 0 - 0x4000e074)).take ((asg i).length + 1) =
    asg i ++ [0] := by
  decide +kernel

omit G HG in
theorem asg_facts : ∀ i < 12, 0x4000e074 ≤ asgPL.getD i 0 ∧ asgPL.getD i 0 - 0x4000e074 ≤ 18560 ∧
    0 ∉ asg i ∧ asgPL.getD i 0 < 2 ^ 64 ∧ asgP i ≠ 0 ∧ (aop i = -1 ∨ (8 ≤ aop i ∧ aop i ≤ 18)) := by
  decide +kernel

omit G HG in
theorem asgP_12 : asgP 12 = 0 := rfl

omit G HG in
theorem asgP_0 : asgP 0 = 0x4000e2c8#64 := rfl

omit HG in
theorem bin_tbl {pm : Perm} (i : Nat) (hi : i < 23) :
    roImg pm ⊢ ptsN (0x4000f8b0#64 + BitVec.ofNat 64 (16 * i)) .discard pm 8 (binP i) := by
  refine (roImg_bytes (6204 + 16 * i) (bytesOf 8 (binP i)) (by rw [bytesOf_length]; exact bin_tbl_img i hi) (by omega)).trans ?_
  rw [ptsN_eq_bytes, show (0x4000e074#64 + BitVec.ofNat 64 (6204 + 16 * i)) =
    0x4000f8b0#64 + BitVec.ofNat 64 (16 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]

omit HG in
theorem bin_pr {pm : Perm} (i : Nat) (hi : i < 22) :
    roImg pm ⊢ ptsN (0x4000f8b8#64 + BitVec.ofNat 64 (16 * i)) .discard pm 4 (BitVec.ofNat 32 (bprec i)) := by
  refine (roImg_bytes (6212 + 16 * i) (bytesOf 4 (BitVec.ofNat 32 (bprec i)))
    (by rw [bytesOf_length]; exact bin_pr_img i hi) (by omega)).trans ?_
  rw [ptsN_eq_bytes, show (0x4000e074#64 + BitVec.ofNat 64 (6212 + 16 * i)) =
    0x4000f8b8#64 + BitVec.ofNat 64 (16 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]

omit HG in
theorem bin_op {pm : Perm} (i : Nat) (hi : i < 22) :
    roImg pm ⊢ ptsN (0x4000f8bc#64 + BitVec.ofNat 64 (16 * i)) .discard pm 4 (BitVec.ofInt 32 (bop i)) := by
  refine (roImg_bytes (6216 + 16 * i) (bytesOf 4 (BitVec.ofInt 32 (bop i)))
    (by rw [bytesOf_length]; exact bin_op_img i hi) (by omega)).trans ?_
  rw [ptsN_eq_bytes, show (0x4000e074#64 + BitVec.ofNat 64 (6216 + 16 * i)) =
    0x4000f8bc#64 + BitVec.ofNat 64 (16 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]

omit HG in
theorem bin_str {pm : Perm} (i : Nat) (hi : i < 22) :
    roImg pm ⊢ cstrQ (binP i) .discard pm (bin i) := by
  obtain ⟨h1, h2, h3, h5, -⟩ := bin_facts i hi
  have ha : (0x4000e074#64 + BitVec.ofNat 64 (binPL.getD i 0 - 0x4000e074)) = binP i := by
    unfold binP; rw [← BitVec.ofNat_add, Nat.add_sub_cancel' h1]
  refine (roImg_str _ _ (bin_str_img i hi) h2).trans ?_
  rw [ha]; unfold cstrQ; generalize bin i = s at h3
  iintro H; isplitr; · ipureintro; exact h3
  iexact H

omit HG in
theorem asg_tbl {pm : Perm} (i : Nat) (hi : i < 13) :
    roImg pm ⊢ ptsN (0x4000f7e0#64 + BitVec.ofNat 64 (16 * i)) .discard pm 8 (asgP i) := by
  refine (roImg_bytes (5996 + 16 * i) (bytesOf 8 (asgP i)) (by rw [bytesOf_length]; exact asg_tbl_img i hi) (by omega)).trans ?_
  rw [ptsN_eq_bytes, show (0x4000e074#64 + BitVec.ofNat 64 (5996 + 16 * i)) =
    0x4000f7e0#64 + BitVec.ofNat 64 (16 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]

omit HG in
theorem asg_op {pm : Perm} (i : Nat) (hi : i < 12) :
    roImg pm ⊢ ptsN (0x4000f7e8#64 + BitVec.ofNat 64 (16 * i)) .discard pm 4 (BitVec.ofInt 32 (aop i)) := by
  refine (roImg_bytes (6004 + 16 * i) (bytesOf 4 (BitVec.ofInt 32 (aop i)))
    (by rw [bytesOf_length]; exact asg_op_img i hi) (by omega)).trans ?_
  rw [ptsN_eq_bytes, show (0x4000e074#64 + BitVec.ofNat 64 (6004 + 16 * i)) =
    0x4000f7e8#64 + BitVec.ofNat 64 (16 * i) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]

omit HG in
theorem asg_str {pm : Perm} (i : Nat) (hi : i < 12) :
    roImg pm ⊢ cstrQ (asgP i) .discard pm (asg i) := by
  obtain ⟨h1, h2, h3, h5, -⟩ := asg_facts i hi
  have ha : (0x4000e074#64 + BitVec.ofNat 64 (asgPL.getD i 0 - 0x4000e074)) = asgP i := by
    unfold asgP; rw [← BitVec.ofNat_add, Nat.add_sub_cancel' h1]
  refine (roImg_str _ _ (asg_str_img i hi) h2).trans ?_
  rw [ha]; unfold cstrQ; generalize asg i = s at h3
  iintro H; isplitr; · ipureintro; exact h3
  iexact H

omit G HG in
theorem bang_img : (postText.drop 612).take ((cMsg "!").length + 1) = cMsg "!" ++ [0] := by
  decide +kernel

omit G HG in
theorem tilde_img : (postText.drop 620).take ((cMsg "~").length + 1) = cMsg "~" ++ [0] := by
  decide +kernel

omit G HG in
theorem plus_img : (postText.drop 628).take ((cMsg "+").length + 1) = cMsg "+" ++ [0] := by
  decide +kernel

omit G HG in
theorem minus_img : (postText.drop 636).take ((cMsg "-").length + 1) = cMsg "-" ++ [0] := by
  decide +kernel

omit G HG in
theorem colon_img : (postText.drop 644).take ((cMsg ":").length + 1) = cMsg ":" ++ [0] := by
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

omit HG in
theorem pi_unframe (s : Addr) : slots (s - 192) 24 ⊢
    tokW (s - 192) ∗ (∃ a, sv (s - 144) a) ∗ (∃ a, sv (s - 136) a) ∗ (∃ a, sv (s - 128) a) ∗
      (∃ a, sv (s - 120) a) ∗ (∃ a, sv (s - 112) a) ∗ (∃ a, sv (s - 104) a) ∗ (∃ a, sv (s - 96) a) ∗
      (∃ a, sv (s - 88) a) ∗ (∃ a, sv (s - 80) a) ∗ (∃ a, sv (s - 72) a) ∗ (∃ a, sv (s - 64) a) ∗
      (∃ a, sv (s - 56) a) ∗ (∃ a, sv (s - 48) a) ∗ (∃ a, sv (s - 40) a) ∗ (∃ a, sv (s - 32) a) ∗
      (∃ a, sv (s - 24) a) ∗ (∃ a, sv (s - 16) a) ∗ (∃ a, sv (s - 8) a) := by
  iintro H
  ihave ⟨H6, H⟩ := (slots_split (a := s - 192) (b := s - 144) 6 18 (by bv_omega)).1 $$ H
  ihave H6 := (slots_tokW _).1 $$ H6
  iframe H6
  simp only [slots]
  rw [show s - 144 + 8 = s - 136 by bv_omega, show s - 136 + 8 = s - 128 by bv_omega,
    show s - 128 + 8 = s - 120 by bv_omega, show s - 120 + 8 = s - 112 by bv_omega,
    show s - 112 + 8 = s - 104 by bv_omega, show s - 104 + 8 = s - 96 by bv_omega,
    show s - 96 + 8 = s - 88 by bv_omega, show s - 88 + 8 = s - 80 by bv_omega,
    show s - 80 + 8 = s - 72 by bv_omega, show s - 72 + 8 = s - 64 by bv_omega,
    show s - 64 + 8 = s - 56 by bv_omega, show s - 56 + 8 = s - 48 by bv_omega,
    show s - 48 + 8 = s - 40 by bv_omega, show s - 40 + 8 = s - 32 by bv_omega,
    show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  ihave ⟨A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, -⟩ := H
  iframe

omit HG in
theorem pi_frame (s : Addr) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : BitVec 64) :
    tokW (s - 192) ∗ (∃ a, sv (s - 144) a) ∗ (∃ a, sv (s - 136) a) ∗ (∃ a, sv (s - 128) a) ∗
      (∃ a, sv (s - 120) a) ∗ (∃ a, sv (s - 112) a) ∗ sv (s - 104) b0 ∗ sv (s - 96) b1 ∗
      sv (s - 88) b2 ∗ sv (s - 80) b3 ∗ sv (s - 72) b4 ∗ sv (s - 64) b5 ∗ sv (s - 56) b6 ∗
      sv (s - 48) b7 ∗ sv (s - 40) b8 ∗ sv (s - 32) b9 ∗ sv (s - 24) b10 ∗ sv (s - 16) b11 ∗
      sv (s - 8) b12 ⊢
    slots (s - 192) 24 := by
  iintro ⟨H6, ⟨%a0, A0⟩, ⟨%a1, A1⟩, ⟨%a2, A2⟩, ⟨%a3, A3⟩, ⟨%a4, A4⟩, B0, B1, B2, B3, B4, B5, B6, B7,
    B8, B9, B10, B11, B12⟩
  iapply (slots_split (a := s - 192) (b := s - 144) 6 18 (by bv_omega)).2
  isplitl [H6]; · iapply (slots_tokW _).2; iexact H6
  simp only [slots]
  rw [show s - 144 + 8 = s - 136 by bv_omega, show s - 136 + 8 = s - 128 by bv_omega,
    show s - 128 + 8 = s - 120 by bv_omega, show s - 120 + 8 = s - 112 by bv_omega,
    show s - 112 + 8 = s - 104 by bv_omega, show s - 104 + 8 = s - 96 by bv_omega,
    show s - 96 + 8 = s - 88 by bv_omega, show s - 88 + 8 = s - 80 by bv_omega,
    show s - 80 + 8 = s - 72 by bv_omega, show s - 72 + 8 = s - 64 by bv_omega,
    show s - 64 + 8 = s - 56 by bv_omega, show s - 56 + 8 = s - 48 by bv_omega,
    show s - 48 + 8 = s - 40 by bv_omega, show s - 40 + 8 = s - 32 by bv_omega,
    show s - 32 + 8 = s - 24 by bv_omega, show s - 24 + 8 = s - 16 by bv_omega,
    show s - 16 + 8 = s - 8 by bv_omega]
  isplitl [A0]; · iexists _; iexact A0
  isplitl [A1]; · iexists _; iexact A1
  isplitl [A2]; · iexists _; iexact A2
  isplitl [A3]; · iexists _; iexact A3
  isplitl [A4]; · iexists _; iexact A4
  isplitl [B0]; · iexists _; iexact B0
  isplitl [B1]; · iexists _; iexact B1
  isplitl [B2]; · iexists _; iexact B2
  isplitl [B3]; · iexists _; iexact B3
  isplitl [B4]; · iexists _; iexact B4
  isplitl [B5]; · iexists _; iexact B5
  isplitl [B6]; · iexists _; iexact B6
  isplitl [B7]; · iexists _; iexact B7
  isplitl [B8]; · iexists _; iexact B8
  isplitl [B9]; · iexists _; iexact B9
  isplitl [B10]; · iexists _; iexact B10
  isplitl [B11]; · iexists _; iexact B11
  isplitl [B12]; · iexists _; iexact B12
  iempintro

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
    piLo x n ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) 20 ∗
      slots (x 2 - 192 - BitVec.ofNat 64 (8 * ppW (n + 1))) (ppW (n + 1)) := by
  have h := ppW_succ hn
  have h1 := ppW_ge (n + 1)
  have hl := ppW_le n
  unfold piLo
  rw [show ppW n - 24 = 20 + ppW (n + 1) by omega]
  exact slots_split 20 _ (by
    rw [show x 2 - 192 - BitVec.ofNat 64 (8 * ppW (n + 1)) =
      x 2 - BitVec.ofNat 64 (8 * ppW n) + BitVec.ofNat 64 (8 * 20) by
        rw [show 8 * ppW n = 352 + 8 * ppW (n + 1) by omega]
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
  PIR x v ∧ FKeep f g ∧ v 21 = 0x4000f5d8#64 ∧ v 23 = 0x4000e2d0#64 ∧ v 20 = 1#64 ∧ v 25 = 2#64 ∧
    v 24 = 1000#64 ∧ ExprOk e e' opn 1

/-- The operator loop head `400022b0` (the Löb hypothesis). -/
abbrev piLH (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) : IP :=
  iprop(∀ v g e', ⌜PIL x f v g e e' opn⌝ -∗ piBd x f Φ fa src bs s e opn ls n -∗
    pSt (x 10) src bs s e' ls -∗ WP (AExpr.run ⟨0x400022b0#64, v, g⟩) {{ Φ }})

section pi
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

set_option maxHeartbeats 16000000 in
/-- `400022d4`: restore the registers and return. -/
theorem pi_ret {v g : Nat → BitVec 64} {e' : Em} (R : PIR x v) (hF : FKeep f g)
    (hok : ExprOk e e' opn 1) :
    ⊢ textCode -∗ piBd x f Φ fa src bs s e opn ls n -∗ pSt (x 10) src bs s e' ls -∗
      WP (AExpr.run ⟨0x400022d4#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hR, h2, h8⟩ := R
  iintro #Hc ⟨Hlo, ⟨H6, A0, A1, A2, A3, A4, S27, S26, S25, S24, S23, S22, S21, S20, S19, S18, S9, S8, S1⟩,
    HW, HG, HV, HN, K⟩ HP
  sl_step Hc with S1
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S18
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S19
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S20
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S23
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S24
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S25
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S26
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S27
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S9
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S21
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with S22
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w piL := by rw [← hw]; eclobu hR
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix
      (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
      ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    rw [h2]; bv_omega
  iapply K $$ %w %g %e' %⟨hC, hF, hok⟩ [Hlo H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1]
    HW HG HV HP HN
  iapply pi_lo_frame hsl $$ Hlo
  iapply pi_frame $$ [H6 A0 A1 A2 A3 A4 S27 S26 S25 S24 S23 S22 S21 S20 S19 S18 S9 S8 S1]
  iframe

set_option maxHeartbeats 4000000 in
/-- `40002b64`: `syntax_error("nesting too deep")`, spilling `fs0` first. -/
theorem pi_err64 {u g : Nat → BitVec 64} (h2 : u 2 = x 2 - 192) (hu0 : u 0 = 0) (hu3 : u 3 = gpAddr) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ piLo x n -∗ rtWorld -∗ (∃ a, sv (x 2 - 120) a) -∗
      WP (AExpr.run ⟨0x40002b64#64, u, g⟩) {{ Φ }} := by
  have h1 := ppW_ge n
  iintro #HC #HΦ HV Hlo HW ⟨%a, S⟩
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc
  sl_step Hc
  sl_step Hc with S
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_regs w hw
  ihave ⟨-, Hs⟩ := (pi_carve 180 (by omega) hsl).1 $$ Hlo
  iapply syntax_error_lit (x := w) (pm := pm) (fa := fa) (fn := fn) 372 _
    (by rw [← hw]; sl_simp; try exact hu0) (by rw [← hw]; sl_simp; exact hu3)
    (by rw [← hw]; sl_simp; rw [h2]; bv_omega) (by rw [← hw]; sl_simp; rw [h2]; bv_omega)
    (by rw [← hw]; sl_simp; try rfl) nest_img (by omega) (by decide) (by decide) (by decide) $$ HC HV [Hs] HW HΦ
  rw [← hw]; sl_simp; rw [h2, show x 2 - 192 - BitVec.ofNat 64 (8 * 180) = x 2 - 192 - 1440 by rfl]
  iexact Hs

end pi

end JuicySteak.Sep
