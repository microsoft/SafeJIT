import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.CompPPLoop
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.CompPPI`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS] [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em
omit LY J in
/-- Their precedences. -/
def binPr : List Nat := [2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 9, 9, 9, 9, 10, 10, 10, 11, 11, 12, 12, 12]
omit LY J in
/-- Their opcodes (`-1` for `?`, `||`, `&&`). -/
def binOpL : List Int := [-1, -1, -1, 14, 15, 13, 23, 24, 25, 26, 19, 20, 21, 22, 16, 17, 18, 8, 9,
  10, 11, 12]
omit LY J in
def bprec (i : Nat) : Nat := binPr.getD i 0
omit LY J in
def bop (i : Nat) : Int := binOpL.getD i 0
omit LY J in
/-- The assignment operators, in the order of the table `assignops` at `4000f7e0`. -/
def asgS : List (List Byte) := ["=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "<<=", ">>=",
  ">>>="].map cMsg
omit LY J in
def asgOpL : List Int := [-1, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
omit LY J in
def asg (i : Nat) : List Byte := asgS.getD i []
omit LY J in
def aop (i : Nat) : Int := asgOpL.getD i 0
omit LY J in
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
omit LY J in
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

end SafeJIT.Sep
