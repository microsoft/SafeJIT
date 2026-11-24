import SafeJIT.RV.Sep.Intf.CompProg
import SafeJIT.RV.Sep.Intf.CompStmtG
import SafeJIT.RV.Sep.Intf.MainTail

set_option linter.unusedSectionVars false

/-! # `compile_program`: the top-level compiler entry -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Sep.finish_function_spec.Stmt]
variable [Holds SafeJIT.Sep.lex_spec.Stmt]
variable [Holds SafeJIT.Sep.memset_spec.Stmt]
variable [Holds SafeJIT.Sep.sti_spec.Stmt]
variable [Holds SafeJIT.Sep.xmalloc_spec.Stmt]
/-! ## The source: its NUL-free prefix -/

omit G HG in
theorem nul_prefix : ∀ bs : List Byte,
    0 ∉ bs.takeWhile (· ≠ 0) ∧ ∃ r, bs ++ [0] = bs.takeWhile (· ≠ 0) ++ 0 :: r
  | [] => ⟨by simp, [], rfl⟩
  | b :: bs => by
    by_cases hb : b = 0
    · subst hb; exact ⟨by simp, bs ++ [0], by simp⟩
    · obtain ⟨h0, r, hr⟩ := nul_prefix bs
      have hp : decide (b ≠ 0) = true := by simpa using hb
      refine ⟨?_, r, ?_⟩
      · rw [List.takeWhile_cons_of_pos (p := fun x : Byte => decide (x ≠ 0)) hp]
        simp only [List.mem_cons, not_or]; exact ⟨fun h => hb h.symm, h0⟩
      · rw [List.takeWhile_cons_of_pos (p := fun x : Byte => decide (x ≠ 0)) hp, List.cons_append, hr]; rfl

omit G HG in
theorem nul_prefix_len (bs : List Byte) : (bs.takeWhile (· ≠ 0)).length ≤ bs.length :=
  (List.takeWhile_prefix _).length_le

/-! ## The frame -/

/-- The stack below `compile_program`'s frame. -/
abbrev cpLo (x : Nat → BitVec 64) : IP :=
  slots (x 2 - BitVec.ofNat 64 (8 * cpW)) (cpW - 3124)

/-- The registers `compile_program` changes. -/
def cpL : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved

/-- The registers in the body of `compile_program`. -/
def CR (x v : Nat → BitVec 64) : Prop := Clobbers x v cpL ∧ v 2 = x 2 - 24992

omit G HG in
theorem CR.cs {x v w : Nat → BitVec 64} (h : CR x v) (hc : Clobbers v w callerSaved) : CR x w :=
  ⟨h.1.trans (hc.mono fun j hj => by unfold cpL; simp [hj]), (hc 2 (by decide)).trans h.2⟩

omit G HG in
theorem CR.r0 {x v : Nat → BitVec 64} (h : CR x v) (hx0 : x 0 = 0) : v 0 = 0 := by
  rw [h.1 0 (by decide)]; exact hx0

omit G HG in
theorem CR.r3 {x v : Nat → BitVec 64} (h : CR x v) (hgp : x 3 = gpAddr) : v 3 = gpAddr := by
  rw [h.1 3 (by decide)]; exact hgp

omit HG in
theorem cp_split {x : Nat → BitVec 64} (hsl : 8 * cpW ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * cpW)) cpW ⊣⊢ cpLo x ∗ slots (x 2 - 24992) 3124 :=
  slots_split_top 3124 (by unfold cpW; omega) (by unfold cpW at *; bv_omega)

omit HG in
theorem cp_carve {x : Nat → BitVec 64} (k : Nat) (hk : k + 3124 ≤ cpW) (hsl : 8 * cpW ≤ (x 2).toNat) :
    cpLo x ⊣⊢ slots (x 2 - BitVec.ofNat 64 (8 * cpW)) (cpW - 3124 - k) ∗
      slots (x 2 - 24992 - BitVec.ofNat 64 (8 * k)) k :=
  slots_split_top k (by omega) (by unfold cpW at *; bv_omega)

theorem cp_frame {X : Addr} (hX : 24992 ≤ X.toNat) :
    slots (X - 24992) 3124 ⊣⊢
      slots (X - 24992) 4 ∗ slots (X - 24960) 6 ∗ slots (X - 24912) 1 ∗ slots (X - 24904) 3 ∗
        slots (X - 24880) 1 ∗ slots (X - 24872) 6 ∗ slots (X - 24824) 6 ∗ slots (X - 24776) 1 ∗
        slots (X - 24768) 1 ∗ slots (X - 24760) 3089 ∗ slots (X - 48) 6 := by
  refine (slots_split (a := X - 24992) (b := X - 24960) 4 3120 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := X - 24960) (b := X - 24912) 6 3114 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := X - 24912) (b := X - 24904) 1 3113 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := X - 24904) (b := X - 24880) 3 3110 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := X - 24880) (b := X - 24872) 1 3109 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := X - 24872) (b := X - 24824) 6 3103 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := X - 24824) (b := X - 24776) 6 3097 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := X - 24776) (b := X - 24768) 1 3096 (by bv_omega)).trans (sep_congr .rfl ?_)
  refine (slots_split (a := X - 24768) (b := X - 24760) 1 3095 (by bv_omega)).trans (sep_congr .rfl ?_)
  exact slots_split (a := X - 24760) (b := X - 48) 3089 6 (by bv_omega)

omit HG in
theorem cp_w3 {a b c : Addr} (hb : b = a + 8) (hc : c = a + 16) :
    slots a 3 ⊣⊢ (∃ w, sv a w) ∗ (∃ w, sv b w) ∗ (∃ w, sv c w) := by
  subst hb hc
  simp only [slots]
  rw [show a + 8 + 8 = a + 16 by bv_omega]
  constructor
  · iintro ⟨A, B, C, -⟩; iframe
  · iintro ⟨A, B, C⟩; iframe

omit HG in
theorem cp_w4 {a b c d : Addr} (hb : b = a + 8) (hc : c = a + 16) (hd : d = a + 24) :
    slots a 4 ⊣⊢ (∃ w, sv a w) ∗ (∃ w, sv b w) ∗ (∃ w, sv c w) ∗ (∃ w, sv d w) := by
  subst hb hc hd
  simp only [slots]
  rw [show a + 8 + 8 = a + 16 by bv_omega, show a + 16 + 8 = a + 24 by bv_omega]
  constructor
  · iintro ⟨A, B, C, D, -⟩; iframe
  · iintro ⟨A, B, C, D⟩; iframe

omit HG in
theorem cp_w6 {a b c d e g : Addr} (hb : b = a + 8) (hc : c = a + 16) (hd : d = a + 24)
    (he : e = a + 32) (hg : g = a + 40) :
    slots a 6 ⊣⊢ (∃ w, sv a w) ∗ (∃ w, sv b w) ∗ (∃ w, sv c w) ∗ (∃ w, sv d w) ∗ (∃ w, sv e w) ∗
      (∃ w, sv g w) := by
  subst hb hc hd he hg
  simp only [slots]
  rw [show a + 8 + 8 = a + 16 by bv_omega, show a + 16 + 8 = a + 24 by bv_omega,
    show a + 24 + 8 = a + 32 by bv_omega, show a + 32 + 8 = a + 40 by bv_omega]
  constructor
  · iintro ⟨A, B, C, D, E, F, -⟩; iframe
  · iintro ⟨A, B, C, D, E, F⟩; iframe

omit HG in
theorem slots_at {a b : Addr} (h : a = b) (k : Nat) : slots a k ⊢ slots b k := h ▸ .rfl

theorem cp_s1 (a : Addr) : slots a 1 ⊣⊢ ∃ w, sv a w :=
  ⟨fd_s1e, exists_elim fun _ => fd_s1⟩

/-- A word as two halves. -/
theorem cp_halves {a b : Addr} (hb : b = a + 4#64) :
    slots a 1 ⊣⊢ (∃ w : BitVec 32, ptsN a (.own 1) rwPerm 4 w) ∗
      (∃ w : BitVec 32, ptsN b (.own 1) rwPerm 4 w) := by
  subst hb
  constructor
  · iintro H
    ihave ⟨%w, H⟩ := fd_s1e $$ H
    ihave ⟨A, B⟩ := cs_split8 _ _ $$ H
    isplitl [A]; · iexists _; iexact A
    iexists _; iexact B
  · iintro ⟨⟨%u, A⟩, ⟨%w, B⟩⟩
    ihave A := fs_pany $$ A
    ihave H := fs_papp (a := a) (b := a + 4#64) 4 4 rfl $$ [A B]; · iframe
    iapply fs_any_slots 1 rfl $$ H

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A zeroed `FnState` (but for `last_op = prev_op = -1` and `top_level = b`) is a fresh one. -/
theorem fs_init_b (s : Addr) (k : Nat) (b : BitVec 8) :
    bytesAt (s + 16#64) rwPerm (List.replicate 24652 0) ∗ ptsN (s + 24668#64) (.own 1) rwPerm 1 b ∗
      bytesAt (s + 24669#64) rwPerm (List.replicate 11 0) ∗
      ptsN (s + 24680#64) (.own 1) rwPerm 8 18446744073709551615#64 ∗
      bytesAt (s + 24688#64) rwPerm (List.replicate 24 0) ⊢
    emAt s (e0 k) ∗ csAt s [] 0 ∗ lcAt s [] 0 ∗ tlAt s b ∗ lpAt s [] ∗ fsPad s := by
  iintro ⟨Z, F668, Z3, M, Z2⟩
  ihave ⟨F16, Z⟩ := zcut (a := s + 16#64) (b := s + 24#64) 8 24644 (by bv_omega) $$ Z
  ihave ⟨F24, Z⟩ := zcut (a := s + 24#64) (b := s + 28#64) 4 24640 (by bv_omega) $$ Z
  ihave ⟨F28, Z⟩ := zcut (a := s + 28#64) (b := s + 32#64) 4 24636 (by bv_omega) $$ Z
  ihave ⟨F32, Z⟩ := zcut (a := s + 32#64) (b := s + 40#64) 8 24628 (by bv_omega) $$ Z
  ihave ⟨F40, Z⟩ := zcut (a := s + 40#64) (b := s + 48#64) 8 24620 (by bv_omega) $$ Z
  ihave ⟨F48, Z⟩ := zcut (a := s + 48#64) (b := s + 52#64) 4 24616 (by bv_omega) $$ Z
  ihave ⟨F52, Z⟩ := zcut (a := s + 52#64) (b := s + 56#64) 4 24612 (by bv_omega) $$ Z
  ihave ⟨F56, Z⟩ := zcut (a := s + 56#64) (b := s + 57#64) 1 24611 (by bv_omega) $$ Z
  ihave ⟨P57, Z⟩ := zcut (a := s + 57#64) (b := s + 64#64) 7 24604 (by bv_omega) $$ Z
  ihave ⟨F64, Z⟩ := zcut (a := s + 64#64) (b := s + 72#64) 8 24596 (by bv_omega) $$ Z
  ihave ⟨F72, Z⟩ := zcut (a := s + 72#64) (b := s + 76#64) 4 24592 (by bv_omega) $$ Z
  ihave ⟨F76, Z⟩ := zcut (a := s + 76#64) (b := s + 80#64) 4 24588 (by bv_omega) $$ Z
  ihave ⟨ZL, Z⟩ := (zeros_split (a := s + 80#64) (b := s + 24656#64) 24588 24576 (by omega)
    (by bv_omega)).1 $$ Z
  ihave ⟨F656, Z⟩ := zcut (a := s + 24656#64) (b := s + 24660#64) 4 8 (by bv_omega) $$ Z
  ihave ⟨F660, Z⟩ := zcut (a := s + 24660#64) (b := s + 24664#64) 4 4 (by bv_omega) $$ Z
  ihave F664 := zeros_ptsN 4 $$ Z
  ihave ⟨P669, Z3⟩ := zcut (a := s + 24669#64) (b := s + 24672#64) 3 8 (by bv_omega) $$ Z3
  ihave F672 := zeros_ptsN 8 $$ Z3
  ihave ⟨F688, Z2⟩ := zcut (a := s + 24688#64) (b := s + 24692#64) 4 20 (by bv_omega) $$ Z2
  ihave ⟨P692, Z2⟩ := zcut (a := s + 24692#64) (b := s + 24696#64) 4 16 (by bv_omega) $$ Z2
  ihave ⟨I0, Z2⟩ := zcut (a := s + 24696#64) (b := s + 24704#64) 8 8 (by bv_omega) $$ Z2
  ihave ⟨I8, I12⟩ := zcut (a := s + 24704#64) (b := s + 24708#64) 4 4 (by bv_omega) $$ Z2
  ihave I12 := zeros_ptsN 4 $$ I12
  ihave ⟨M0, M4⟩ := cs_split8 _ _ $$ M
  ihave ZL := zeros_slots 3072 _ $$ ZL
  isplitl [F16 F24 F28 F32 F40 F48 F52 F56 M0 M4 F688]
  · unfold emAt bufAt
    isplitr; · ipureintro; simp [e0]
    isplitl [F16 F24 F28 F32 F40]
    · iexists 0, 0, 0, 0
      isplitr; · ipureintro; simp [e0]
      isplitl [F16]; · iexact F16
      isplitl [F24]; · iapply ptsN_cong rfl (by rfl) $$ F24
      isplitl [F28]; · iapply ptsN_cong rfl (by rfl) $$ F28
      isplitl [F32]; · iexact F32
      isplitl [F40]; · iexact F40
      isplitl; · iapply gbuf_nil0' rfl rfl (by simp [e0])
      isplitl; · iapply gbuf_nil0' rfl rfl (by simp [e0, halfsBytes])
      iapply gbuf_nil0' rfl rfl (by simp [e0])
    isplitl [F48]; · iapply ptsN_cong rfl (by rfl) $$ F48
    isplitl [F52]; · iapply ptsN_cong rfl (by rfl) $$ F52
    isplitl [F56]; · iapply ptsN_cong rfl (by rfl) $$ F56
    isplitl [M0]; · iapply ptsN_cong rfl (by simp only [e0]; decide) $$ M0
    isplitl [M4]; · iapply ptsN_cong (by bv_omega) (by simp only [e0]; decide) $$ M4
    iapply ptsN_cong rfl (by rfl) $$ F688
  isplitl [F64 F72 F76 I0 I8 I12]
  · unfold csAt
    isplitr [I0 I8 I12]
    rotate_left
    · unfold icTab; iexists 0, 0, []
      isplitr; · ipureintro; simp
      isplitl [I0]; · iexact I0
      isplitl [I8]; · iapply ptsN_cong rfl (by rfl) $$ I8
      isplitl [I12]; · iapply ptsN_cong rfl (by rfl) $$ I12
      isplitl
      · iapply gbuf_nil0' rfl rfl (by simp [icsBytes])
      · imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
    unfold csAt0
    iexists 0, 0
    isplitr; · ipureintro; simp
    isplitl [F64]; · iexact F64
    isplitl [F72]; · iapply ptsN_cong rfl (by rfl) $$ F72
    isplitl [F76]; · iapply ptsN_cong rfl (by rfl) $$ F76
    isplitl; · iapply gbuf_nil0' rfl rfl (by simp [wordsBytes])
    imodintro; simp; ipureintro; trivial
  isplitl [ZL F656 F660 F664]
  · unfold lcAt
    isplitr; · ipureintro; simp [LocOk]
    isplitr; · simp [locArr]; ipureintro; trivial
    isplitl [ZL]; · iapply slots_mvk (by simp [lcE]) rfl $$ ZL
    isplitl [F656]; · iapply ptsN_cong rfl (by rfl) $$ F656
    isplitl [F660]; · iapply ptsN_cong rfl (by rfl) $$ F660
    isplitl [F664]; · iexists _; iexact F664
    imodintro; simp; ipureintro; trivial
  isplitl [F668]; · iexact F668
  isplitl [F672]
  · unfold lpAt lpChain; iexists 0; iframe F672; ipureintro; rfl
  unfold fsPad
  ihave P57 := fs_pany $$ P57
  ihave P669 := fs_pany $$ P669
  ihave P692 := fs_pany $$ P692
  iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- `compile_program`'s frame, field by field (`c` is the `Compiler`, `X - 24960` the token
buffer, `X - 24760` the `FnState`). -/
theorem cp_whole {X c : Addr} (hX : 24992 ≤ X.toNat) (hc : c = X - 24904) :
    slots (X - 24992) 3124 ⊣⊢
      (∃ w, sv (X - 24992) w) ∗ (∃ w, sv (X - 24984) w) ∗ (∃ w, sv (X - 24976) w) ∗
      (∃ w, sv (X - 24968) w) ∗ tokW (X - 24960) ∗ slots (X - 24912) 1 ∗
      (∃ w, sv c w) ∗ (∃ w, sv (c + 8#64) w) ∗ (∃ w, sv (c + 16#64) w) ∗
      (∃ w : BitVec 32, ptsN (c + 24#64) (.own 1) rwPerm 4 w) ∗
      (∃ w : BitVec 32, ptsN (c + 28#64) (.own 1) rwPerm 4 w) ∗
      tokW (c + 32#64) ∗ tokW (c + 80#64) ∗ (∃ w, sv (c + 128#64) w) ∗
      (∃ w : BitVec 32, ptsN (c + 136#64) (.own 1) rwPerm 4 w) ∗
      (∃ w : BitVec 32, ptsN (c + 140#64) (.own 1) rwPerm 4 w) ∗
      slots (X - 24760) 3089 ∗
      (∃ w, sv (X - 48) w) ∗ (∃ w, sv (X - 40) w) ∗ (∃ w, sv (X - 32) w) ∗
      (∃ w, sv (X - 24) w) ∗ (∃ w, sv (X - 16) w) ∗ (∃ w, sv (X - 8) w) := by
  subst hc
  constructor
  · iintro H
    ihave ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := (cp_frame hX).1 $$ H
    ihave ⟨A0, A1, A2, A3⟩ := (cp_w4 (a := X - 24992) (b := X - 24984) (c := X - 24976)
      (d := X - 24968) (by bv_omega) (by bv_omega) (by bv_omega)).1 $$ H0
    ihave H1 := (slots_tokW _).1 $$ H1
    ihave ⟨C0, C1, C2⟩ := (cp_w3 (a := X - 24904) (b := X - 24904 + 8#64) (c := X - 24904 + 16#64)
      (by bv_omega) (by bv_omega)).1 $$ H3
    ihave H4 := slots_at (a := X - 24880) (b := X - 24904 + 24#64) (by bv_omega) 1 $$ H4
    ihave ⟨D0, D1⟩ := (cp_halves (a := X - 24904 + 24#64) (b := X - 24904 + 28#64)
      (by bv_omega)).1 $$ H4
    ihave H5 := slots_at (a := X - 24872) (b := X - 24904 + 32#64) (by bv_omega) 6 $$ H5
    ihave H5 := (slots_tokW _).1 $$ H5
    ihave H6 := slots_at (a := X - 24824) (b := X - 24904 + 80#64) (by bv_omega) 6 $$ H6
    ihave H6 := (slots_tokW _).1 $$ H6
    ihave H7 := slots_at (a := X - 24776) (b := X - 24904 + 128#64) (by bv_omega) 1 $$ H7
    ihave H7 := (cp_s1 _).1 $$ H7
    ihave H8 := slots_at (a := X - 24768) (b := X - 24904 + 136#64) (by bv_omega) 1 $$ H8
    ihave ⟨E0, E1⟩ := (cp_halves (a := X - 24904 + 136#64) (b := X - 24904 + 140#64)
      (by bv_omega)).1 $$ H8
    ihave ⟨⟨%w0, F0⟩, ⟨%w1, F1⟩, ⟨%w2, F2⟩, ⟨%w3, F3⟩, ⟨%w4, F4⟩, ⟨%w5, F5⟩⟩ := (cp_w6 (a := X - 48) (b := X - 40) (c := X - 32) (d := X - 24)
      (e := X - 16) (g := X - 8) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
      (by bv_omega)).1 $$ H10
    iframe
  · iintro ⟨A0, A1, A2, A3, H1, H2, C0, C1, C2, D0, D1, H5, H6, H7, E0, E1, H9, F0, F1, F2, F3, F4,
      F5⟩
    iapply (cp_frame hX).2
    isplitl [A0 A1 A2 A3]
    · iapply (cp_w4 (a := X - 24992) (b := X - 24984) (c := X - 24976)
        (d := X - 24968) (by bv_omega) (by bv_omega) (by bv_omega)).2; iframe
    isplitl [H1]; · iapply (slots_tokW _).2; iexact H1
    isplitl [H2]; · iexact H2
    isplitl [C0 C1 C2]
    · iapply (cp_w3 (a := X - 24904) (b := X - 24904 + 8#64) (c := X - 24904 + 16#64)
        (by bv_omega) (by bv_omega)).2; iframe
    isplitl [D0 D1]
    · iapply slots_at (a := X - 24904 + 24#64) (b := X - 24880) (by bv_omega) 1
      iapply (cp_halves (a := X - 24904 + 24#64) (b := X - 24904 + 28#64) (by bv_omega)).2; iframe
    isplitl [H5]
    · iapply slots_at (a := X - 24904 + 32#64) (b := X - 24872) (by bv_omega) 6
      iapply (slots_tokW _).2; iexact H5
    isplitl [H6]
    · iapply slots_at (a := X - 24904 + 80#64) (b := X - 24824) (by bv_omega) 6
      iapply (slots_tokW _).2; iexact H6
    isplitl [H7]
    · iapply slots_at (a := X - 24904 + 128#64) (b := X - 24776) (by bv_omega) 1
      iapply (cp_s1 _).2; iexact H7
    isplitl [E0 E1]
    · iapply slots_at (a := X - 24904 + 136#64) (b := X - 24768) (by bv_omega) 1
      iapply (cp_halves (a := X - 24904 + 136#64) (b := X - 24904 + 140#64) (by bv_omega)).2; iframe
    isplitl [H9]; · iexact H9
    iapply (cp_w6 (a := X - 48) (b := X - 40) (c := X - 32) (d := X - 24)
      (e := X - 16) (g := X - 8) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
      (by bv_omega)).2; iframe

/-- `compile_program`'s continuation (from `CP`). -/
abbrev cpK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗ □ valOk (objTag ||| x' 10) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * cpW)) cpW -∗ rtWorld -∗ globalsInv -∗ joinSt 0 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- The frame of `compile_program` that its body leaves alone: the saved registers, the
pointer slots `0(sp)..24(sp)`, the paddings, the `FnState`'s link and `Function` and the stack
below. -/
abbrev cpB (x f : Nat → BitVec 64) (Φ : Byte → IP) (p : Addr) : IP :=
  iprop(sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1) ∗
    sv (x 2 - 24992) (x 2 - 24624) ∗ sv (x 2 - 24984) (x 2 - 24904) ∗
    sv (x 2 - 24976) (x 2 - 24960) ∗ sv (x 2 - 24968) (x 2 - 24760) ∗ slots (x 2 - 24912) 1 ∗
    (∃ w : BitVec 32, ptsN (x 2 - 24904 + 28#64) (.own 1) rwPerm 4 w) ∗
    (∃ w : BitVec 32, ptsN (x 2 - 24904 + 140#64) (.own 1) rwPerm 4 w) ∗
    (∃ w, sv (x 2 - 24760) w) ∗ ptsN (x 2 - 24760 + 8#64) (.own 1) rwPerm 8 p ∗
    fnFresh p &"<main>"#64 0 ∗ fsPad (x 2 - 24760) ∗ cpLo x ∗ cpK x f Φ)

/-- What the body of `compile_program` carries besides the parser state. -/
abbrev cpR (x f : Nat → BitVec 64) (Φ : Byte → IP) (p : Addr) : IP :=
  iprop(cpB x f Φ p ∗ tokW (x 2 - 24960) ∗ tlAt (x 2 - 24760) 1#8 ∗ lpAt (x 2 - 24760) [] ∗
    cxX (x 2 - 24904) ∗ rtWorld ∗ globalsInv ∗ cpVarsF (x 11) ∗ nestAt (x 2 - 24904) 0)

section cp
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fn : List Byte} {bs : List Byte}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * cpW ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40004430`: `finish_function(c)` and return the function. -/
theorem cp_exit {v g : Nat → BitVec 64} {p : Addr} {e : Em} {ls : List Loc} (R : CR x v)
    (hF : FKeep f g) (hI : e.Inv []) :
    ⊢ □ cCtx pm (x 11) fn -∗ □ Φ 1 -∗ cpR x f Φ p -∗ pSt (x 2 - 24904) (x 10) bs (x 2 - 24760) e ls -∗
      WP (AExpr.run ⟨&compile_program+0x228#64, v, g⟩) {{ Φ }} := by
  obtain ⟨hR, h2⟩ := R
  have hX : 24992 ≤ (x 2).toNat := by unfold cpW at hsl; omega
  iintro #HC #HΦ ⟨⟨R48, R40, R32, R24, R16, R8, P0, P8, P16, P24, U, H28, H140, ⟨%a0, F0⟩, Fp, Hfn,
    Hpad, Hlo, K⟩, H6, HTl, HLp, HX, HW, HG, HV, HN⟩ HP
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave ⟨HT, Hfs, HE, ⟨%cs, %hcs, Hcs⟩, Hlc⟩ := pSt_eq.1 $$ HP
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have uA : Clobbers x u cpL := by rw [← hu]; eclobu hR
  have u2 : u 2 = x 2 - 24992 := by rw [← hu]; sl_simp; exact h2
  have u10 : u 10 = x 2 - 24904 := by rw [← hu]; sl_simp; rw [h2]; bv_omega
  ihave ⟨Hlo, Hs⟩ := (cp_carve (x := x) ffW (by unfold cpW ffW; omega) hsl).1 $$ Hlo
  iapply finish_function_spec (x := u) (f := g) (s := x 2 - 24760) (np := 0)
    (by rw [uA 0 (by decide)]; exact hx0) (by rw [uA 3 (by decide)]; exact hgp)
    (by rw [u2]; bv_omega) (by rw [u2]; unfold ffW; unfold cpW at hsl; bv_omega)
    (by rw [u10]; bv_omega) (by bv_omega) hI hcs (Nat.zero_le _) $$ HC HΦ HV [Hs] HW HG [Hfs] Fp HE
    Hcs Hlc Hfn [R48 R40 R32 R24 R16 R8 P0 P8 P16 P24 U H28 H140 F0 Hpad Hlo K H6 HTl HLp HX HN HT]
  · rw [u2]; iexact Hs
  · rw [u10]; iexact Hfs
  iintro %x' %g2 %⟨hc', hg2, hx10⟩ #Hv Hs HW HG HV Hfs Hp Hl Hsh
  rw [show u 1 &&& 18446744073709551614#64 = &compile_program+0x248#64 by rw [← hu]; sl_simp]
  have x'2 : x' 2 = x 2 - 24992 := by rw [hc' 2 (by decide)]; exact u2
  have x'A : Clobbers x x' cpL := uA.trans (hc'.mono fun j hj => by unfold cpL; simp [hj])
  sl_step Hc
  sl_step Hc
  sl_step Hc with R8
  all_goals try (rw [x'2]; bv_omega)
  sl_step Hc with R16
  all_goals try (rw [x'2]; bv_omega)
  sl_step Hc with R24
  all_goals try (rw [x'2]; bv_omega)
  sl_step Hc with R32
  all_goals try (rw [x'2]; bv_omega)
  sl_step Hc with R40
  all_goals try (rw [x'2]; bv_omega)
  sl_step Hc with R48
  all_goals try (rw [x'2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hC : Clobbers x w callerSaved := by
    have hA : Clobbers x w cpL := by rw [← hw]; eclobu x'A
    refine clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix hA ?_) ?_) ?_) ?_)
      ?_) ?_) ?_ <;> rw [← hw] <;> sl_simp
    rw [x'2]; bv_omega
  have w10 : w 10 = p := by rw [← hw]; sl_simp; exact hx10
  ihave HS := fs_fin $$ [F0 Hp Hsh Hl HTl HLp Hpad]
  · iframe
  ihave Hlo := (cp_carve (x := x) ffW (by unfold cpW ffW; omega) hsl).2 $$ [Hlo Hs]
  · iframe Hlo; rw [u2] at *; iexact Hs
  ihave ⟨⟨%a8, L8⟩, ⟨%a24, L24⟩, T32, T80⟩ := cTk_own $$ HT
  ihave ⟨⟨%c0, X0⟩, ⟨%c16, X16⟩⟩ := (show cxX (x 2 - 24904) ⊢ iprop((∃ a : Addr,
    ptsN (x 2 - 24904) (.own 1) rwPerm 8 a) ∗ ∃ b : Addr, ptsN (x 2 - 24904 + 16#64) (.own 1) rwPerm 8 b)
    from .rfl) $$ HX
  ihave Hw := (cp_whole (X := x 2) (c := x 2 - 24904) hX rfl).2 $$ [P0 P8 P16 P24 H6 U X0 L8 X16 L24
    H28 T32 T80 Hfs HN H140 HS R48 R40 R32 R24 R16 R8]
  · rw [u10] at *
    isplitl [P0]; · iexists _; iexact P0
    isplitl [P8]; · iexists _; iexact P8
    isplitl [P16]; · iexists _; iexact P16
    isplitl [P24]; · iexists _; iexact P24
    isplitl [H6]; · iexact H6
    isplitl [U]; · iexact U
    isplitl [X0]; · iexists _; iexact X0
    isplitl [L8]; · iexists _; iexact L8
    isplitl [X16]; · iexists _; iexact X16
    isplitl [L24]; · iexists _; iexact L24
    isplitl [H28]; · iexact H28
    isplitl [T32]; · iexact T32
    isplitl [T80]; · iexact T80
    isplitl [Hfs]; · iexists _; iexact Hfs
    isplitl [HN]; · iexists _; iexact HN
    isplitl [H140]; · iexact H140
    isplitl [HS]; · iexact HS
    isplitl [R48]; · iexists _; iexact R48
    isplitl [R40]; · iexists _; iexact R40
    isplitl [R32]; · iexists _; iexact R32
    isplitl [R24]; · iexists _; iexact R24
    isplitl [R16]; · iexists _; iexact R16
    iexists _; iexact R8
  ihave Hs := (cp_split hsl).2 $$ [Hlo Hw]
  · iframe
  ihave ⟨-, -, HJ⟩ := (show cpVarsF (x 11) ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 (x 11) ∗
    (∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) ∗ joinSt 0) from .rfl) $$ HV
  iapply K $$ %w %g2 %⟨hC, hF.trans hg2⟩ [Hv] Hs HW HG HJ
  rw [w10]; iexact Hv

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `400043f8`: the top-level loop (the Löb hypothesis): one more statement at nesting `1`. -/
theorem cp_loop {p : Addr} (hbs : bs.length ≤ 2 ^ 30) (hs1 : 0 < (x 10).toNat)
    (hs2 : (x 10).toNat + bs.length < 2 ^ 64) :
    ⊢ STI -∗ □ cCtx pm (x 11) fn -∗ □ Φ 1 -∗ □ cstrQ (x 10) .discard rwPerm bs -∗
      ∀ (v g : Nat → BitVec 64) (e : Em) (ls : List Loc),
      ⌜CR x v ∧ v 8 = 1000#64 ∧ v 15 = 0#64 ∧ FKeep f g ∧ e.Inv []⌝ -∗
      cpR x f Φ p -∗ pSt (x 2 - 24904) (x 10) bs (x 2 - 24760) e ls -∗
      WP (AExpr.run ⟨&compile_program+0x1f0#64, v, g⟩) {{ Φ }} := by
  have hX : 24992 ≤ (x 2).toNat := by unfold cpW at hsl; omega
  have hle := stW_le 1 1#8
  unfold STI
  iintro #HS #HC #HΦ #Hb
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  iloeb as IH
  iintro %v %g %e %ls %⟨R, h8, h15, hF, hI⟩
    ⟨⟨R48, R40, R32, R24, R16, R8, P0, P8, P16, P24, U, H28, H140, F0, Fp, Hfn,
    Hpad, Hlo, K⟩, H6, HTl, HLp, HX, HW, HG, HV, HN⟩ HP
  have R0 := R
  obtain ⟨hR, h2⟩ := R0
  sl_step Hc with P0
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_step Hc with HN
  all_goals try (rw [h2]; bv_omega)
  all_goals try bv_omega
  sl_step Hc
  sl_cases hb
  · exfalso; revert hb; rw [h8, h15]; decide
  sl_step Hc with P8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc
  sl_regs y hy
  have Ry : CR x y := ⟨by rw [← hy]; eclobu hR, by rw [← hy]; sl_simp; exact h2⟩
  have y10 : y 10 = x 2 - 24904 := by rw [← hy]; sl_simp
  have y2 := Ry.2
  have hEy : pEnv y (x 10) bs (x 2 - 24760) (stW 1 1#8) :=
    ⟨Ry.r0 hx0, Ry.r3 hgp, by rw [y2]; bv_omega, by rw [y2]; unfold cpW at hsl; bv_omega,
      by rw [y10]; bv_omega, by bv_omega, hbs, hs1, hs2⟩
  ihave ⟨Hlo, Hs⟩ := (cp_carve (x := x) (stW 1 1#8) (by unfold cpW; omega) hsl).1 $$ Hlo
  iapply HS $$ %y %g %Φ %pm %(x 11) %fn %(x 10) %bs %(x 2 - 24760) %e %([] : List (Nat × Nat))
    %([] : List Lp) %ls %1 %1#8 %⟨hEy, by omega, by simpa [chOpn] using hI, fun _ h => nomatch h⟩
    HC HΦ Hb [Hs] HW HG HV [HP] [HN] HTl HLp [HX]
    [R48 R40 R32 R24 R16 R8 P0 P8 P16 P24 U H28 H140 F0 Fp Hfn Hpad Hlo K H6]
  · rw [y2]; iexact Hs
  · rw [y10]; iexact HP
  · rw [y10]; iapply ptsN_cong (by bv_omega) (by rw [h15]; decide) $$ HN
  · rw [y10]; iexact HX
  iintro %w %g' %e2 %ls2 %L2 %⟨hc, hg, hok2⟩ Hs HW HG HV HP HN HTl HLp HX
  rw [y10, y2]
  rw [show y 1 &&& 18446744073709551614#64 = &compile_program+0x208#64 by rw [← hy]; sl_simp]
  have Rw := Ry.cs hc
  have hL2 : L2 = [] := List.map_eq_nil_iff.1 hok2.2.2.2
  subst hL2
  have hI2 : e2.Inv [] := by simpa [chOpn] using hok2.2.2.1
  have hF' := hF.trans hg
  ihave Hlo := (cp_carve (x := x) (stW 1 1#8) (by unfold cpW; omega) hsl).2 $$ [Hlo Hs]
  · iframe
  ihave ⟨%k, %l, %off, %hoff, Kk, Kp, Kl, W⟩ := pSt_tk $$ HP
  sl_step Hc with P0
  all_goals try (first | exact Rw.2 | (rw [Rw.2]; bv_omega))
  sl_step Hc with P0
  all_goals try (first | exact Rw.2 | (rw [Rw.2]; bv_omega))
  sl_step Hc with P0
  all_goals try (first | exact Rw.2 | (rw [Rw.2]; bv_omega))
  sl_step Hc with HN
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  ihave HP := W $$ Kk Kp Kl
  ihave HN : nestAt (x 2 - 24904) 0 $$ [HN]
  · iapply ptsN_cong rfl (by decide) $$ HN
  sl_step Hc
  sl_cases h1
  · sl_regs z hz
    have hcz : Clobbers w z callerSaved := by
      rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w callerSaved)
    have z8 : z 8 = 1000#64 := by
      rw [hcz 8 (by decide), hc 8 (by decide), ← hy]; sl_simp; exact h8
    have z15 : z 15 = 0#64 := by rw [← hz]; sl_simp <;> decide
    iapply IH $$ %z %g' %e2 %ls2 %⟨Rw.cs hcz, z8, z15, hF', hI2⟩
      [R48 R40 R32 R24 R16 R8 P0 P8 P16 P24 U H28 H140 F0 Fp Hfn Hpad Hlo K H6 HTl HLp HX HW HG HV HN] HP
    simp only [cpR, cpB]; iframe
  sl_regs z hz
  have hcz : Clobbers w z callerSaved := by
    rw [← hz]; eclobu (fun _ _ => rfl : Clobbers w w callerSaved)
  iapply cp_exit hx0 hgp hsp hsl (p := p) (Rw.cs hcz) hF' hI2 $$ HC HΦ
    [R48 R40 R32 R24 R16 R8 P0 P8 P16 P24 U H28 H140 F0 Fp Hfn Hpad Hlo K H6 HTl HLp HX HW HG HV HN] HP
  simp only [cpR, cpB]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40004334`: `c->fs = &fs`, the two `advance(c)`s, `cur_line`, and the loop (or the end). -/
theorem cp_4334 {v g : Nat → BitVec 64} {p : Addr} {e : Em} {ls : List Loc} (R : CR x v)
    (hF : FKeep f g) (hI : e.Inv []) (hbs : bs.length ≤ 2 ^ 30) (hs1 : 0 < (x 10).toNat)
    (hs2 : (x 10).toNat + bs.length < 2 ^ 64) :
    ⊢ STI -∗ □ cCtx pm (x 11) fn -∗ □ Φ 1 -∗ □ cstrQ (x 10) .discard rwPerm bs -∗ cpR x f Φ p -∗
      lxAt (x 2 - 24904) (x 10) bs 0 1#32 -∗ tokW (x 2 - 24904 + 32#64) -∗
      tokW (x 2 - 24904 + 80#64) -∗ (∃ w, sv (x 2 - 24904 + 128#64) w) -∗ emAt (x 2 - 24760) e -∗
      (∃ cs, ⌜e.nconsts = cs.length⌝ ∗ csAt (x 2 - 24760) cs e.nics) -∗ lcAt (x 2 - 24760) ls e.nlocals -∗
      WP (AExpr.run ⟨&compile_program+0x12c#64, v, g⟩) {{ Φ }} := by
  have R0 := R
  obtain ⟨hR, h2⟩ := R0
  have hX : 24992 ≤ (x 2).toNat := by unfold cpW at hsl; omega
  have hX2 : 16000000 ≤ (x 2).toNat := by unfold cpW at hsl; omega
  iintro #HS #HC #HΦ #Hb ⟨⟨R48, R40, R32, R24, R16, R8, P0, P8, P16, P24, U, H28, H140, F0, Fp, Hfn,
    Hpad, Hlo, K⟩, H6, HTl, HLp, HX, HW, HG, HV, HN⟩ HL
    ⟨%c0, %c1, %c2, %c3, %c4, %c5, C0, C1, C2, C3, C4, C5⟩
    ⟨%d0, %d1, %d2, %d3, %d4, %d5, D0, D1, D2, D3, D4, D5⟩ ⟨%a, F128⟩ HE HCs HLc
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  sl_step Hc with P8
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with P0
  all_goals try (first | exact h2 | (rw [h2]; bv_omega))
  sl_step Hc with P24
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with P16
  all_goals try (rw [h2]; bv_omega)
  sl_step Hc with F128
  all_goals try bv_omega
  sl_step Hc
  sl_regs u hu
  have Ru : CR x u := ⟨by rw [← hu]; eclobu hR, by rw [← hu]; sl_simp; exact h2⟩
  have u10 : u 10 = x 2 - 24960 := by rw [← hu]; sl_simp
  have u11 : u 11 = x 2 - 24904 := by rw [← hu]; sl_simp
  have u1 : u 1 = &compile_program+0x144#64 := by rw [← hu]; sl_simp
  have u2 := Ru.2
  ihave ⟨Hlo, Hs⟩ := (cp_carve (x := x) 192 (by unfold cpW; omega) hsl).1 $$ Hlo
  iapply lex_spec (x := u) (f := g) (Ru.r0 hx0) (Ru.r3 hgp) (by rw [u2]; bv_omega)
    (by rw [u2]; bv_omega) (by rw [u10]; bv_omega) (by rw [u11]; bv_omega) hbs (o := 0)
    (ln := 1#32) $$ HC HΦ Hb
    [R48 R40 R32 R24 R16 R8 P0 P8 P16 P24 U H28 H140 F0 Fp Hfn Hpad Hlo K HTl HLp HX HG HN
      C0 C1 C2 C3 C4 C5 D0 D1 D2 D3 D4 D5 F128 HE HCs HLc] [Hs] [H6] HV HW [HL]
  rotate_left
  · rw [u2]; iexact Hs
  · rw [u10]; iexact H6
  · rw [u11]; iexact HL
  simp only [lexK]
  rw [u1, u10, u11, u2]
  iintro %x' %f' %o %ln %tk %⟨hc', hf', h10'⟩ Hs HW HV HL HT
  rw [show (&compile_program+0x144#64 &&& 18446744073709551614#64 : BitVec 64) = &compile_program+0x144#64 by decide]
  have Rx := Ru.cs hc'
  ihave ⟨%htk, T0, T1, T2, T3, T4, T5, TD⟩ := tokAt_eq.1 $$ HT
  sl_step Hc with P0
  all_goals try (first | exact Rx.2 | (rw [Rx.2]; bv_omega))
  sl_step Hc with P0
  all_goals try (first | exact Rx.2 | (rw [Rx.2]; bv_omega))
  sl_step Hc with P8
  all_goals try (rw [Rx.2]; bv_omega)
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc with P16
  all_goals try (rw [Rx.2]; bv_omega)
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs w hw
  have Rw : CR x w := ⟨by rw [← hw]; eclobu Rx.1, by rw [← hw]; sl_simp; exact Rx.2⟩
  have w10 : w 10 = x 2 - 24960 := by rw [← hw]; sl_simp
  have w11 : w 11 = x 2 - 24904 := by rw [← hw]; sl_simp
  have w1 : w 1 = &compile_program+0x1a0#64 := by rw [← hw]; sl_simp
  have w2 := Rw.2
  iapply lex_spec (x := w) (f := f') (Rw.r0 hx0) (Rw.r3 hgp) (by rw [w2]; bv_omega)
    (by rw [w2]; bv_omega) (by rw [w10]; bv_omega) (by rw [w11]; bv_omega) hbs (o := o)
    (ln := ln) $$ HC HΦ Hb
    [R48 R40 R32 R24 R16 R8 P0 P8 P16 P24 U H28 H140 F0 Fp Hfn Hpad Hlo K HTl HLp HX HG HN
      C0 C1 C2 C3 C4 C5 D0 D1 D2 D3 D4 D5 F128 HE HCs HLc TD] [Hs] [T0 T1 T2 T3 T4 T5] HV HW [HL]
  rotate_left
  · rw [w2]; iexact Hs
  · rw [w10]; iexists _, _, _, _, _, _; iframe
  · rw [w11]; iexact HL
  simp only [lexK]
  rw [w1, w10, w11, w2]
  iintro %x'' %f'' %o2 %ln2 %tk2 %⟨hc'', hf'', h10''⟩ Hs HW HV HL HT
  rw [show (&compile_program+0x1a0#64 &&& 18446744073709551614#64 : BitVec 64) = &compile_program+0x1a0#64 by decide]
  have Ry := Rw.cs hc''
  ihave ⟨%htk2, N0, N1, N2, N3, N4, N5, ND⟩ := tokAt_eq.1 $$ HT
  ihave ⟨Hfa, ⟨%wl, Hl⟩, HJ0⟩ := (show cpVarsF (x 11) ⊢ iprop(ptsN &cur_filename#64 (.own 1) rwPerm 8 (x 11) ∗
    (∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w) ∗ joinSt 0) from .rfl) $$ HV
  ihave ⟨C2a, C2b⟩ := cs_split8 _ _ $$ C2
  ihave ⟨C0a, C0b⟩ := cs_split8 _ _ $$ C0
  sl_step Hc with P0
  all_goals try (first | exact Ry.2 | (rw [Ry.2]; bv_omega))
  sl_step Hc with P0
  all_goals try (first | exact Ry.2 | (rw [Ry.2]; bv_omega))
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc with Hl
  all_goals try (rw [Ry.r3 hgp]; rfl)
  ihave C2 := ptsN_join8 _ _ $$ [C2a C2b]
  · iframe
  ihave C0 := ptsN_join8 _ _ $$ [C0a C0b]
  · iframe
  ihave HP : pSt (x 2 - 24904) (x 10) bs (x 2 - 24760) e ls $$
    [HL C0 C1 C2 C3 C4 C5 TD D0 D1 D2 D3 D4 D5 ND F128 HE HCs HLc]
  · unfold pSt cTk; iframe HE HCs HLc
    isplitl [HL C0 C1 C2 C3 C4 C5 TD D0 D1 D2 D3 D4 D5 ND]
    · iexists o2, ln2, tk, tk2
      iframe HL
      isplitl [C0 C1 C2 C3 C4 C5 TD]
      · iapply tokAt_eq.2; isplitr; · ipureintro; exact htk
        iframe
      iapply tokAt_eq.2; isplitr; · ipureintro; exact htk2
      iframe
    iexact F128
  ihave HV : cpVarsF (x 11) $$ [Hfa Hl HJ0]
  · unfold cpVarsF; iframe Hfa HJ0; iexists _; iexact Hl
  ihave H6 : tokW (x 2 - 24960) $$ [N0 N1 N2 N3 N4 N5]
  · iexists _, _, _, _, _, _; iframe
  have hF' := (hF.trans hf').trans hf''
  ihave Hlo := (cp_carve (x := x) 192 (by unfold cpW; omega) hsl).2 $$ [Hlo Hs]
  · iframe
  sl_step Hc
  sl_cases h1
  · sl_regs z hz
    have hcz : Clobbers x'' z callerSaved := by
      rw [← hz]; eclobu (fun _ _ => rfl : Clobbers x'' x'' callerSaved)
    iapply cp_exit hx0 hgp hsp hsl (p := p) (Ry.cs hcz) hF' hI $$ HC HΦ
      [R48 R40 R32 R24 R16 R8 P0 P8 P16 P24 U H28 H140 F0 Fp Hfn Hpad Hlo K H6 HTl HLp HX HW HG HV HN] HP
    simp only [cpR, cpB]; iframe
  sl_step Hc with HN
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  have hcz : Clobbers x'' z cpL := by
    rw [← hz]; eclobu (fun _ _ => rfl : Clobbers x'' x'' cpL)
  have Rz : CR x z := ⟨Ry.1.trans hcz, by rw [← hz]; sl_simp; exact Ry.2⟩
  have z8 : z 8 = 1000#64 := by rw [← hz]; sl_simp; rw [Ry.r0 hx0]; decide
  have z15 : z 15 = 0#64 := by rw [← hz]; sl_simp <;> decide
  iapply cp_loop hx0 hgp hsp hsl (p := p) hbs hs1 hs2 $$ HS HC HΦ Hb %z %f''
    %e %ls %⟨Rz, z8, z15, hF', hI⟩
    [R48 R40 R32 R24 R16 R8 P0 P8 P16 P24 U H28 H140 F0 Fp Hfn Hpad Hlo K H6 HTl HLp HX HW HG HV HN] HP
  simp only [cpR, cpB]; iframe

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `40004298`: `xmalloc` and zero the `Function`, name it `<main>`, set up the `FnState`. -/
theorem cp_4298 {v g : Nat → BitVec 64} (R : CR x v) (hF : FKeep f g) (h20 : v 20 = 0x6000#64)
    (h8 : v 8 = 0x6088#64) (h19 : v 19 = 1#64) (hbs : bs.length ≤ 2 ^ 30) (hs1 : 0 < (x 10).toNat)
    (hs2 : (x 10).toNat + bs.length < 2 ^ 64) :
    ⊢ STI -∗ □ cCtx pm (x 11) fn -∗ □ Φ 1 -∗ □ cstrQ (x 10) .discard rwPerm bs -∗
      sv (x 2 - 48) (x 20) -∗ sv (x 2 - 40) (x 19) -∗ sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗
      sv (x 2 - 16) (x 8) -∗ sv (x 2 - 8) (x 1) -∗ sv (x 2 - 24992) (x 2 - 24624) -∗
      (∃ w, sv (x 2 - 24984) w) -∗ (∃ w, sv (x 2 - 24976) w) -∗ (∃ w, sv (x 2 - 24968) w) -∗
      slots (x 2 - 24912) 1 -∗
      (∃ w : BitVec 32, ptsN (x 2 - 24904 + 28#64) (.own 1) rwPerm 4 w) -∗
      (∃ w : BitVec 32, ptsN (x 2 - 24904 + 140#64) (.own 1) rwPerm 4 w) -∗
      tokW (x 2 - 24960) -∗ cxX (x 2 - 24904) -∗ lxAt (x 2 - 24904) (x 10) bs 0 1#32 -∗
      tokW (x 2 - 24904 + 32#64) -∗ tokW (x 2 - 24904 + 80#64) -∗
      (∃ w, sv (x 2 - 24904 + 128#64) w) -∗ nestAt (x 2 - 24904) 0 -∗
      bytesAt (x 2 - 24760) rwPerm (List.replicate 24712 0) -∗ cpLo x -∗ cpK x f Φ -∗ rtWorld -∗
      globalsInv -∗ cpVarsF (x 11) -∗
      WP (AExpr.run ⟨&compile_program+0x90#64, v, g⟩) {{ Φ }} := by
  have R0 := R
  obtain ⟨hR, h2⟩ := R0
  have hX : 24992 ≤ (x 2).toNat := by unfold cpW at hsl; omega
  have hX2 : 16000000 ≤ (x 2).toNat := by unfold cpW at hsl; omega
  have hv0 : v 0 = 0 := R.r0 hx0
  have hv3 : v 3 = gpAddr := R.r3 hgp
  iintro #HS #HC #HΦ #Hb R48 R40 R32 R24 R16 R8 P0 ⟨%a8, P8⟩ ⟨%a16, P16⟩ ⟨%a24, P24⟩ U H28 H140 H6
    HX HL HT1 HT2 F128 HN Z Hlo K HW HG HV
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  ihave %hpm := rtCtx_pm $$ HR
  ihave #HRo := rtCtx_rt $$ HR
  ihave #Hn := ro_cstr (pm := pm) 1112 (cMsg "<main>") &"<main>"#64 rfl (by decide +kernel)
    (by decide) (by decide) $$ [] 
  · iapply rtCtx_ro; iexact HR
  ihave ⟨F0, Z⟩ := zcut (a := x 2 - 24760) (b := x 2 - 24760 + 8#64) 8 24704 (by bv_omega) $$ Z
  ihave ⟨F8, Z⟩ := zcut (a := x 2 - 24760 + 8#64) (b := x 2 - 24760 + 16#64) 8 24696 (by bv_omega) $$ Z
  ihave ⟨Z, Z2⟩ := (zeros_split (a := x 2 - 24760 + 16#64) (b := x 2 - 24760 + 24668#64) 24696 24652
    (by omega) (by bv_omega)).1 $$ Z
  ihave ⟨F668, Z2⟩ := zcut (a := x 2 - 24760 + 24668#64) (b := x 2 - 24760 + 24669#64) 1 43
    (by bv_omega) $$ Z2
  ihave ⟨Z3, Z2⟩ := (zeros_split (a := x 2 - 24760 + 24669#64) (b := x 2 - 24760 + 24680#64) 43 11
    (by omega) (by bv_omega)).1 $$ Z2
  ihave ⟨FM, Z2⟩ := zcut (a := x 2 - 24760 + 24680#64) (b := x 2 - 24760 + 24688#64) 8 24
    (by bv_omega) $$ Z2
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have w2 : w 2 = x 2 - 24992 := by rw [← hw]; sl_simp; exact h2
  have hxs : xmSize (w 10) = 136 := by
    rw [show w 10 = 136#64 by rw [← hw]; sl_simp; try rw [hv0]]; decide
  ihave ⟨Hlo, Hs⟩ := (cp_carve (x := x) 18 (by unfold cpW; omega) hsl).1 $$ Hlo
  ihave ⟨%os, Hos, HSt, He, HA, HW⟩ := rtWorld_open.1 $$ HW
  iapply xmalloc_spec (x := w) (f := g) (os := os) (Φ := Φ) (pm := pm)
    (by rw [← hw]; sl_simp; try exact hv0) (by rw [← hw]; sl_simp; exact hv3) (by rw [w2]; bv_omega)
    hpm $$ Hc HRo HΦ [Hs] Hos HSt He HA
  · rw [w2, show x 2 - 24992 - 144 = x 2 - 24992 - BitVec.ofNat 64 (8 * 18) by rfl]; iexact Hs
  iintro %x1 %hc1 Hm HA Hs Hos HSt He
  ihave HW := rtWorld_open.2 $$ [Hos HSt He HA HW]
  · iexists os; iframe
  ihave Hlo : cpLo x $$ [Hlo Hs]
  · iapply (cp_carve (x := x) 18 (by unfold cpW; omega) hsl).2; iframe Hlo
    rw [w2, show x 2 - 24992 - 144 = x 2 - 24992 - BitVec.ofNat 64 (8 * 18) by rfl]; iexact Hs
  rw [show w 1 &&& 18446744073709551614#64 = &compile_program+0x98#64 by rw [← hw]; sl_simp, hxs]
  have xA : Clobbers v x1 cpL := by
    refine pp_cl_ext ?_ hc1 (by decide); rw [← hw]; eclobu (fun _ _ => rfl : Clobbers v v cpL)
  have x2' : x1 2 = x 2 - 24992 := by rw [hc1 2 (by decide)]; exact w2
  unfold mblock
  icases Hm with ⟨%hmb, -, -, HB⟩
  sl_step Hc with P0
  all_goals try (first | exact x2' | (rw [x2']; bv_omega))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs r hr
  iapply memset_spec r g rwPerm rfl rfl (List.replicate 136 0)
    (by rw [← hr]; sl_simp; rw [xA 0 (by decide), hv0]; rfl)
    (by rw [← hr]; sl_simp; try (rw [xA 0 (by decide)]; exact hv0)) Φ $$ Hc [HB]
  · rw [show r 10 = x1 10 by rw [← hr]; sl_simp]; iexact HB
  iintro HB %r1 %hr1
  rw [show r 1 &&& ~~~1#64 = &compile_program+0xac#64 by rw [← hr]; sl_simp,
    show (r 11).extractLsb' 0 8 = 0 by rw [← hr]; sl_simp; rw [xA 0 (by decide), hv0]; rfl,
    List.length_replicate, show r 10 = x1 10 by rw [← hr]; sl_simp]
  ihave ⟨Q8, Q16, QZ⟩ := fn_zero (x1 10) $$ HB
  have rA : Clobbers v r1 cpL := by
    refine pp_cl_ext (L' := [11, 14, 15]) ?_ hr1 (by decide)
    refine pp_cl_ext (L' := cpL) xA ?_ (fun _ h => h)
    rw [← hr]; eclobu (fun _ _ => rfl : Clobbers x1 x1 cpL)
  have r2 : r1 2 = x 2 - 24992 := by rw [hr1 2 (by decide), ← hr]; sl_simp; exact x2'
  have r0 : r1 0 = 0 := by rw [rA 0 (by decide)]; exact hv0
  have r8 : r1 8 = 0x6088#64 := by rw [hr1 8 (by decide), ← hr]; sl_simp; rw [hc1 8 (by decide), ← hw]; sl_simp; exact h8
  have r19 : r1 19 = 1#64 := by
    rw [hr1 19 (by decide), ← hr]; sl_simp; rw [hc1 19 (by decide), ← hw]; sl_simp; exact h19
  have r20 : r1 20 = 0x6000#64 := by
    rw [hr1 20 (by decide), ← hr]; sl_simp; rw [hc1 20 (by decide), ← hw]; sl_simp; exact h20
  have r10 : r1 10 = x1 10 := by rw [hr1 10 (by decide)]; rw [← hr]; sl_simp
  sl_step Hc
  all_goals try (first | exact r2 | (rw [r2]; bv_omega))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with P16
  all_goals try (rw [r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with P8
  all_goals try (rw [r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with P24
  all_goals try (rw [r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with F668
  all_goals try (rw [r2, r20]; bv_omega)
  sl_step Hc
  sl_step Hc with FM
  all_goals try (rw [r2, r20]; bv_omega)
  sl_regs y hy
  have Ry : CR x y := ⟨hR.trans (by rw [← hy]; eclobu rA), by rw [← hy]; sl_simp; exact r2⟩
  rw [show r1 20 + 336#64 + 18446744073709526704#64 + (r1 2 + 32#64) = x 2 - 24960 by
      rw [r20, r2]; bv_omega,
    show r1 20 + 336#64 + 18446744073709526760#64 + (r1 2 + 32#64) = x 2 - 24904 by
      rw [r20, r2]; bv_omega,
    show r1 20 + 336#64 + (r1 2 + 32#64) - r1 8 = x 2 - 24760 by rw [r20, r2, r8]; bv_omega,
    show BitVec.extractLsb' 0 8 (r1 19) = 1#8 by rw [r19]; rfl]
  ihave Hfn := fn_fresh (p := x1 10) (pn := pm) (sn := cMsg "<main>") (np := 0) (nm := &"<main>"#64)
    ⟨hmb.1, hmb.2.1⟩ ⟨hpm, by decide, by decide⟩ $$ [Q8 Q16 QZ]
  · iframe Q8 Q16 QZ; iexact Hn
  ihave ⟨HE, HCs, HLc, HTl, HLp, Hpad⟩ := fs_init_b (x 2 - 24760) 0 1#8 $$ [Z F668 Z3 FM Z2]
  · iframe
  ihave F0 : ∃ w, sv (x 2 - 24760) w $$ [F0]
  · iexists _; iexact F0
  ihave HCs : ∃ cs, ⌜(e0 0).nconsts = cs.length⌝ ∗ csAt (x 2 - 24760) cs (e0 0).nics $$ [HCs]
  · iexists []; isplitr; · ipureintro; rfl
    iapply (show csAt (x 2 - 24760) [] 0 ⊢ csAt (x 2 - 24760) [] (e0 0).nics from .rfl); iexact HCs
  ihave HLc := (show lcAt (x 2 - 24760) [] 0 ⊢ lcAt (x 2 - 24760) [] (e0 0).nlocals from .rfl) $$ HLc
  iapply cp_4334 hx0 hgp hsp hsl (p := x1 10) (e := e0 0) (ls := []) Ry hF (e0_inv 0) hbs hs1 hs2
    $$ HS HC HΦ Hb [R48 R40 R32 R24 R16 R8 P0 P8 P16 P24 U H28 H140 F0 F8 Hfn Hpad Hlo K H6 HTl HLp
      HX HW HG HV HN] HL HT1 HT2 F128 HE HCs HLc
  simp only [cpR, cpB]; iframe

end cp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in

spec_holds cp_spec := by
  unfold CP
  iintro !> %x %f %Φ %pm %ob %bs0 %fname
    %⟨hx0, hgp, hsp, hsl, hob, hbs0, hfn, h11, hs1, hs20⟩ #HR #HΦ #Ho #Hf Hsrc HV Hs HW HG HJ0 K
  have hX : 24992 ≤ (x 2).toNat := by unfold cpW at hsl; omega
  have hX2 : 16000000 ≤ (x 2).toNat := by unfold cpW at hsl; omega
  ihave #Hc := rtCtx_code $$ HR
  -- the source up to its first NUL, frozen
  obtain ⟨hb0, rn, hrn⟩ := nul_prefix bs0
  have hbl := nul_prefix_len bs0
  generalize bs0.takeWhile (· ≠ 0) = bs at hb0 hrn hbl
  have hbs : bs.length ≤ 2 ^ 30 := by omega
  have hs2 : (x 10).toNat + bs.length < 2 ^ 64 := by omega
  rw [hrn, show bs ++ 0 :: rn = (bs ++ [0]) ++ rn by simp]
  ihave ⟨Hsrc, -⟩ := (bytesQ_append _ _ _).1 $$ Hsrc
  imod bytesQ_persist _ _ _ $$ Hsrc with #Hsrc
  ihave #Hb : cstrQ (x 10) .discard rwPerm bs $$ []
  · unfold cstrQ; isplitr; · ipureintro; exact hb0
    iexact Hsrc
  -- the compiler context
  ihave ⟨%hf0, #Hf⟩ := (show cstrQ (x 11) .discard rwPerm fname ⊢
    ⌜0 ∉ fname⌝ ∗ bytesQ (x 11) .discard rwPerm (fname ++ [0]) from .rfl) $$ Hf
  ihave ⟨Ho14, -⟩ := bytesQ_read ob 14 optA (by omega) $$ Ho
  ihave #Ho14 := cell_ptsN1 $$ Ho14
  ihave #HC : cCtx pm (x 11) fname $$ []
  · unfold cCtx; iframe HR Hf
    isplitr; · ipureintro; exact ⟨h11, hf0, hfn⟩
    iexists _; rw [show optA + BitVec.ofNat 64 14 = &opt+0xe#64 by rfl]; iexact Ho14
  -- the frame
  ihave ⟨Hlo, Hfr⟩ := (cp_split hsl).1 $$ Hs
  ihave ⟨H0, H1, U, H3, H4, T32, T80, S128, S136, FS, H10⟩ := (cp_frame hX).1 $$ Hfr
  ihave ⟨⟨%a0, A0⟩, A1, A2, A3⟩ := (cp_w4 (a := x 2 - 24992) (b := x 2 - 24984) (c := x 2 - 24976)
    (d := x 2 - 24968) (by bv_omega) (by bv_omega) (by bv_omega)).1 $$ H0
  ihave H6 := (slots_tokW _).1 $$ H1
  ihave ⟨C0, C1, C2⟩ := (cp_w3 (a := x 2 - 24904) (b := x 2 - 24904 + 8#64)
    (c := x 2 - 24904 + 16#64) (by bv_omega) (by bv_omega)).1 $$ H3
  ihave H4 := slots_at (a := x 2 - 24880) (b := x 2 - 24904 + 24#64) (by bv_omega) 1 $$ H4
  ihave ⟨D0, ⟨%d1, D1⟩⟩ := (cp_halves (a := x 2 - 24904 + 24#64) (b := x 2 - 24904 + 28#64)
    (by bv_omega)).1 $$ H4
  ihave ⟨⟨%w0, F0⟩, ⟨%w1, F1⟩, ⟨%w2, F2⟩, ⟨%w3, F3⟩, ⟨%w4, F4⟩, ⟨%w5, F5⟩⟩ := (cp_w6 (a := x 2 - 48) (b := x 2 - 40) (c := x 2 - 32)
    (d := x 2 - 24) (e := x 2 - 16) (g := x 2 - 8) (by bv_omega) (by bv_omega) (by bv_omega)
    (by bv_omega) (by bv_omega)).1 $$ H10
  -- the bytes `memset` clears: `c + 28 .. c + 144`
  ihave M := fs_pany $$ D1
  ihave T32 := slots_any 6 _ $$ T32
  ihave M := fs_aapp (a := x 2 - 24904 + 28#64) (b := x 2 - 24872) 4 48 (by bv_omega) $$ [M T32]
  · iframe
  ihave T80 := slots_any 6 _ $$ T80
  ihave M := fs_aapp (a := x 2 - 24904 + 28#64) (b := x 2 - 24824) (4 + 48) 48 (by bv_omega) $$ [M T80]
  · iframe
  ihave S128 := slots_any 1 _ $$ S128
  ihave M := fs_aapp (a := x 2 - 24904 + 28#64) (b := x 2 - 24776) (4 + 48 + 48) 8 (by bv_omega)
    $$ [M S128]
  · iframe
  ihave S136 := slots_any 1 _ $$ S136
  ihave M := fs_aapp (a := x 2 - 24904 + 28#64) (b := x 2 - 24768) (4 + 48 + 48 + 8) 8 (by bv_omega)
    $$ [M S136]
  · iframe
  ihave ⟨%bm, %hbm, M⟩ := anyBytes_open _ _ $$ M
  ihave ⟨HVa, HVb⟩ := (show cpVars ⊢ word8 &cur_filename#64 ∗
    ∃ w : BitVec 32, ptsN &cur_line#64 (.own 1) rwPerm 4 w from .rfl) $$ HV
  icases HVa with ⟨%wv, HVa⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc with F0
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with F5
  all_goals try bv_omega
  sl_step Hc with F4
  all_goals try bv_omega
  sl_step Hc with F3
  all_goals try bv_omega
  sl_step Hc with F2
  all_goals try bv_omega
  sl_step Hc with F1
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with A0
  all_goals try bv_omega
  sl_step Hc
  sl_regs r hr
  have rA : Clobbers x r cpL := by rw [← hr]; eclobu (fun _ _ => rfl : Clobbers x x cpL)
  have r2 : r 2 = x 2 - 24992 := by rw [← hr]; sl_simp; bv_omega
  have r0 : r 0 = 0 := by rw [rA 0 (by decide)]; exact hx0
  have r10 : r 10 = x 2 - 24904 + 28#64 := by rw [← hr]; sl_simp; bv_omega
  iapply memset_spec r f rwPerm rfl rfl bm (by rw [hbm, ← hr]; sl_simp; try rfl) r0 Φ $$ Hc [M]
  · rw [r10]; iexact M
  iintro M %r1 %hr1
  rw [show r 1 &&& ~~~1#64 = &compile_program+0x58#64 by rw [← hr]; sl_simp,
    show (r 11).extractLsb' 0 8 = 0 by rw [← hr]; sl_simp; try rfl, hbm, r10]
  ihave ⟨H28, M⟩ := zcut (a := x 2 - 24904 + 28#64) (b := x 2 - 24904 + 32#64) 4 112 (by bv_omega) $$ M
  ihave ⟨T32, M⟩ := (zeros_split (a := x 2 - 24904 + 32#64) (b := x 2 - 24904 + 80#64) 112 48
    (by omega) (by bv_omega)).1 $$ M
  ihave T32 := zeros_slots 6 _ $$ T32
  ihave T32 := (slots_tokW _).1 $$ T32
  ihave ⟨T80, M⟩ := (zeros_split (a := x 2 - 24904 + 80#64) (b := x 2 - 24904 + 128#64) (112 - 48) 48
    (by omega) (by bv_omega)).1 $$ M
  ihave T80 := zeros_slots 6 _ $$ T80
  ihave T80 := (slots_tokW _).1 $$ T80
  ihave ⟨S128, M⟩ := zcut (a := x 2 - 24904 + 128#64) (b := x 2 - 24904 + 136#64) 8 8 (by bv_omega) $$ M
  ihave ⟨HN, M⟩ := zcut (a := x 2 - 24904 + 136#64) (b := x 2 - 24904 + 140#64) 4 4 (by bv_omega) $$ M
  ihave H140 := zeros_ptsN 4 $$ M
  have s2 : r1 2 = x 2 - 24992 := by rw [hr1 2 (by decide)]; exact r2
  have s3 : r1 3 = gpAddr := by rw [hr1 3 (by decide), rA 3 (by decide)]; exact hgp
  icases C0 with ⟨%c0, C0⟩
  icases C1 with ⟨%c1, C1⟩
  icases C2 with ⟨%c2, C2⟩
  icases D0 with ⟨%d0, D0⟩
  sl_step Hc
  all_goals try (first | exact s2 | (rw [s2]; bv_omega))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with HVa
  all_goals try (rw [s3]; rfl)
  sl_step Hc
  all_goals try (first | exact s2 | (rw [s2]; bv_omega))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with C1
  all_goals try bv_omega
  sl_step Hc with C0
  all_goals try bv_omega
  sl_step Hc with C2
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs y hy
  have s0 : r1 0 = 0 := by rw [hr1 0 (by decide)]; exact r0
  have s9 : r1 9 = x 11 := by rw [hr1 9 (by decide), ← hr]; sl_simp
  have s18 : r1 18 = x 10 := by rw [hr1 18 (by decide), ← hr]; sl_simp
  have r1A : Clobbers x r1 cpL := rA.trans (hr1.mono (by decide))
  have yA : Clobbers x y cpL := r1A.trans (by rw [← hy]; eclobu (fun _ _ => rfl : Clobbers r1 r1 cpL))
  have y0 : y 0 = 0 := by rw [yA 0 (by decide)]; exact hx0
  have y10 : y 10 = x 2 - 24760 := by rw [← hy]; sl_simp; bv_omega
  ihave FS := slots_any 3089 _ $$ FS
  ihave ⟨%bz, %hbz, FS⟩ := anyBytes_open _ _ $$ FS
  iapply memset_spec y f rwPerm rfl rfl bz (by rw [hbz, ← hy]; sl_simp; try rfl) y0 Φ $$ Hc [FS]
  · rw [y10]; iexact FS
  iintro FS %y1 %hy1
  rw [show y 1 &&& ~~~1#64 = &compile_program+0x90#64 by rw [← hy]; sl_simp,
    show (y 11).extractLsb' 0 8 = 0 by rw [← hy]; sl_simp; (try rw [s0]); try rfl, hbz, y10]
  have Ry : CR x y1 := ⟨yA.trans (hy1.mono (by decide)),
    by rw [hy1 2 (by decide), ← hy]; sl_simp; exact s2⟩
  ihave #HS := sti_spec (G := G) (HG := HG)
  ihave P0 : sv (x 2 - 24992) (x 2 - 24624) $$ [A0]
  · iapply ptsN_cong rfl (by bv_omega) $$ A0
  ihave HX : cxX (x 2 - 24904) $$ [C0 C2]
  · unfold cxX; isplitl [C0]; · iexists _; iexact C0
    iexists _; iexact C2
  ihave HL : lxAt (x 2 - 24904) (x 10) bs 0 1#32 $$ [C1 D0]
  · unfold lxAt; isplitr; · ipureintro; omega
    isplitl [C1]; · iapply ptsN_cong rfl (by rw [s18]; bv_omega) $$ C1
    iapply ptsN_cong rfl (by rw [s0]; rfl) $$ D0
  ihave HV : cpVarsF (x 11) $$ [HVa HVb HJ0]
  · unfold cpVarsF; iframe HVb HJ0; iapply ptsN_cong rfl s9 $$ HVa
  ihave H28 : ∃ w : BitVec 32, ptsN (x 2 - 24904 + 28#64) (.own 1) rwPerm 4 w $$ [H28]
  · iexists _; iexact H28
  ihave H140 : ∃ w : BitVec 32, ptsN (x 2 - 24904 + 140#64) (.own 1) rwPerm 4 w $$ [H140]
  · iexists _; iexact H140
  ihave S128 : ∃ w, sv (x 2 - 24904 + 128#64) w $$ [S128]
  · iexists _; iexact S128
  iapply cp_4298 hx0 hgp hsp hsl (fn := fname) (bs := bs) (v := y1) (g := f) Ry FKeep.rfl'
    (by rw [hy1 20 (by decide), ← hy]; sl_simp; rw [hr1 20 (by decide), ← hr]; sl_simp)
    (by rw [hy1 8 (by decide), ← hy]; sl_simp)
    (by rw [hy1 19 (by decide), ← hy]; sl_simp; (try rw [s0]); try rfl) hbs hs1 hs2
    $$ HS HC HΦ Hb F0 F1 F2 F3 F4 F5 P0 A1 A2 A3 U H28 H140 H6 HX HL T32 T80 S128 HN FS Hlo K HW HG HV

end SafeJIT.Sep
