import JuicySteak.Sep.ToStrEnt

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-! ## `to_string`'s array join -/

/-- The frame's upper half kept through the join: the saved `s2`, `s1`, `s0`, `ra`, the stack
below the frame and the continuation. -/
abbrev ajR (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1) ∗
    slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - 32) ∗ tsK x f nj Φ)

/-- The scratch words with `s11`, `s10`, `s5`, `s4` saved. -/
abbrev ajA (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 256) 19 ∗ sv (x 2 - 104) (x 27) ∗ sv (x 2 - 96) (x 26) ∗ slots (x 2 - 88) 4 ∗
    sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ word8 (x 2 - 40))

omit HG in
theorem ajA_close (x : Nat → BitVec 64) : ajA x ⊢ slots (x 2 - 256) 28 := by
  iintro ⟨Hs, H0, H1, H2, H5, H6, H7⟩
  iapply (slots_split (a := x 2 - 256) (b := x 2 - 104) 19 9 (by bv_omega)).2
  iframe Hs
  iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply (slots_split (a := x 2 - 104 + 8#64 + 8#64) (b := x 2 - 56) 4 3 (by bv_omega)).2
  isplitl [H2]; · iapply slots_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H5]; · iexists _; iexact H5
  iapply slots_succ.2; isplitl [H6]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H6
  iapply slots_succ.2; isplitl [H7]; · icases H7 with ⟨%w, H7⟩; iexists _; iapply ptsN_mv (by bv_omega) $$ H7
  simp only [slots]; iempintro

/-- The scratch words with all of `s3`–`s11` saved. -/
abbrev ajB (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 256) 19 ∗ sv (x 2 - 104) (x 27) ∗ sv (x 2 - 96) (x 26) ∗ sv (x 2 - 88) (x 25) ∗
    sv (x 2 - 80) (x 24) ∗ sv (x 2 - 72) (x 23) ∗ sv (x 2 - 64) (x 22) ∗
    sv (x 2 - 56) (x 21) ∗ sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19))

/-- Registers in the join loop. -/
def AJ (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: 26 :: 27 :: callerSaved) ∧
    y 2 = x 2 - 256

omit G HG in
theorem sx_dec {nj : Nat} (h : nj < 1000) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 (nj + 1)) +
      18446744073709551615#64)) = BitVec.ofNat 64 nj := by
  have h1 : BitVec.ofNat 32 (nj + 1) < 1001#32 := by bv_omega
  have h2 : (BitVec.ofNat 32 (nj + 1)).setWidth 64 = BitVec.ofNat 64 nj + 1 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  generalize BitVec.ofNat 32 (nj + 1) = w at *
  generalize BitVec.ofNat 64 nj = v at *
  bv_decide

/-- Open the heap at the array `a`, inside the runtime's world. -/
theorem rtWorld_arr {a : Addr} :
    ⊢ objAt a .arr -∗ rtWorld -∗ ∃ vs, arrRaw a vs ∗ ([∗list] v ∈ vs, valOk v) ∗ (arrBody a -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  ihave ⟨%vs, Hr, Hvs⟩ := (show objBody a .arr ⊢ iprop(∃ vs, arrRaw a vs ∗ [∗list] v ∈ vs, valOk v)
    from .rfl) $$ Hb
  iexists vs; iframe Hr Hvs
  iintro Hb
  ihave HH := Hcl $$ [Hb]
  · unfold objBody; iexact Hb
  unfold rtWorld; iexists os; iframe

/-- The join loop's resources at `400089ec`, with the array `a` opened. -/
abbrev ajLI (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (a b : Addr) (cap i : Nat) : IP :=
  iprop(ajB x ∗ ajR x f nj Φ ∗ joinSt (nj + 1) ∗ (∃ bs, mblock b cap bs) ∗
    ∃ vs, ⌜i < vs.length⌝ ∗ arrRaw a vs ∗ ([∗list] v ∈ vs, valOk v) ∗ (arrBody a -∗ rtWorld))

/-- The join loop's registers: array `a`, buffer `b` of capacity `cap` filled to `pos`, index `i`. -/
def LR (x y : Nat → BitVec 64) (a b : Addr) (cap pos i : Nat) : Prop :=
  AJ x y ∧ y 8 = a ∧ y 9 = b ∧ y 27 = BitVec.ofNat 64 cap ∧ y 20 = BitVec.ofNat 64 pos ∧
    y 21 = BitVec.ofNat 64 i ∧ y 23 = 0x5fffffffffffe#64 ∧ y 24 = 0x3fffffe7#64 ∧ y 25 = 1#64 ∧
    pos ≤ cap ∧ pos ≤ 0x3fffffe7 ∧ 0 < cap ∧ cap < 2 ^ 31

/-- The loop's head for index `i`. -/
def ajNx (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (pm : Perm) (a : Addr) (i : Nat) : Prop :=
  ∀ (y g : Nat → BitVec 64) (b : Addr) (cap pos : Nat), LR x y a b cap pos i → FAgS f g →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ ajLI x f nj Φ a b cap i -∗
      WP (AExpr.run ⟨&to_string+0x524#64, y, g⟩) {{ Φ }}

omit HG in
/-- Carve `n` bytes at offset `i` out of a range, to be replaced by any `n` bytes. -/
theorem bytesQ_mid {dq : DFrac} {p : Perm} (bs : List Byte) (i n : Nat) (a : Addr)
    (h : i + n ≤ bs.length) :
    bytesQ a dq p bs ⊢ bytesQ (a + BitVec.ofNat 64 i) dq p ((bs.drop i).take n) ∗
      ∀ ds, ⌜ds.length = n⌝ -∗ bytesQ (a + BitVec.ofNat 64 i) dq p ds -∗
        bytesQ a dq p (bs.take i ++ ds ++ bs.drop (i + n)) := by
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_split bs i a).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_split (bs.drop i) n _).1 $$ H2
  rw [show min i bs.length = i by omega]
  iframe H2
  iintro %ds %hds H
  iapply (bytesQ_append _ _ a).2
  isplitl [H1 H]
  · iapply (bytesQ_append _ _ a).2
    iframe H1
    rw [List.length_take, show min i bs.length = i by omega]
    iexact H
  · rw [List.drop_drop, List.length_append, List.length_take, hds, show min i bs.length = i by omega]
    simp only [List.length_drop, show min n (bs.length - i) = n by omega]
    rw [show a + BitVec.ofNat 64 i + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (i + n) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    iexact H3

omit G HG in
theorem sx32 {n : Nat} (h : n < 2 ^ 31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have h1 : BitVec.ofNat 32 n < 0x80000000#32 := by bv_omega
  have h2 : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [← h2]
  generalize BitVec.ofNat 32 n = w at *
  bv_decide

omit G HG in
theorem sx_inc {i : Nat} (h : i < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i + 1#64)) = BitVec.ofNat 64 (i + 1) := by
  have h1 : BitVec.ofNat 64 i < &__ehdr_start#64 := by bv_omega
  have h2 : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [h2]
  generalize BitVec.ofNat 64 i = w at *
  bv_decide

omit G HG in
theorem sx_lo {i : Nat} (h : i < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i)) = BitVec.ofNat 64 i := by
  have h1 : BitVec.ofNat 64 i < 0x80000000#64 := by bv_omega
  generalize BitVec.ofNat 64 i = w at *
  bv_decide

omit G HG in
theorem zext_sh {n : Nat} (h : n < 2 ^ 32) : BitVec.ofNat 64 n <<< 32#6 >>> 32#6 = BitVec.ofNat 64 n := by
  have h1 : BitVec.ofNat 64 n < 0x100000000#64 := by bv_omega
  generalize BitVec.ofNat 64 n = w at *
  bv_decide

omit G HG in
theorem shl1 (n : Nat) : BitVec.ofNat 64 n <<< 1#6 = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem zx32 {n : Nat} (h : n < 2 ^ 32) : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G HG in
theorem LR.clob {x y z : Nat → BitVec 64} {a b : Addr} {cap pos i : Nat} (h : LR x y a b cap pos i)
    (hz : Clobbers y z (1 :: 18 :: 19 :: 22 :: callerSaved)) : LR x z a b cap pos i := by
  obtain ⟨⟨hy, hy2⟩, h8, h9, h27, h20, h21, h23, h24, h25, r⟩ := h
  have e : ∀ j, j ∉ 1 :: 18 :: 19 :: 22 :: callerSaved → z j = y j := hz
  refine ⟨⟨hy.trans (hz.mono (by intro j hj; simp [callerSaved] at hj ⊢; omega)), ?_⟩, ?_⟩
  · rw [e 2 (by decide), hy2]
  rw [e 8 (by decide), e 9 (by decide), e 27 (by decide), e 20 (by decide), e 21 (by decide),
    e 23 (by decide), e 24 (by decide), e 25 (by decide)]
  exact ⟨h8, h9, h27, h20, h21, h23, h24, h25, r⟩

/-- The top `k` words of the stack below the frame, for a callee. -/
theorem ajR_top (k : Nat) (hk : k ≤ 170) {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} :
    ajR x f nj Φ ⊢ slots (x 2 - 256 - BitVec.ofNat 64 (8 * k)) k ∗
      (slots (x 2 - 256 - BitVec.ofNat 64 (8 * k)) k -∗ ajR x f nj Φ) := by
  have hW := tsW_ge nj
  iintro ⟨HS0, HS1, HS2, HS3, Hl, K⟩
  ihave ⟨Hl, Hk⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 256 - BitVec.ofNat 64 (8 * k))
    (tsW nj - 32 - k) k (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega)).1 $$ [Hl]
  · rw [show tsW nj - 32 - k + k = tsW nj - 32 by omega]; iexact Hl
  iframe Hk
  iintro Hk
  ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 256 - BitVec.ofNat 64 (8 * k))
    (tsW nj - 32 - k) k (by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega)).2 $$ [Hl Hk]
  · iframe
  rw [show tsW nj - 32 - k + k = tsW nj - 32 by omega]
  isplitl [HS0]; · iexact HS0
  isplitl [HS1]; · iexact HS1
  isplitl [HS2]; · iexact HS2
  isplitl [HS3]; · iexact HS3
  isplitl [Hl]; · iexact Hl
  iexact K

/-- `to_string`'s specification at join depth `nj`. -/
def tsSpec (nj : Nat) (pm : Perm) : Prop :=
  ∀ (x f : Nat → BitVec 64) (Φ : Byte → IP), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 →
    8 * tsW nj ≤ (x 2).toNat →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj) -∗
      rtWorld -∗ joinSt nj -∗ tsK x f nj Φ -∗ WP (AExpr.run ⟨&to_string#64, x, f⟩) {{ Φ }}

/-- All of the stack below the frame, for the recursive call. -/
theorem ajR_all {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} (hnj : nj < 1000) :
    ajR x f nj Φ ⊢ slots (x 2 - 256 - BitVec.ofNat 64 (8 * tsW (nj + 1))) (tsW (nj + 1)) ∗
      (slots (x 2 - 256 - BitVec.ofNat 64 (8 * tsW (nj + 1))) (tsW (nj + 1)) -∗ ajR x f nj Φ) := by
  have hW := tsW_ge nj
  have e1 : tsW (nj + 1) = tsW nj - 32 := by unfold tsW; omega
  have e2 : x 2 - 256 - BitVec.ofNat 64 (8 * (tsW nj - 32)) = x 2 - BitVec.ofNat 64 (8 * tsW nj) := by
    have : tsW nj ≤ 32202 := by unfold tsW; omega
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
  rw [e1, e2]
  iintro ⟨HS0, HS1, HS2, HS3, Hl, K⟩
  iframe Hl
  iintro Hl
  isplitl [HS0]; · iexact HS0
  isplitl [HS1]; · iexact HS1
  isplitl [HS2]; · iexact HS2
  isplitl [HS3]; · iexact HS3
  isplitl [Hl]; · iexact Hl
  iexact K

omit G HG in
theorem shl3 (n : Nat) : BitVec.ofNat 64 n <<< 3#6 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem wordsBytes_split (vs : List (BitVec 64)) (i : Nat) (h : i < vs.length) :
    wordsBytes vs = wordsBytes (vs.take i) ++ bytesOf 8 (vs[i]) ++ wordsBytes (vs.drop (i + 1)) := by
  have e := List.take_append_drop i vs
  rw [List.drop_eq_getElem_cons h] at e
  conv => lhs; rw [← e]
  simp only [wordsBytes, List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- Element `i` of an array's data block. -/
theorem arr_elem {dq : DFrac} {p : Perm} (vs : List (BitVec 64)) (rest : List Byte) (i : Nat) (d : Addr)
    (h : i < vs.length) :
    bytesQ d dq p (wordsBytes vs ++ rest) ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] ∗
      (ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] -∗ bytesQ d dq p (wordsBytes vs ++ rest)) := by
  have hl : (wordsBytes (vs.take i)).length = 8 * i := by rw [wordsBytes_length]; simp; omega
  rw [wordsBytes_split vs i h, List.append_assoc, List.append_assoc]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ d).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iframe H2
  iintro H2
  iapply (bytesQ_append _ _ d).2
  iframe H1
  rw [hl]
  iapply (bytesQ_append _ _ _).2
  rw [ptsN_eq_bytes]
  iframe

omit HG in
theorem ptsN8_zero {a : Addr} {dq : DFrac} {p : Perm} :
    ptsN a dq p 8 0#64 ⊣⊢ ptsN a dq p 4 0#32 ∗ ptsN (a + 4#64) dq p 4 0#32 := by
  rw [ptsN_eq_bytes, ptsN_eq_bytes, ptsN_eq_bytes, show bytesOf 8 0#64 = bytesOf 4 0#32 ++ bytesOf 4 0#32 by rfl]
  exact bytesQ_append _ _ a

omit G HG in
theorem zeros9 : List.replicate 9 (0 : Byte) = bytesOf 8 0#64 ++ bytesOf 1 0#8 := by rfl

section aj
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- `40008abc`: `njoining = nj; s = str_new(buf, pos); free(buf); return s`. -/
theorem aj_abc {y g : Nat → BitVec 64} {b : Addr} {cap pos : Nat} {bs : List Byte}
    (hy : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: 21 :: 26 :: 27 :: callerSaved))
    (hy2 : y 2 = x 2 - 256) (hg : FAgS f g) (h18 : y 18 = BitVec.ofNat 64 nj)
    (h20 : y 20 = BitVec.ofNat 64 pos) (h9 : y 9 = b) (hnj : nj < 1000) (hpos : pos ≤ cap) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ ajA x -∗ ajR x f nj Φ -∗ rtWorld -∗ joinSt (nj + 1) -∗ mblock b cap bs -∗
      WP (AExpr.run ⟨&to_string+0x5f4#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  have hW : tsW nj = tsW nj - 32 - 174 + 174 + 32 := by unfold tsW; omega
  iintro #HC #HΦ HA ⟨HS0, HS1, HS2, HS3, Hl, K⟩ HW HJ Hm
  unfold joinSt
  icases HJ with ⟨-, HJ, HJs⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  sl_step Hc
  sl_step Hc
  sl_step Hc with HJ
  sl_step Hc
  ihave ⟨Hl, H174⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1648)
    (tsW nj - 32 - 174) 174 (by unfold tsW at *; bv_omega)).1 $$ [Hl]
  · rw [show tsW nj - 32 - 174 + 174 = tsW nj - 32 by omega]; iexact Hl
  unfold mblock
  icases Hm with ⟨%hmb, Hmh, Hmp, Hb⟩
  have hbl : (bs.take pos).length = pos := by simp; omega
  ihave ⟨Hb1, Hb2⟩ := (show bytesAt b rwPerm bs ⊢ bytesAt b rwPerm (bs.take pos) ∗
      bytesAt (b + BitVec.ofNat 64 (bs.take pos).length) rwPerm (bs.drop pos) from by
    conv => lhs; rw [← List.take_append_drop pos bs]
    exact (bytesQ_append _ _ _).1) $$ Hb
  iapply str_new_spec (by sl_simp; try exact hy0) (by sl_simp; try exact hy3) (by sl_simp; rw [hy2]; bv_omega)
    (by sl_simp; rw [hy2]; unfold tsW at hsl; bv_omega) (ps := rwPerm) rfl (by sl_simp; rw [h20, hbl]; simp; omega)
    $$ HC HΦ [H174] HW [Hb1]
  · sl_simp; rw [hy2]; iapply slots_mv (by bv_omega) $$ H174
  · sl_simp; rw [h9]; iexact Hb1
  iintro %x1 %hc1 #Ho Hb1 H174 HW
  sl_simp
  have hx1 : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: 21 :: 26 :: 27 :: callerSaved) :=
    Clobbers.trans (by eclobu hy) (hc1.mono (by simp [callerSaved]))
  have hx12 : x1 2 = x 2 - 256 := by rw [hc1 2 (by decide)]; sl_simp; exact hy2
  have hx11 : x1 1 = &to_string+0x604#64 := by rw [hc1 1 (by decide)]; sl_simp
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply free_rt (by sl_simp; exact (hx1 0 (by decide)).trans hx0) $$ Hc HW [Hmh Hmp Hb1 Hb2]
  · iapply mblock_freeable; sl_simp
    rw [hc1 9 (by decide)]; sl_simp; try rw [h9]
    iapply mblock_eq.2
    isplitl []; · ipureintro; exact hmb
    isplitl [Hmh]; · iexact Hmh
    isplitl [Hmp]; · iexact Hmp
    iapply (show bytesAt b rwPerm (bs.take pos) ∗
        bytesAt (b + BitVec.ofNat 64 (bs.take pos).length) rwPerm (bs.drop pos) ⊢ bytesAt b rwPerm bs from by
      conv => rhs; rw [← List.take_append_drop pos bs]
      exact (bytesQ_append _ _ _).2)
    isplitl [Hb1]; · iexact Hb1
    iexact Hb2
  iintro %x2 %hc2 HW
  rw [clobbers_eq hc2 (by decide)]
  simp only [List.foldl, callerSaved]
  sl_simp
  icases HA with ⟨Hs19, H27, H26, H4, H21, H20, H19⟩
  sl_step Hc with H20
  sl_step Hc with H21
  sl_step Hc with H26
  sl_step Hc with H27
  sl_step Hc
  sl_regs z hz
  have hzc : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: callerSaved) := by
    subst hz; intro j hj
    have hj' := hj
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj'
    have hx1j : j ∉ 20 :: 21 :: 26 :: 27 :: [] → x1 j = x j := fun h => hx1 j (by
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj' h ⊢; omega)
    rcases (show j = 20 ∨ j = 21 ∨ j = 26 ∨ j = 27 ∨ (j ≠ 20 ∧ j ≠ 21 ∧ j ≠ 26 ∧ j ≠ 27) by omega) with
      rfl | rfl | rfl | rfl | ⟨a1, a2, a3, a4⟩
    all_goals try (simp [updX]; done)
    simp [updX, a1, a2, a3, a4, hj']
    exact hx1j (by simp [a1, a2, a3, a4])
  have hzT : TS x z := ⟨hzc, by subst hz; sl_simp; exact hx12⟩
  iapply ts_ret hx0 hgp hsp hsl hzT hg $$ Hc [] [-]
  · subst hz; sl_simp; iexact Ho
  isplitl [Hs19 H27 H26 H4 H21 H20 H19 HS0 HS1 HS2 HS3]
  · isplitl [Hs19 H27 H26 H4 H21 H20 H19]
    · iapply ajA_close
      isplitl [Hs19]; · iexact Hs19
      isplitl [H27]; · iexact H27
      isplitl [H26]; · iexact H26
      isplitl [H4]; · iexact H4
      isplitl [H21]; · iexact H21
      isplitl [H20]; · iexact H20
      iexact H19
    isplitl [HS0]; · iexact HS0
    isplitl [HS1]; · iexact HS1
    isplitl [HS2]; · iexact HS2
    iexact HS3
  isplitl [Hl H174]
  · ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1648)
      (tsW nj - 32 - 174) 174 (by unfold tsW at *; bv_omega)).2 $$ [Hl H174]
    · iframe Hl; rw [hy2]; iapply slots_mv (by bv_omega) $$ H174
    rw [show tsW nj - 32 - 174 + 174 = tsW nj - 32 by omega]
    iexact Hl
  isplitl [HW]; · iexact HW
  isplitl [HJ HJs]
  · unfold joinSt; isplitr; · ipureintro; omega
    iframe HJs
    rw [h18]; iapply (show ptsN njA (.own 1) rwPerm 4 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 nj)) ⊢
      ptsN njA (.own 1) rwPerm 4 (BitVec.ofNat 32 nj) by
      rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 nj) = BitVec.ofNat 32 nj by
        apply BitVec.eq_of_toNat_eq; simp; try omega]) $$ HJ
  iexact K

set_option maxHeartbeats 8000000 in
/-- `40008aa0`: after the loop, restore `s3`, `s6`–`s9` and decrement `njoining`. -/
theorem aj_aa0 {y g : Nat → BitVec 64} {b : Addr} {cap pos : Nat} {bs : List Byte}
    (hy : AJ x y) (hg : FAgS f g) (h20 : y 20 = BitVec.ofNat 64 pos) (h9 : y 9 = b) (hnj : nj < 1000)
    (hpos : pos ≤ cap) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ ajB x -∗ ajR x f nj Φ -∗ rtWorld -∗ joinSt (nj + 1) -∗ mblock b cap bs -∗
      WP (AExpr.run ⟨&to_string+0x5d8#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ ⟨Hs19, H27, H26, H25, H24, H23, H22, H21, H20, H19⟩ HR HW HJ Hm
  ihave #Hc := rtCtx_text $$ HC
  unfold joinSt
  icases HJ with ⟨-, HJ, HJs⟩
  sl_step Hc with HJ
  sl_step Hc with H19
  sl_step Hc with H22
  sl_step Hc with H23
  sl_step Hc with H24
  sl_step Hc with H25
  sl_step Hc
  sl_regs z hz
  iapply aj_abc hx0 hgp hsp hsl (y := z) (by subst hz; restore_clob hy) (by subst hz; sl_simp; exact hy2) hg
    (by subst hz; sl_simp; exact sx_dec hnj) (by subst hz; sl_simp; exact h20) (by subst hz; sl_simp; exact h9) hnj hpos
    $$ HC HΦ [Hs19 H27 H26 H25 H24 H23 H22 H21 H20 H19] HR HW [HJ HJs] Hm
  · isplitl [Hs19]; · iexact Hs19
    isplitl [H27]; · iexact H27
    isplitl [H26]; · iexact H26
    isplitl [H25 H24 H23 H22]
    · simp only [slots]
      isplitl [H25]; · iexists _; iexact H25
      isplitl [H24]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H24
      isplitl [H23]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H23
      isplitl [H22]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H22
      iempintro
    isplitl [H21]; · iexact H21
    isplitl [H20]; · iexact H20
    iexists _; iexact H19
  · unfold joinSt; isplitr; · ipureintro; omega
    iframe

set_option maxHeartbeats 8000000 in
/-- `40008a88`: after copying element `i`: `pos += len; if (++i < a->len) continue`. -/
theorem aj_a88 {y g : Nat → BitVec 64} {a b s : Addr} {cap pos i : Nat} {cs bs : List Byte}
    (hr : LR x y a b cap pos i) (hg : FAgS f g) (h18 : y 18 = s) (hnj : nj < 1000)
    (hfit : pos + cs.length ≤ cap) (hfit2 : pos + cs.length ≤ 0x3fffffe7) (hi : i < 2 ^ 28)
    (NEXT : ajNx x f nj Φ pm a (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ □ objAt s (.str cs) -∗ ajB x -∗ ajR x f nj Φ -∗ rtWorld -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run ⟨&to_string+0x5c0#64, y, g⟩) {{ Φ }} := by
  obtain ⟨⟨hy, hy2⟩, h8, h9, h27, h20, h21, h23, h24, h25, hple, hplt, hc0, hc1⟩ := hr
  iintro #HC #HΦ #Ha #Hs HB HR HW HJ Hm
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hsp', -, #Hsr⟩ := (show objAt s (.str cs) ⊢ iprop(⌜_⌝ ∗ tyIs s (.str cs) ∗ ptsN s .discard rwPerm 4 0 ∗
    objRest s (.str cs)) from .rfl) $$ Hs
  simp only [objRest]
  icases Hsr with ⟨-, %hcs, #Hl, -⟩
  ihave ⟨%hap, -⟩ := (show objAt a .arr ⊢ iprop(⌜a.toNat % 16 = 0 ∧ 16 ≤ a.toNat ∧ a.toNat < 2 ^ 38⌝ ∗ True)
    from by unfold objAt; iintro ⟨%h, -⟩; isplitr; · ipureintro; exact h
            · ipureintro; trivial) $$ Ha
  ihave ⟨%vs, Hr, #Hvs, Hcl⟩ := rtWorld_arr $$ Ha HW
  unfold arrRaw
  icases Hr with ⟨%acap, %d, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  rw [← h18] at *
  sl_step Hc with Hl
  rw [← h8]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have hvl : vs.length < 2 ^ 28 := by omega
  have hcl : cs.length < 2 ^ 30 := by unfold maxStrLen at hcs; omega
  rw [h21, sx_inc (by omega), sx32 (by omega), zx32 (by omega), h20] at *
  sl_cases hb
  · sl_regs z hz
    have hlr : LR x z a b cap (pos + cs.length) (i + 1) := by
      subst hz
      refine ⟨⟨by eclobu hy, by sl_simp; exact hy2⟩, by sl_simp; exact h8, by sl_simp; exact h9,
        by sl_simp; exact h27, by sl_simp; apply BitVec.eq_of_toNat_eq; simp; try omega,
        by sl_simp; apply BitVec.eq_of_toNat_eq; simp; try omega,
        by sl_simp; exact h23, by sl_simp; exact h24, by sl_simp; exact h25, hfit, hfit2, hc0, hc1⟩
    iapply NEXT z g b cap (pos + cs.length) hlr hg $$ HC HΦ [] [HB HR HJ Hm Hcl Hal Hacap Hpad Hd Hdm]
    · rw [h8]; iexact Ha
    isplitl [HB]; · iexact HB
    isplitl [HR]; · iexact HR
    isplitl [HJ]; · iexact HJ
    isplitl [Hm]; · iexists bs; iexact Hm
    iexists vs
    isplitr; · ipureintro; bv_omega
    isplitl [Hal Hacap Hpad Hd Hdm]
    · unfold arrRaw; iexists acap, d, rest; rw [h8]; iframe; ipureintro; exact hac
    rw [← h8]; iframe; iexact Hvs
  · sl_regs z hz
    ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdm]
    · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, d, rest; iframe; ipureintro; exact hac
    iapply aj_aa0 hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hy, by subst hz; sl_simp; exact hy2⟩ hg
      (pos := pos + cs.length) (by subst hz; sl_simp; apply BitVec.eq_of_toNat_eq; simp; try omega)
      (by subst hz; sl_simp; exact h9) hnj hfit $$ HC HΦ HB HR HW HJ Hm
set_option maxHeartbeats 8000000 in
/-- `40008a7c`: `memcpy(buf + pos, s->chars, s->len)`. -/
theorem aj_a7c {y g : Nat → BitVec 64} {a b s : Addr} {cap pos i : Nat} {cs bs : List Byte}
    (hr : LR x y a b cap pos i) (hg : FAgS f g) (h18 : y 18 = s) (h12 : y 12 = BitVec.ofNat 64 cs.length)
    (hnj : nj < 1000) (hfit : pos + cs.length ≤ cap) (hfit2 : pos + cs.length ≤ 0x3fffffe7) (hi : i < 2 ^ 28)
    (NEXT : ajNx x f nj Φ pm a (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ □ objAt s (.str cs) -∗ ajB x -∗ ajR x f nj Φ -∗ rtWorld -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run ⟨&to_string+0x5b4#64, y, g⟩) {{ Φ }} := by
  have hr' := hr
  obtain ⟨⟨hy, hy2⟩, h8, h9, h27, h20, h21, h23, h24, h25, hple, hplt, hc0, hc1⟩ := hr
  iintro #HC #HΦ #Ha #Hs HB HR HW HJ Hm
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hsp', -, #Hsr⟩ := (show objAt s (.str cs) ⊢ iprop(⌜_⌝ ∗ tyIs s (.str cs) ∗ ptsN s .discard rwPerm 4 0 ∗
    objRest s (.str cs)) from .rfl) $$ Hs
  simp only [objRest]
  icases Hsr with ⟨-, %hcs, -, #Hcs⟩
  ihave ⟨#Hcs, -⟩ := (bytesQ_append cs [0] _).1 $$ Hcs
  unfold mblock
  icases Hm with ⟨%hm, Hh, H8, Hb⟩
  ihave ⟨Hd, Hk⟩ := bytesQ_mid bs pos cs.length b (by omega) $$ Hb
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y' hy'
  have M := memcpy_spec y' g .discard rwPerm rwPerm rfl rfl rfl cs ((bs.drop pos).take cs.length)
    (by simp; omega) (by unfold maxStrLen at hcs; omega) (by subst hy'; sl_simp; exact h12)
    (by subst hy'; sl_simp; rw [hy 0 (by decide)]; exact hx0) Φ
  subst hy'
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
  rw [h9, h20, h18] at M ⊢
  iapply M $$ Hc Hcs Hd
  iintro - Hd %x'' %hcl'
  ihave Hb := Hk $$ %_ %(by simp) Hd
  sl_simp
  have hc : Clobbers y x'' (1 :: callerSaved) := by
    intro j hj
    rw [hcl' j (by simp [callerSaved] at hj ⊢; omega)]
    simp [callerSaved] at hj
    simp [updX, show j ≠ 1 by omega, show j ≠ 10 by omega, show j ≠ 11 by omega]
  have h18' : x'' 18 = s := by rw [hcl' 18 (by decide)]; sl_simp; exact h18
  iapply aj_a88 hx0 hgp hsp hsl (y := x'') (bs := bs.take pos ++ cs ++ bs.drop (pos + cs.length))
    (hr'.clob (hc.mono (fun j hj => List.mem_cons.2 (by
      rcases List.mem_cons.1 hj with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))))) hg h18' hnj hfit hfit2 hi NEXT $$ HC HΦ Ha Hs HB HR HW HJ [Hh H8 Hb]
  unfold mblock; iframe; ipureintro; simp at hm ⊢; omega

set_option maxHeartbeats 8000000 in
/-- `40008a60`: a comma before every element but the first. -/
theorem aj_a60 {y g : Nat → BitVec 64} {a b s : Addr} {cap pos i : Nat} {cs bs : List Byte}
    (hr : LR x y a b cap pos i) (hg : FAgS f g) (h18 : y 18 = s) (h12 : y 12 = BitVec.ofNat 64 cs.length)
    (h22 : y 22 = BitVec.ofNat 64 (pos + 1))
    (hnj : nj < 1000) (hfit : pos + 2 + cs.length ≤ cap) (hfit2 : pos + 1 + cs.length ≤ 0x3fffffe7)
    (hi : i < 2 ^ 28) (NEXT : ajNx x f nj Φ pm a (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ □ objAt s (.str cs) -∗ ajB x -∗ ajR x f nj Φ -∗ rtWorld -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run ⟨&to_string+0x598#64, y, g⟩) {{ Φ }} := by
  have hr' := hr
  obtain ⟨⟨hy, hy2⟩, h8, h9, h27, h20, h21, h23, h24, h25, hple, hplt, hc0, hc1⟩ := hr
  iintro #HC #HΦ #Ha #Hs HB HR HW HJ Hm
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  rw [h21, sx_lo (by omega)]
  sl_step Hc
  sl_cases hb
  · have hy0 : y 0 = 0 := by rw [hy 0 (by decide)]; exact hx0
    have hi0 : i = 0 := by rw [hy0] at hb; bv_omega
    sl_regs z hz
    iapply aj_a7c hx0 hgp hsp hsl (y := z) (hr'.clob (by subst hz; eclobu (fun _ _ => rfl))) hg
      (by subst hz; sl_simp; exact h18) (by subst hz; sl_simp; exact h12) hnj (by omega) (by omega) hi NEXT
      $$ HC HΦ Ha Hs HB HR HW HJ Hm
  · ihave ⟨%hsp', -, #Hsr⟩ := (show objAt s (.str cs) ⊢ iprop(⌜_⌝ ∗ tyIs s (.str cs) ∗
      ptsN s .discard rwPerm 4 0 ∗ objRest s (.str cs)) from .rfl) $$ Hs
    simp only [objRest]
    icases Hsr with ⟨-, %hcs, #Hl, -⟩
    unfold mblock
    icases Hm with ⟨%hm, Hh, H8, Hb⟩
    ihave ⟨Hw0, HWw⟩ := bytesQ_write bs pos b (by omega) $$ Hb
    skip
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hw0
    ihave Hb := HWw $$ Hw0
    sl_step Hc with Hl
    sl_step Hc
    sl_regs z hz
    have hcl : cs.length < 2 ^ 30 := by unfold maxStrLen at hcs; omega
    have hlr : LR x z a b cap (pos + 1) i := by
      subst hz
      refine ⟨⟨by eclobu hy, by sl_simp; exact hy2⟩, by sl_simp; exact h8, by sl_simp; exact h9,
        by sl_simp; exact h27, by sl_simp; exact h22, by sl_simp; exact h21, by sl_simp; exact h23,
        by sl_simp; exact h24, by sl_simp; exact h25, by omega, by omega, hc0, hc1⟩
    iapply aj_a7c hx0 hgp hsp hsl (y := z) hlr hg (by subst hz; sl_simp; exact h18)
      (by subst hz; sl_simp; exact zx32 (by omega)) hnj (by omega) (by omega) hi NEXT
      $$ HC HΦ Ha Hs HB HR HW HJ [Hh H8 Hb]
    unfold mblock; iframe; ipureintro; simp at hm ⊢; omega

set_option maxHeartbeats 8000000 in
/-- `40008bd8`: `realloc` failed. -/
theorem aj_bd8 {y g : Nat → BitVec 64} {os : OS} (hy : AJ x y) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ ajB x -∗ ajR x f nj Φ -∗ osIs os -∗ stdStreams os -∗
      WP (AExpr.run ⟨&to_string+0x710#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ ⟨H19, -⟩ ⟨-, -, -, -, Hl, -⟩ Hos HS
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HR := rtCtx_rt $$ HC
  ihave ⟨⟨%w, Hw⟩, -⟩ := slot_at (a := x 2 - 256) (b := y 2 + 136) 17 19 (by omega) (by rw [hy2]; bv_omega) $$ H19
  sl_step Hc
  sl_step Hc
  ihave ⟨-, H18⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 400)
    (tsW nj - 32 - 18) 18 (by unfold tsW at *; bv_omega)).1 $$ [Hl]
  · rw [show tsW nj - 32 - 18 + 18 = tsW nj - 32 by unfold tsW; omega]; iexact Hl
  iapply oom_part (by sl_simp; try exact hy0) (by sl_simp; try exact hy3) (by sl_simp; rw [hy2]; bv_omega) hpm
    $$ Hc HR [H18] Hos HS HΦ
  sl_simp; rw [hy2]; iapply slots_mv (by bv_omega) $$ H18

set_option maxHeartbeats 8000000 in
/-- `40008a50`: grow the buffer until `pos + 2 + len` fits. -/
theorem aj_a50 {y g : Nat → BitVec 64} {a b s : Addr} {cap pos i : Nat} {cs bs : List Byte}
    (hr : LR x y a b cap pos i) (hg : FAgS f g) (h18 : y 18 = s) (h12 : y 12 = BitVec.ofNat 64 cs.length)
    (h19 : y 19 = BitVec.ofNat 64 (pos + 2)) (h22 : y 22 = BitVec.ofNat 64 (pos + 1))
    (hnj : nj < 1000) (hfit2 : pos + 1 + cs.length ≤ 0x3fffffe7)
    (hi : i < 2 ^ 28) (NEXT : ajNx x f nj Φ pm a (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ □ objAt s (.str cs) -∗ ajB x -∗ ajR x f nj Φ -∗ rtWorld -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run ⟨&to_string+0x588#64, y, g⟩) {{ Φ }} := by
  generalize hm : 2 ^ 31 - cap = m
  induction m using Nat.strongRecOn generalizing y b cap bs with
  | ind m IH =>
  have hr' := hr
  obtain ⟨⟨hy, hy2⟩, h8, h9, h27, h20, h21, h23, h24, h25, hple, hplt, hc0, hc1⟩ := hr
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Ha #Hs HB HR HW HJ Hm
  ihave #Hc := rtCtx_text $$ HC
  ihave %hcs := (show objAt s (.str cs) ⊢ ⌜cs.length ≤ maxStrLen⌝ from by
    unfold objAt objRo; simp only [objRest]
    iintro ⟨-, -, -, %h, -⟩; ipureintro; exact h) $$ Hs
  have hcl : cs.length < 2 ^ 30 := by unfold maxStrLen at hcs; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [h12, zext_sh (by omega)]
  sl_step Hc
  sl_cases hb
  · rw [h19, h27] at hb
    have hlt : cap < cs.length + (pos + 2) := by bv_omega
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [h27, shl1, if_pos (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
    sl_step Hc
    sl_step Hc
    ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hdig, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
      errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
    ihave ⟨H10, HR⟩ := ajR_top 10 (by omega) $$ HR
    ihave %hmb := (show mblock b cap bs ⊢ ⌜bs.length = cap⌝ from by
      unfold mblock; iintro ⟨%h, -⟩; ipureintro; exact h.2.2.2) $$ Hm
    sl_regs y' hy'
    have M := realloc_spec y' g os (by subst hy'; sl_simp; try exact hy0) (by subst hy'; sl_simp; try exact hy3)
      (by subst hy'; sl_simp; rw [hy2]; bv_omega) bs Φ
    subst hy'
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
    iapply M $$ Hc Hos He HA [H10] [Hm]
    · rw [hy2]; iapply slots_mv (by bv_omega) $$ H10
    · iright; rw [h9, hmb]; iexact Hm
    iintro %x' %hcl Hres HA H10 Hos He
    ihave HR := HR $$ [H10]
    · rw [hy2]; iapply slots_mv (by bv_omega) $$ H10
    have hx'2 : x' 2 = x 2 - 256 := by rw [hcl 2 (by decide)]; sl_simp; exact hy2
    have hcx : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: 26 :: 27 ::
        callerSaved) := Clobbers.trans (by eclobu hy) (hcl.mono (by simp [callerSaved]))
    have e : ∀ j, j ∉ 1 :: 9 :: 27 :: callerSaved → x' j = y j := by
      intro j hj
      rw [hcl j (by simp [callerSaved] at hj ⊢; omega)]
      simp [callerSaved] at hj
      simp [updX, show j ≠ 1 by omega, show j ≠ 10 by omega, show j ≠ 11 by omega, show j ≠ 12 by omega,
        show j ≠ 15 by omega, show j ≠ 27 by omega]
    rw [show (1073777220#64 &&& 18446744073709551614#64) = &to_string+0x57c#64 from rfl,
      show (BitVec.ofNat 64 (2 * cap)).toNat = 2 * cap by simp; omega]
    icases Hres with (⟨(%h0 | %⟨heq, hle⟩), -⟩ | Hm)
    · sl_step Hc
      sl_step Hc
      rw [if_pos (by rw [h0, hcx 0 (by decide), hx0])]
      iapply aj_bd8 hx0 hgp hsp hsl (y := updX x' 9 (x' 10)) ⟨by eclobu hcx, by sl_simp; exact hx'2⟩
        $$ HC HΦ HB HR Hos HS
    · exfalso; omega
    · ihave %hmb' := (show mblock (x' 10) (2 * cap) (bs ++ List.replicate (2 * cap - bs.length) 0) ⊢
        ⌜16 ≤ (x' 10).toNat⌝ from by unfold mblock; iintro ⟨%h, -⟩; ipureintro; exact h.2.1) $$ Hm
      ihave ⟨%hsp', -, -, #Hsr⟩ := (show objAt s (.str cs) ⊢ iprop(⌜_⌝ ∗ tyIs s (.str cs) ∗
        ptsN s .discard rwPerm 4 0 ∗ objRest s (.str cs)) from .rfl) $$ Hs
      simp only [objRest]
      icases Hsr with ⟨-, #Hl, -⟩
      have ex18 : x' 18 = s := by rw [e 18 (by decide)]; exact h18
      sl_step Hc
      sl_step Hc
      rw [if_neg (by rw [hcx 0 (by decide), hx0]; intro h; rw [h] at hmb'; simp at hmb')]
      sl_step Hc with Hl
      sl_regs z hz
      have hlr : LR x z a (x' 10) (2 * cap) pos i := by
        subst hz
        refine ⟨⟨by eclobu hcx, by sl_simp; exact hx'2⟩, ?_⟩
        sl_simp
        rw [e 8 (by decide), e 20 (by decide), e 21 (by decide), e 23 (by decide), e 24 (by decide),
          e 25 (by decide)]
        refine ⟨h8, trivial, ?_, h20, h21, h23, h24, h25, by omega, by omega, by omega, by omega⟩
        rw [hcl 27 (by decide)]; sl_simp
      iapply IH (2 ^ 31 - 2 * cap) (by omega) hlr (by subst hz; sl_simp; exact ex18)
        (by subst hz; sl_simp; exact sx32 (by omega)) (by subst hz; sl_simp; rw [e 19 (by decide)]; exact h19)
        (by subst hz; sl_simp; rw [e 22 (by decide)]; exact h22) rfl
        $$ HC HΦ Ha Hs HB HR [Hos HS He HA HH Hbn Hdig Hsd] HJ Hm
      unfold rtWorld; iexists os; iframe
  · rw [h19, h27] at hb
    sl_regs z hz
    iapply aj_a60 hx0 hgp hsp hsl (y := z) (hr'.clob (by subst hz; eclobu (fun _ _ => rfl))) hg
      (by subst hz; sl_simp; exact h18) (by subst hz; sl_simp) (by subst hz; sl_simp; exact h22) hnj
      (by bv_omega) (by omega) hi NEXT $$ HC HΦ Ha Hs HB HR HW HJ Hm

set_option maxHeartbeats 8000000 in
/-- `40008a18`: the joined length must stay below the string limit. -/
theorem aj_a18 {y g : Nat → BitVec 64} {a b s : Addr} {cap pos i : Nat} {cs bs : List Byte}
    (hr : LR x y a b cap pos i) (hg : FAgS f g) (h18 : y 18 = s) (h12 : y 12 = BitVec.ofNat 64 cs.length)
    (h15 : y 15 = BitVec.ofNat 64 cs.length) (hnj : nj < 1000) (hi : i < 2 ^ 28)
    (NEXT : ajNx x f nj Φ pm a (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ □ objAt s (.str cs) -∗ ajB x -∗ ajR x f nj Φ -∗ rtWorld -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run ⟨&to_string+0x550#64, y, g⟩) {{ Φ }} := by
  have hr' := hr
  obtain ⟨⟨hy, hy2⟩, h8, h9, h27, h20, h21, h23, h24, h25, hple, hplt, hc0, hc1⟩ := hr
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Ha #Hs HB HR HW HJ Hm
  ihave #Hc := rtCtx_text $$ HC
  ihave %hcs := (show objAt s (.str cs) ⊢ ⌜cs.length ≤ maxStrLen⌝ from by
    unfold objAt objRo; simp only [objRest]
    iintro ⟨-, -, -, %h, -⟩; ipureintro; exact h) $$ Hs
  have hcl : cs.length < 2 ^ 30 := by unfold maxStrLen at hcs; omega
  sl_step Hc
  sl_step Hc
  rw [h20, h15]
  sl_step Hc
  sl_cases hb
  · rw [h24] at hb
    have hbig : 0x3fffffe7 < pos + 1 + cs.length := by bv_omega
    ihave %hpm := rtCtx_pm $$ HC
    ihave #HF := rtCtx_fmt $$ HC
    ihave #HR' := rtCtx_rt $$ HC
    ihave #HI := rtCtx_ro $$ HC
    ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
      errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
    icases HB with ⟨H19, -⟩
    ihave ⟨⟨%w, Hw⟩, -⟩ := slot_at (a := x 2 - 256) (b := y 2 + 136) 17 19 (by omega) (by rw [hy2]; bv_omega) $$ H19
    ihave ⟨H170, -⟩ := ajR_top 170 (by omega) $$ HR
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave HM := roImg_str (pm := pm) 2820 strLenMsg (by decide +kernel) (by decide) $$ HI
    iapply js_error_lit (fs := strLenMsg) (by sl_simp; try exact hy0) (by sl_simp; try exact hy3)
      (by sl_simp; rw [hy2]; bv_omega) (by sl_simp; rw [hy2]; unfold tsW at hsl; bv_omega) hpm hpm
      (by decide) (by decide) (by decide)
      $$ Hc HF HR' [H170] Hos HS [HM] Hbn Hd HΦ
    · sl_simp; rw [hy2]; iapply slots_mv (by bv_omega) $$ H170
    · sl_simp; iexact HM
  · rw [h24] at hb
    have hfit2 : pos + 1 + cs.length ≤ 0x3fffffe7 := by bv_omega
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    iapply aj_a50 hx0 hgp hsp hsl (y := z) (hr'.clob (by subst hz; eclobu (fun _ _ => rfl))) hg
      (by subst hz; sl_simp; exact h18) (by subst hz; sl_simp; exact h12)
      (by subst hz; sl_simp; rw [h20]; apply BitVec.eq_of_toNat_eq; simp)
      (by subst hz; sl_simp; apply BitVec.eq_of_toNat_eq; simp; try omega) hnj hfit2 hi NEXT
      $$ HC HΦ Ha Hs HB HR HW HJ Hm

set_option maxHeartbeats 8000000 in
/-- `40008aec`: a `null`/`undefined` element joins as `""`, a fresh empty string. -/
theorem aj_aec {y g : Nat → BitVec 64} {a b : Addr} {cap pos i : Nat} {bs : List Byte}
    (hr : LR x y a b cap pos i) (hg : FAgS f g) (hnj : nj < 1000) (hi : i < 2 ^ 28)
    (NEXT : ajNx x f nj Φ pm a (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ ajB x -∗ ajR x f nj Φ -∗ rtWorld -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run ⟨&to_string+0x624#64, y, g⟩) {{ Φ }} := by
  have hr' := hr
  obtain ⟨⟨hy, hy2⟩, h8, h9, h27, h20, h21, h23, h24, h25, hple, hplt, hc0, hc1⟩ := hr
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Ha HB HR HW HJ Hm
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HRo := rtCtx_rt $$ HC
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave ⟨H6, HR⟩ := ajR_top 6 (by omega) $$ HR
  sl_step Hc
  sl_step Hc
  sl_regs y' hy'
  have M := malloc_spec y' g os (by subst hy'; sl_simp; try exact hy0) (by subst hy'; sl_simp; try exact hy3)
    (by subst hy'; sl_simp; rw [hy2]; bv_omega) Φ
  subst hy'
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
  iapply M $$ Hc Hos He HA [H6]
  · rw [hy2]; iapply slots_mv (by bv_omega) $$ H6
  iintro %x' %hcl Hres HA H6 Hos He
  ihave HR := HR $$ [H6]
  · rw [hy2]; iapply slots_mv (by bv_omega) $$ H6
  have hx'2 : x' 2 = x 2 - 256 := by rw [hcl 2 (by decide)]; sl_simp; exact hy2
  have hcx : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: 23 :: 24 :: 25 :: 26 :: 27 ::
      callerSaved) := Clobbers.trans (by eclobu hy) (hcl.mono (by simp [callerSaved]))
  have e : ∀ j, j ∉ 1 :: callerSaved → x' j = y j := by
    intro j hj
    rw [hcl j (by simp [callerSaved] at hj ⊢; omega)]
    simp [callerSaved] at hj
    simp [updX, show j ≠ 1 by omega, show j ≠ 10 by omega]
  have h0 : x' 0 = 0 := by rw [e 0 (by decide)]; exact hy0
  rw [show (1073777396#64 &&& 18446744073709551614#64) = &to_string+0x62c#64 from rfl]
  sl_step Hc
  sl_step Hc
  sl_cases hz
  · ihave ⟨H16, -⟩ := ajR_top 16 (by omega) $$ HR
    icases HB with ⟨H19, -⟩
    ihave ⟨⟨%w, Hw⟩, -⟩ := slot_at (a := x 2 - 256) (b := x 2 - 256 + 136) 17 19 (by omega) (by bv_omega) $$ H19
    iapply ts_c04 (by sl_simp; try exact h0) (by sl_simp; rw [e 3 (by decide)]; exact hy3)
      (by sl_simp; rw [hx'2]; bv_omega) hpm (by sl_simp; rw [hx'2]; unfold tsW at hsl; bv_omega)
      $$ Hc HRo [H16] [Hw] Hos HS HΦ
    · sl_simp; rw [hx'2]; iapply slots_mv (by bv_omega) $$ H16
    · sl_simp; rw [hx'2]; iexists w; iexact Hw
  icases Hres with (%hm | Hm)
  · exact absurd hm hz
  unfold mblock
  icases Hm with ⟨%hmb, -, -, Hm⟩
  rw [zeros9]
  ihave ⟨H8, H1⟩ := (bytesQ_append _ _ _).1 $$ Hm
  rw [← ptsN_eq_bytes]
  ihave H1 := (show bytesQ (x' 10 + BitVec.ofNat 64 (bytesOf 8 0#64).length) (.own 1) rwPerm (bytesOf 1 0#8) ⊢
    ptsN (x' 10 + 8#64) (.own 1) rwPerm 1 0#8 from by rw [ptsN_eq_bytes]; exact .rfl) $$ H1
  have h10 : (updX x' 18 (x' 10)) 10 = x' 10 := by sl_simp
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave ⟨Ht, Hl⟩ := ptsN8_zero.1 $$ H8
  ihave Hn := (show ptsN (x' 10 + 8#64) (.own 1) rwPerm 1 0#8 ⊢
      bytesQ (x' 10 + 8#64) (.own 1) rwPerm ([] ++ [0]) from by rw [ptsN_eq_bytes]; exact .rfl) $$ H1
  imod bytesQ_persist _ _ _ $$ Hn with #Hn
  imod ptsN_persist 4 _ _ _ $$ Hl with #Hl
  iapply wp_ptsN_user (n := 3) $$ Ht
  iintro %hu Ht
  have hp : (x' 10).toNat % 16 = 0 ∧ 16 ≤ (x' 10).toNat ∧ (x' 10).toNat < 2 ^ 38 := by
    refine ⟨hmb.1, hmb.2.1, ?_⟩
    simpa [UserAddr, Sys.userTop] using hu.1
  ihave Ht := (show ptsN (x' 10) (.own 1) rwPerm (3+1) 0#32 ⊢
    ptsN (x' 10) (.own 1) rwPerm 4 (Kind.str []).code from .rfl) $$ Ht
  imod heap_alloc (k := .str []) hp $$ HH Ht [] [] with ⟨HH, #Ho⟩
  · simp only [objRest]
    isplitr
    · ipureintro; simp [maxStrLen]
    isplitl []
    · iexact Hl
    · iexact Hn
  · simp only [objBody]; iempintro
  have hz : Clobbers y (updX (updX (updX x' 18 (x' 10)) 15 0) 12 0) (1 :: 18 :: 19 :: 22 :: callerSaved) := by
    intro j hj
    simp [callerSaved] at hj
    simp [updX, show j ≠ 18 by omega, show j ≠ 15 by omega, show j ≠ 12 by omega]
    exact e j (by simp [callerSaved]; omega)
  iapply aj_a18 hx0 hgp hsp hsl (hr'.clob hz) hg (by sl_simp) (cs := []) (by sl_simp; rfl) (by sl_simp; rfl)
    (bs := bs) hnj hi NEXT $$ HC HΦ Ha Ho HB HR [HH HA Hos He HS Hbn Hd Hsd] HJ [Hm]
  · unfold rtWorld; iexists os; iframe
  · unfold mblock; iexact Hm

set_option maxHeartbeats 8000000 in
/-- `40008a08`: back from the recursive `to_string(v)`: `s = result; len = s->len`. -/
theorem aj_a08 {y g : Nat → BitVec 64} {a b s : Addr} {cap pos i : Nat} {cs bs : List Byte}
    (hr : LR x y a b cap pos i) (hg : FAgS f g) (h10 : y 10 = s) (hnj : nj < 1000) (hi : i < 2 ^ 28)
    (NEXT : ajNx x f nj Φ pm a (i + 1)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ □ objAt s (.str cs) -∗ ajB x -∗ ajR x f nj Φ -∗ rtWorld -∗
      joinSt (nj + 1) -∗ mblock b cap bs -∗ WP (AExpr.run ⟨&to_string+0x540#64, y, g⟩) {{ Φ }} := by
  have hr' := hr
  obtain ⟨⟨hy, hy2⟩, h8, h9, h27, h20, h21, h23, h24, h25, hple, hplt, hc0, hc1⟩ := hr
  iintro #HC #HΦ #Ha #Hs HB HR HW HJ Hm
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hsp', -, #Hsr⟩ := (show objAt s (.str cs) ⊢ iprop(⌜_⌝ ∗ tyIs s (.str cs) ∗ ptsN s .discard rwPerm 4 0 ∗
    objRest s (.str cs)) from .rfl) $$ Hs
  simp only [objRest]
  icases Hsr with ⟨-, %hcs, #Hl, -⟩
  have hcl : cs.length < 2 ^ 30 := by unfold maxStrLen at hcs; omega
  rw [← h10]
  sl_step Hc with Hl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [sx32 (by omega)]
  sl_regs z hz
  have hlr : LR x z a b cap pos i := hr'.clob (by subst hz; eclobu (fun _ _ => rfl))
  iapply aj_a18 hx0 hgp hsp hsl (y := z) hlr hg (by subst hz; sl_simp; try exact h10)
    (by subst hz; sl_simp; try rfl) (by subst hz; sl_simp; rw [zext_sh (by omega)]) hnj hi NEXT
    $$ HC HΦ Ha Hs HB HR HW HJ Hm

set_option maxHeartbeats 8000000 in
/-- `400089ec`: element `i`: `null`/`undefined` join as `""`, others via `to_string`. -/
theorem aj_step {a : Addr} {i : Nat} (REC : tsSpec (nj + 1) pm) (hnj : nj < 1000) (hi : i < 2 ^ 28)
    (NEXT : ajNx x f nj Φ pm a (i + 1)) : ajNx x f nj Φ pm a i := by
  intro y g b cap pos hr hg
  have hr' := hr
  obtain ⟨⟨hy, hy2⟩, h8, h9, h27, h20, h21, h23, h24, h25, hple, hplt, hc0, hc1⟩ := hr
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Ha ⟨HB, HR, HJ, ⟨%bs, Hm⟩, %vs, %hiv, Hraw, #Hvs, Hcl⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hap, -⟩ := (show objAt a .arr ⊢ iprop(⌜a.toNat % 16 = 0 ∧ 16 ≤ a.toNat ∧ a.toNat < 2 ^ 38⌝ ∗ True)
    from by unfold objAt; iintro ⟨%h, -⟩; isplitr; · ipureintro; exact h
            · ipureintro; trivial) $$ Ha
  rw [← h8] at hap
  unfold arrRaw
  icases Hraw with ⟨%acap, %d, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  ihave ⟨%hdm, Hdh, Hdp, Hdb⟩ := (show mblock d (8 * acap) (wordsBytes vs ++ rest) ⊢
    iprop(⌜d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * acap < 2 ^ 64 ∧
      (wordsBytes vs ++ rest).length = 8 * acap⌝ ∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * acap)) ∗
      mpad d (8 * acap) ∗ bytesAt d rwPerm (wordsBytes vs ++ rest)) from .rfl) $$ Hdm
  ihave ⟨Hv, Hdb⟩ := arr_elem vs rest i d hiv $$ Hdb
  ihave #Hvi := (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hiv)) $$ Hvs
  rw [← h8]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [h21, shl3]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdh Hdp Hdb Hv]
  · ihave Hdb := Hdb $$ Hv
    unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, d, rest
    isplitr; · ipureintro; exact hac
    iframe; unfold mblock; iframe; ipureintro; exact hdm
  rw [h8]
  sl_cases hb
  · sl_regs z hz
    iapply aj_aec hx0 hgp hsp hsl (y := z) (hr'.clob (by subst hz; eclobu (fun _ _ => rfl))) hg hnj hi NEXT
      $$ HC HΦ Ha HB HR HW HJ Hm
  sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = x 2 - 256 := by subst hz; sl_simp; exact hy2
  have hlr : LR x z a b cap pos i := hr'.clob (by subst hz; eclobu (fun _ _ => rfl))
  ihave ⟨Hsl, HR⟩ := ajR_all hnj $$ HR
  iapply REC z g Φ (by subst hz; sl_simp; try exact hy0) (by subst hz; sl_simp; try exact hy3)
    (by rw [hz2]; bv_omega) (by rw [hz2]; unfold tsW at hsl ⊢; bv_omega) $$ HC HΦ [] [Hsl] HW HJ
  · subst hz; sl_simp; iexact Hvi
  · rw [hz2]; iexact Hsl
  iintro %x' %f' %cs %⟨hc, hf⟩ #Hs Hsl HW HJ
  ihave HR := HR $$ [Hsl]
  · rw [hz2]; iexact Hsl
  have hz1 : z 1 &&& 18446744073709551614#64 = &to_string+0x540#64 := by subst hz; sl_simp; try rfl
  rw [hz1]
  iapply aj_a08 hx0 hgp hsp hsl (y := x') (hlr.clob (hc.mono (fun j hj => List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))))
    (fun r a b c => (hf r a b c).trans (hg r a b c)) rfl hnj hi NEXT $$ HC HΦ Ha Hs HB HR HW HJ Hm

omit hx0 hgp hsp hsl in
/-- No array holds `2^28` elements. -/
theorem aj_big {a : Addr} {i : Nat} (hi : 2 ^ 28 ≤ i) : ajNx x f nj Φ pm a i := by
  intro y g b cap pos _ _
  iintro #HC #HΦ #Ha ⟨-, -, -, -, %vs, %hiv, Hraw, -⟩
  unfold arrRaw
  icases Hraw with ⟨%acap, %d, %rest, %hac, -⟩
  exfalso; omega

/-- The join loop, from any index. -/
theorem aj_loop {a : Addr} (REC : tsSpec (nj + 1) pm) (hnj : nj < 1000) (i : Nat) :
    ajNx x f nj Φ pm a i := by
  generalize hk : 2 ^ 28 - i = k
  induction k generalizing i with
  | zero => exact aj_big (by omega)
  | succ k IH => exact aj_step hx0 hgp hsp hsl REC hnj (by omega) (IH (i + 1) (by omega))

end aj

/-- `to_string`'s state in the array case, with `s10` saved. -/
abbrev tsS (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(slots (x 2 - 256) 20 ∗ sv (x 2 - 96) (x 26) ∗ slots (x 2 - 88) 7 ∗ sv (x 2 - 32) (x 18) ∗
    sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1) ∗
    slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - 32) ∗ rtWorld ∗ joinSt nj ∗ tsK x f nj Φ)

theorem tsS_mk {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} :
    ⊢ slots (x 2 - 256) 20 -∗ sv (x 2 - 96) (x 26) -∗ slots (x 2 - 88) 7 -∗ sv (x 2 - 32) (x 18) -∗
      sv (x 2 - 24) (x 9) -∗ sv (x 2 - 16) (x 8) -∗ sv (x 2 - 8) (x 1) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - 32) -∗ rtWorld -∗ joinSt nj -∗ tsK x f nj Φ -∗
      tsS x f nj Φ := by
  iintro H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [H6]; · iexact H6
  isplitl [H7]; · iexact H7
  isplitl [H8]; · iexact H8
  isplitl [H9]; · iexact H9
  isplitl [H10]; · iexact H10
  iexact H11

omit HG in
theorem tsS_slots (x : Nat → BitVec 64) {w : BitVec 64} :
    slots (x 2 - 256) 20 ∗ sv (x 2 - 96) w ∗ slots (x 2 - 88) 7 ⊢ slots (x 2 - 256) 28 := by
  iintro ⟨Hs, H, H7⟩
  iapply (slots_split (a := x 2 - 256) (b := x 2 - 96) 20 8 (by bv_omega)).2
  iframe Hs
  iapply slots_succ.2; isplitl [H]; · iexists _; iexact H
  iapply slots_mv (by bv_omega) $$ H7

omit G HG in
theorem lo_inc {nj : Nat} (h : nj < 1000) :
    BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 nj + 1#64))) =
      BitVec.ofNat 32 (nj + 1) := by
  have h1 : BitVec.ofNat 64 nj < 1000#64 := by bv_omega
  have h2 : BitVec.ofNat 32 (nj + 1) = (BitVec.ofNat 64 nj + 1#64).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [h2]
  generalize BitVec.ofNat 64 nj = w at *
  bv_decide

omit G HG in
theorem slt_nj {nj : Nat} (h : nj ≤ 1000) : (!BitVec.slt 0#64 (BitVec.ofNat 64 nj)) = true ↔ nj = 0 := by
  have h1 : BitVec.ofNat 64 nj < 1001#64 := by bv_omega
  constructor
  · intro hb
    have hw : BitVec.ofNat 64 nj = 0#64 := by
      generalize BitVec.ofNat 64 nj = w at *; bv_decide
    have := congrArg BitVec.toNat hw; simp at this; omega
  · rintro rfl; decide

/-- "RangeError: Maximum call stack size exceeded" -/
def stackMsg : List Byte :=
  "RangeError: Maximum call stack size exceeded".toList.map fun ch => BitVec.ofNat 8 ch.toNat

section arr
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- `40008584`: the array is already being joined: `return str_new("", 0)`. -/
theorem ts_cyc {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsS x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0xbc#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  have hW := tsW_ge nj
  iintro #HC #HΦ ⟨Hs20, H26, Hs7, H0, H1, H2, H3, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc with H2
  sl_step Hc with H26
  sl_step Hc with H3
  sl_step Hc with H1
  sl_step Hc with H0
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hcz : Clobbers x z callerSaved := by rw [← hz]; restore_clob hy
  have hz2 : z 2 = x 2 := by rw [← hz]; sl_simp; rw [hy2]; bv_omega
  ihave Hs := tsS_slots x $$ [Hs20 H26 Hs7]
  · iframe
  ihave Hall := ts_close x (tsW nj) (by omega) hsl $$ [Hl Hs H0 H1 H2 H3]
  · iframe
  ihave ⟨Hlo, Hs⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1392)
    (tsW nj - 174) 174 (by unfold tsW at *; bv_omega)).1 $$ [Hall]
  · rw [show tsW nj - 174 + 174 = tsW nj by omega]; iexact Hall
  iapply str_new_spec (x := z) (bs := []) (ps := rwPerm) (dq := .own 1)
    (by rw [hcz 0 (by decide)]; exact hx0) (by rw [hcz 3 (by decide)]; exact hgp)
    (by rw [hz2]; exact hsp) (by rw [hz2]; unfold tsW at hsl; omega) rfl
    (by rw [← hz]; sl_simp; try rfl) $$ HC HΦ [Hs] HW []
  · rw [hz2]; iexact Hs
  · simp only [bytesQ_nil]; iempintro
  iintro %x' %hc Ho - Hs HW
  have hz1 : z 1 = x 1 := hcz 1 (by decide)
  rw [hz1]
  iapply K $$ %x' %g %([] : List Byte) [] Ho [Hlo Hs] HW HJ
  · ipureintro; exact ⟨hcz.trans hc, hg⟩
  ihave Hall := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1392)
    (tsW nj - 174) 174 (by unfold tsW at *; bv_omega)).2 $$ [Hlo Hs]
  · iframe Hlo; rw [hz2]; iexact Hs
  rw [show tsW nj - 174 + 174 = tsW nj by omega]; iexact Hall

set_option maxHeartbeats 8000000 in
/-- `40008b94`: arrays nested 1000 deep: `RangeError`. -/
theorem ts_deep {y g : Nat → BitVec 64} (hy : TS x y) (hnj : nj = 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsS x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0x6cc#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  subst hnj
  iintro #HC #HΦ ⟨Hs20, -, Hs7, -, -, -, -, Hl, HW, -, -⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HR := rtCtx_rt $$ HC
  ihave #HF := rtCtx_fmt $$ HC
  ihave #HI := rtCtx_ro $$ HC
  ihave ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave ⟨-, Hs3⟩ := (slots_split (a := x 2 - 256) (b := x 2 - 120) 17 3 (by bv_omega)).1 $$ Hs20
  ihave ⟨⟨%w0, H17⟩, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave ⟨-, Hs3⟩ := slots_succ.1 $$ Hs3
  ihave ⟨⟨%w2, H19⟩, -⟩ := slots_succ.1 $$ Hs3
  ihave ⟨⟨%v0, V0⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v1, V1⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v2, V2⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v3, V3⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v4, V4⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v5, V5⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v6, V6⟩, -⟩ := slots_succ.1 $$ Hs7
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
  sl_step Hc
  ihave HM := roImg_str (pm := pm) 1780 stackMsg (by decide +kernel) (by decide) $$ HI
  iapply js_error_lit (fs := stackMsg) (by sl_simp; try exact hy0) (by sl_simp; try exact hy3)
    (by sl_simp; rw [hy2]; bv_omega) (by sl_simp; rw [hy2]; unfold tsW at hsl; bv_omega) hpm hpm
    (by decide) (by decide) (by decide) $$ Hc HF HR [Hl] Hos HS [HM] Hbn Hd HΦ
  · sl_simp; rw [hy2]; unfold tsW; iapply slots_mv (by bv_omega) $$ Hl
  · sl_simp; iexact HM

set_option maxHeartbeats 16000000 in
/-- `40008980`: push `a` on `joining`, allocate the 64-byte buffer and enter the join loop. -/
theorem ts_980 {y g : Nat → BitVec 64} {a : Addr} (REC : tsSpec (nj + 1) pm) (hy : TS x y) (hg : FAgS f g)
    (h8 : y 8 = a) (h11 : y 11 = BitVec.ofNat 64 (8 * nj)) (h12 : y 12 = joinA)
    (h18 : y 18 = BitVec.ofNat 64 nj) (hnj : nj < 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ tsS x f nj Φ -∗
      WP (AExpr.run ⟨&to_string+0x4b8#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  have hW := tsW_ge nj
  iintro #HC #HΦ #Ha ⟨Hs20, H26, Hs7, H0, H1, H2, H3, Hl, HW, HJ, K⟩
  unfold joinSt
  icases HJ with ⟨%hnj', Hn, Hj⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HRo := rtCtx_rt $$ HC
  ihave ⟨Hjw, Hjc⟩ := slot_at (a := joinA) (b := joinA + BitVec.ofNat 64 (8 * nj)) nj 1000 (by omega) rfl $$ Hj
  icases Hjw with ⟨%jw, Hjw⟩
  rw [← h8]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hn
  sl_step Hc with Hjw
  rw [h18, lo_inc hnj]
  ihave HJ : joinSt (nj + 1) $$ [Hn Hjw Hjc]
  · unfold joinSt; isplitr; · ipureintro; omega
    iframe Hn; iapply Hjc; iexists _; iexact Hjw
  ihave HR : ajR x f nj Φ $$ [H0 H1 H2 H3 Hl K]
  · isplitl [H0]; · iexact H0
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    isplitl [H3]; · iexact H3
    isplitl [Hl]; · iexact Hl
    iexact K
  ihave ⟨H6, HR⟩ := ajR_top 6 (by omega) $$ HR
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  sl_step Hc
  sl_regs y1 hy1
  have M := malloc_spec y1 g os (by subst hy1; sl_simp; try exact hy0) (by subst hy1; sl_simp; try exact hy3)
    (by subst hy1; sl_simp; rw [hy2]; bv_omega) Φ
  subst hy1
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
  iapply M $$ Hc Hos He HA [H6]
  · rw [hy2]; iapply slots_mv (by bv_omega) $$ H6
  iintro %x' %hcl Hres HA H6 Hos He
  ihave HR := HR $$ [H6]
  · rw [hy2]; iapply slots_mv (by bv_omega) $$ H6
  have e : ∀ j, j ∉ 1 :: callerSaved → x' j = y j := by
    intro j hj
    rw [hcl j (by simp [callerSaved] at hj ⊢; omega)]
    simp [callerSaved] at hj
    simp [updX, show j ≠ 1 by omega, show j ≠ 10 by omega, show j ≠ 12 by omega, show j ≠ 15 by omega]
  have hx'2 : x' 2 = x 2 - 256 := by rw [e 2 (by decide)]; exact hy2
  have h0 : x' 0 = 0 := by rw [e 0 (by decide)]; exact hy0
  have hx8 : x' 8 = y 8 := e 8 (by decide)
  ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hd Hsd]
  · unfold rtWorld; iexists os; iframe
  rw [show (1073777048#64 &&& 18446744073709551614#64) = &to_string+0x4d0#64 from rfl]
  ihave ⟨Hs19, Hs1⟩ := (slots_split (a := x 2 - 256) (b := x 2 - 104) 19 1 (by bv_omega)).1 $$ Hs20
  ihave ⟨⟨%w19, H19⟩, -⟩ := slots_succ.1 $$ Hs1
  ihave ⟨⟨%v0, V0⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v1, V1⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v2, V2⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v3, V3⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v4, V4⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v5, V5⟩, Hs7⟩ := slots_succ.1 $$ Hs7
  ihave ⟨⟨%v6, V6⟩, -⟩ := slots_succ.1 $$ Hs7
  sl_step Hc
  sl_step Hc
  sl_cases hz
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave ⟨H16, -⟩ := ajR_top 16 (by omega) $$ HR
    ihave ⟨⟨%w, Hw⟩, -⟩ := slot_at (a := x 2 - 256) (b := x 2 - 256 + 136) 17 19 (by omega) (by bv_omega) $$ Hs19
    ihave ⟨%os, Hos, HS, -⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
      errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
    iapply ts_c04 (by sl_simp; try exact h0) (by sl_simp; rw [e 3 (by decide)]; exact hy3)
      (by sl_simp; rw [hx'2]; bv_omega) hpm (by sl_simp; rw [hx'2]; unfold tsW at hsl; bv_omega)
      $$ Hc HRo [H16] [Hw] Hos HS HΦ
    · sl_simp; rw [hx'2]; iapply slots_mv (by bv_omega) $$ H16
    · sl_simp; rw [hx'2]; iexists w; iexact Hw
  icases Hres with (%hm | Hm)
  · exact absurd hm hz
  ihave ⟨%vs, Hr, #Hvs, Hcl⟩ := rtWorld_arr $$ Ha HW
  ihave ⟨%hap, -⟩ := (show objAt (y 8) .arr ⊢ iprop(⌜(y 8).toNat % 16 = 0 ∧ 16 ≤ (y 8).toNat ∧ (y 8).toNat < 2 ^ 38⌝ ∗ True)
    from by unfold objAt; iintro ⟨%h, -⟩; isplitr; · ipureintro; exact h
            · ipureintro; trivial) $$ Ha
  unfold arrRaw
  icases Hr with ⟨%acap, %d, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have hxe : ∀ j, 19 ≤ j → j ≤ 27 → x' j = x j := fun j a b => by
    rw [e j (by simp [callerSaved]; omega)]; exact hy j (by simp [callerSaved]; omega)
  have hvl : vs.length < 2 ^ 28 := by omega
  rw [hxe 20 (by omega) (by omega), hxe 21 (by omega) (by omega), hxe 27 (by omega) (by omega), sx32 (by omega)]
  sl_cases hl0
  · sl_regs z hz
    have hv0 : vs.length = 0 := by
      have := congrArg BitVec.toNat hl0; simp at this; omega
    ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdm]
    · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists acap, d, rest; iframe; ipureintro; exact hac
    have hcz : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: 20 :: 21 :: 26 :: 27 :: callerSaved) := by
      intro j hj
      simp [callerSaved] at hj
      subst hz
      simp [updX, show j ≠ 9 by omega, show j ≠ 15 by omega, show j ≠ 21 by omega, show j ≠ 20 by omega,
        show j ≠ 27 by omega]
      rw [e j (by simp [callerSaved]; omega)]; exact hy j (by simp [callerSaved]; omega)
    iapply aj_abc hx0 hgp hsp hsl (y := z) (pos := 0) hcz (by subst hz; sl_simp; exact hx'2) hg
      (by subst hz; sl_simp; rw [e 18 (by decide)]; exact h18) (by subst hz; sl_simp; rfl)
      (by subst hz; sl_simp) hnj (by omega) $$ HC HΦ [Hs19 H19 H26 V0 V1 V2 V3 V4 V5 V6] HR HW HJ Hm
    isplitl [Hs19]; · iexact Hs19
    isplitl [H19]; · iexact H19
    isplitl [H26]; · iexact H26
    isplitl [V0 V1 V2 V3]
    · iapply slots_succ.2; isplitl [V0]; · iexists _; iexact V0
      iapply slots_succ.2; isplitl [V1]; · iexists _; iexact V1
      iapply slots_succ.2; isplitl [V2]; · iexists _; iexact V2
      iapply slots_succ.2; isplitl [V3]; · iexists _; iexact V3
      simp only [slots]; iempintro
    isplitl [V4]; · iapply ptsN_mv (by bv_omega) $$ V4
    isplitl [V5]; · iapply ptsN_mv (by bv_omega) $$ V5
    iexists _; iapply ptsN_mv (by bv_omega) $$ V6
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
  sl_regs z hz
  rw [hxe 23 (by omega) (by omega), hxe 24 (by omega) (by omega), hxe 25 (by omega) (by omega),
    hxe 19 (by omega) (by omega), hxe 22 (by omega) (by omega)]
  have hv0 : 0 < vs.length := by
    rcases Nat.eq_zero_or_pos vs.length with h | h
    · exact absurd (by rw [h]; rfl) hl0
    · exact h
  have hlr : LR x z (y 8) (x' 10) 64 0 0 := by
    subst hz
    refine ⟨⟨?_, by sl_simp; exact hx'2⟩, by sl_simp; exact hx8, by sl_simp, by sl_simp; try rfl,
      by sl_simp; try rfl, by sl_simp; try rfl, by sl_simp; try rfl, by sl_simp; try rfl, by sl_simp; try rfl,
      by omega, by omega, by omega, by omega⟩
    intro j hj
    simp [callerSaved] at hj
    simp [updX, show j ≠ 9 by omega, show j ≠ 15 by omega, show j ≠ 21 by omega, show j ≠ 20 by omega,
      show j ≠ 27 by omega, show j ≠ 23 by omega, show j ≠ 24 by omega, show j ≠ 25 by omega]
    rw [e j (by simp [callerSaved]; omega)]; exact hy j (by simp [callerSaved]; omega)
  iapply aj_loop hx0 hgp hsp hsl REC hnj 0 z g (x' 10) 64 0 hlr hg $$ HC HΦ Ha
  isplitl [Hs19 H19 H26 V0 V1 V2 V3 V4 V5 V6]
  · isplitl [Hs19]; · iexact Hs19
    isplitl [H19]; · iexact H19
    isplitl [H26]; · iexact H26
    isplitl [V0]; · iexact V0
    isplitl [V1]; · iapply ptsN_mv (by bv_omega) $$ V1
    isplitl [V2]; · iapply ptsN_mv (by bv_omega) $$ V2
    isplitl [V3]; · iapply ptsN_mv (by bv_omega) $$ V3
    isplitl [V4]; · iapply ptsN_mv (by bv_omega) $$ V4
    isplitl [V5]; · iapply ptsN_mv (by bv_omega) $$ V5
    iapply ptsN_mv (by bv_omega) $$ V6
  isplitl [HR]; · iexact HR
  isplitl [HJ]; · iexact HJ
  isplitl [Hm]; · iexists _; iexact Hm
  iexists vs
  isplitr; · ipureintro; exact hv0
  isplitl [Hal Hacap Hpad Hd Hdm]
  · unfold arrRaw; iexists acap, d, rest; iframe; ipureintro; exact hac
  iframe Hvs; iexact Hcl

set_option maxHeartbeats 8000000 in
/-- `40008b8c`: `a` is not on `joining`: fail at depth 1000, else push it. -/
theorem ts_b8c {y g : Nat → BitVec 64} {a : Addr} (REC : nj < 1000 → tsSpec (nj + 1) pm) (hy : TS x y)
    (hg : FAgS f g) (h8 : y 8 = a) (h11 : y 11 = BitVec.ofNat 64 (8 * nj)) (h12 : y 12 = joinA)
    (h18 : y 18 = BitVec.ofNat 64 nj) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ tsS x f nj Φ -∗
      WP (AExpr.run ⟨&to_string+0x6c4#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  iintro #HC #HΦ #Ha H
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_regs z hz
    simp only [h18, hy0, BitVec.zero_add] at hb
    have hne : nj ≠ 1000 := by intro h; subst h; exact hb (by decide)
    iapply ts_980 hx0 hgp hsp hsl (y := z) (REC (by omega))
      ⟨by subst hz; eclobu hy, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h8) (by subst hz; sl_simp; exact h11) (by subst hz; sl_simp; exact h12)
      (by subst hz; sl_simp; exact h18) (by omega) $$ HC HΦ Ha H
  sl_regs z hz
  simp only [h18, hy0, BitVec.zero_add, Classical.not_not] at hb
  have he : nj = 1000 := by have := congrArg BitVec.toNat hb; simp at this; omega
  iapply ts_deep hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hy, by subst hz; sl_simp; exact hy2⟩ he
    $$ HC HΦ H

set_option maxHeartbeats 8000000 in
/-- `4000857c`: scan `joining[k..nj)` for `a`. -/
theorem ts_scan {a : Addr} (REC : nj < 1000 → tsSpec (nj + 1) pm) (hnj : nj ≤ 1000) (n : Nat) :
    ∀ k, nj - k = n → k < nj → ∀ {y g : Nat → BitVec 64}, TS x y → FAgS f g → y 8 = a →
      y 11 = BitVec.ofNat 64 (8 * nj) → y 12 = joinA → y 13 = joinA + BitVec.ofNat 64 (8 * nj) →
      y 15 = joinA + BitVec.ofNat 64 (8 * k) → y 18 = BitVec.ofNat 64 nj →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ objAt a .arr -∗ tsS x f nj Φ -∗
        WP (AExpr.run ⟨&to_string+0xb4#64, y, g⟩) {{ Φ }} := by
  induction n with
  | zero => intro k hk hk'; omega
  | succ n IH =>
  intro k hk hkn y g hy' hg h8 h11 h12 h13 h15 h18
  have hy := hy'.1
  have hy2 := hy'.2
  iintro #HC #HΦ #Ha ⟨Hs20, H26, Hs7, H0, H1, H2, H3, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  unfold joinSt
  icases HJ with ⟨%hnj', Hn, Hj⟩
  ihave ⟨Hjw, Hjc⟩ := slot_at (a := joinA) (b := joinA + BitVec.ofNat 64 (8 * k)) k 1000 (by omega) rfl $$ Hj
  icases Hjw with ⟨%jw, Hjw⟩
  sl_step Hc
  ihave HJ : joinSt nj $$ [Hn Hjw Hjc]
  · unfold joinSt; isplitr; · ipureintro; omega
    iframe Hn; iapply Hjc; iexists _; iexact Hjw
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    sl_step Hc
    sl_cases hb2
    · sl_regs z hz
      rw [h15, h13] at hb2
      have hk1 : k + 1 = nj := by bv_omega
      iapply ts_b8c hx0 hgp hsp hsl (y := z) REC ⟨by subst hz; eclobu hy, by subst hz; sl_simp; exact hy2⟩ hg
        (by subst hz; sl_simp; exact h8) (by subst hz; sl_simp; exact h11) (by subst hz; sl_simp; exact h12)
        (by subst hz; sl_simp; exact h18) hnj $$ HC HΦ Ha [Hs20 H26 Hs7 H0 H1 H2 H3 Hl HW HJ K]
      · iapply tsS_mk $$ Hs20 H26 Hs7 H0 H1 H2 H3 Hl HW HJ K
    sl_regs z hz
    have hk1 : k + 1 < nj := by
      rcases Nat.lt_or_ge (k + 1) nj with h | h
      · exact h
      · exfalso; apply hb2; have : k + 1 = nj := by omega
        rw [h15, h13]; subst this; bv_omega
    iapply IH (k + 1) (by omega) hk1 (y := z) ⟨by subst hz; eclobu hy, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h8) (by subst hz; sl_simp; exact h11) (by subst hz; sl_simp; exact h12)
      (by subst hz; sl_simp; exact h13) (by subst hz; sl_simp; rw [h15]; bv_omega)
      (by subst hz; sl_simp; exact h18) $$ HC HΦ Ha [Hs20 H26 Hs7 H0 H1 H2 H3 Hl HW HJ K]
    · iapply tsS_mk $$ Hs20 H26 Hs7 H0 H1 H2 H3 Hl HW HJ K
  sl_regs z hz
  iapply ts_cyc hx0 hgp hsp hsl (y := z) ⟨by subst hz; eclobu hy, by subst hz; sl_simp; exact hy2⟩ hg
    $$ HC HΦ [Hs20 H26 Hs7 H0 H1 H2 H3 Hl HW HJ K]
  · iapply tsS_mk $$ Hs20 H26 Hs7 H0 H1 H2 H3 Hl HW HJ K

set_option maxHeartbeats 8000000 in
/-- `40008550`: `to_string`'s array case. -/
theorem ts_arr (REC : nj < 1000 → tsSpec (nj + 1) pm) {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g)
    (h8 : y 8 = x 10 &&& ptrMask) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ objAt (y 8) .arr -∗ tsM x f nj Φ -∗
      WP (AExpr.run ⟨&to_string+0x88#64, y, g⟩) {{ Φ }} := by
  have hy' := hy
  obtain ⟨hy, hy2⟩ := hy
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hgp
  iintro #HC #HΦ #Ha ⟨⟨Hs, H0, H1, H2, H3⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hs20, Hs8⟩ := (slots_split (a := x 2 - 256) (b := x 2 - 96) 20 8 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w, Hw⟩, Hs7⟩ := slots_succ.1 $$ Hs8
  ihave Hs7 := slots_mv (b := x 2 - 88) (by bv_omega) $$ Hs7
  unfold joinSt
  icases HJ with ⟨%hnj, Hn, Hj⟩
  sl_step Hc
  sl_step Hc with Hn
  ihave HJ : joinSt nj $$ [Hn Hj]
  · unfold joinSt; isplitr; · ipureintro; exact hnj
    iframe
  rw [hy 26 (by decide)]
  rw [sx32 (by omega)]
  sl_step Hc
  sl_cases hb
  · have hn0 : nj = 0 := (slt_nj hnj).1 hb
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    iapply ts_980 hx0 hgp hsp hsl (y := z) (a := y 8) (REC (by omega))
      ⟨by subst hz; eclobu hy, by subst hz; sl_simp; exact hy2⟩ hg (by subst hz; sl_simp)
      (by subst hz; sl_simp; exact shl3 nj) (by subst hz; sl_simp; try rfl) (by subst hz; sl_simp; try rfl)
      (by omega) $$ HC HΦ Ha [Hs20 Hw Hs7 H0 H1 H2 H3 Hl HW HJ K]
    · iapply tsS_mk $$ Hs20 Hw Hs7 H0 H1 H2 H3 Hl HW HJ K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply ts_scan hx0 hgp hsp hsl (a := y 8) REC hnj nj 0 (by omega) (Nat.pos_of_ne_zero fun h => hb ((slt_nj hnj).2 h)) (y := z)
    ⟨by subst hz; eclobu hy, by subst hz; sl_simp; exact hy2⟩ hg
    (by subst hz; sl_simp; try rfl) (by subst hz; sl_simp; exact shl3 nj) (by subst hz; sl_simp; try rfl)
    (by subst hz; sl_simp; rw [shl3]; try rfl) (by subst hz; sl_simp; try rfl) (by subst hz; sl_simp; try rfl)
    $$ HC HΦ Ha [Hs20 Hw Hs7 H0 H1 H2 H3 Hl HW HJ K]
  iapply tsS_mk $$ Hs20 Hw Hs7 H0 H1 H2 H3 Hl HW HJ K

end arr

/-- `to_string` at join depth `nj`, given its spec at depth `nj + 1`. -/
theorem ts_step {nj : Nat} {pm : Perm} (REC : nj < 1000 → tsSpec (nj + 1) pm) : tsSpec nj pm :=
  fun _ _ _ hx0 hgp hsp hsl =>
    ts_entry hx0 hgp hsp hsl (fun hy hg h8 => ts_arr hx0 hgp hsp hsl REC hy hg h8)

/-- `to_string` (`400084c8`) at every join depth. -/
theorem to_string_spec {pm : Perm} (nj : Nat) (hnj : nj ≤ 1000) : tsSpec nj pm := by
  generalize hk : 1000 - nj = k
  induction k generalizing nj with
  | zero => exact ts_step fun h => by omega
  | succ k IH => exact ts_step fun h => IH (nj + 1) (by omega) (by omega)

end JuicySteak.Sep
