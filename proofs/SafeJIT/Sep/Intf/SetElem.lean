import SafeJIT.Holds
import SafeJIT.Sep.Intf.GetElem

/-! The interface of `SafeJIT.Sep.SetElem`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- `rt_set_elem`'s stack: its 6-word frame above `to_number`'s. -/
def seW (nj : Nat) : Nat := tnW nj + 6
/-- The continuation of `rt_set_elem`: it returns the stored value. -/
abbrev seK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ x' 10 = x 12⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (seW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- Registers inside `rt_set_elem`'s frame: `s3` holds the value. -/
def SE (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) ∧ y 2 = x 2 - 48 ∧ y 19 = x 12
theorem se_close (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * seW nj ≤ (x 2).toNat) :
    (word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗
        word8 (x 2 - 8)) ∗ slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (tnW nj) ⊢
      slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (seW nj) := by
  have e := slots_split (a := x 2 - BitVec.ofNat 64 (8 * seW nj)) (tnW nj) 6 (b := x 2 - 48)
    (by unfold seW at hsl ⊢; bv_omega)
  rw [show tnW nj + 6 = seW nj from rfl] at e
  iintro ⟨⟨H0, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩⟩, Hl⟩
  iapply e.2
  iframe Hl
  iapply slots_succ.2; isplitl [H0]; · iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  iapply slots_succ.2; isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  iapply slots_succ.2; isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
  simp only [slots]; iempintro
/-- `"TypeError: Cannot set properties of "` -/
def seErrPre : List Byte := sb "TypeError: Cannot set properties of "
omit HG in
theorem anyBytes_succ8 {a : Addr} (k : Nat) :
    anyBytes a (8 * (k + 1)) ⊢ word8 a ∗ anyBytes (a + 8#64) (8 * k) := by
  iintro H
  ihave ⟨%bs, %hl, Hb⟩ := anyBytes_open _ _ $$ H
  ihave ⟨H1, H2⟩ := (bytesQ_split bs 8 a).1 $$ Hb
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) (bs := bs.take 8) (by simp; omega)
  rw [← hw, ← ptsN_eq_bytes, show min 8 bs.length = 8 by omega]
  isplitl [H1]; · iexists w; iexact H1
  iapply anyBytes_of (by simp; omega) $$ H2
omit HG in
/-- `vs[i] := w` in an array's data block. -/
theorem arr_set {dq : DFrac} {p : Perm} (vs : List (BitVec 64)) (rest : List Byte) (i : Nat) (d : Addr)
    (h : i < vs.length) :
    bytesQ d dq p (wordsBytes vs ++ rest) ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] ∗
      ∀ w, (ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 w -∗ bytesQ d dq p (wordsBytes (vs.set i w) ++ rest)) := by
  have hl : (wordsBytes (vs.take i)).length = 8 * i := by rw [wordsBytes_length]; simp; omega
  have hs : ∀ w, wordsBytes (vs.set i w) =
      wordsBytes (vs.take i) ++ bytesOf 8 w ++ wordsBytes (vs.drop (i + 1)) := by
    intro w
    have h' : i < (vs.set i w).length := by simpa using h
    rw [wordsBytes_split _ i h']
    simp [List.take_set_of_le, List.drop_set_of_lt]
  rw [wordsBytes_split vs i h, List.append_assoc, List.append_assoc]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ d).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iframe H2
  iintro %w H2
  rw [hs w, List.append_assoc, List.append_assoc]
  iapply (bytesQ_append _ _ d).2
  iframe H1
  rw [hl]
  iapply (bytesQ_append _ _ _).2
  rw [ptsN_eq_bytes]
  iframe H2
  simp only [bytesOf_length]
  iexact H3
omit HG in
theorem bytesQ_at {a b : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} (h : a = b) :
    bytesQ a dq p bs ⊢ bytesQ b dq p bs := h ▸ .rfl
omit HG in
/-- Open the free tail of an array's data block to append elements up to index `i`. -/
theorem arr_ext_open (vs : List (BitVec 64)) (rest : List Byte) (d : Addr) (i : Nat)
    (hi : vs.length ≤ i) (hr : 8 * (i + 1 - vs.length) ≤ rest.length) :
    bytesAt d rwPerm (wordsBytes vs ++ rest) ⊢ bytesAt d rwPerm (wordsBytes vs) ∗
      anyBytes (d + BitVec.ofNat 64 (8 * vs.length)) (8 * (i - vs.length)) ∗
      word8 (d + BitVec.ofNat 64 (8 * i)) ∗
      bytesAt (d + BitVec.ofNat 64 (8 * i) + 8#64) rwPerm (rest.drop (8 * (i - vs.length) + 8)) := by
  have m1 : min (8 * (i - vs.length)) rest.length = 8 * (i - vs.length) := by omega
  have m2 : min 8 (rest.drop (8 * (i - vs.length))).length = 8 := by simp; omega
  have hd : (rest.drop (8 * (i - vs.length))).drop 8 = rest.drop (8 * (i - vs.length) + 8) := by
    rw [List.drop_drop]
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) (bs := (rest.drop (8 * (i - vs.length))).take 8) (by simp; omega)
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ d).1 $$ H
  iframe H1
  rw [wordsBytes_length]
  ihave ⟨H2, H3⟩ := (bytesQ_split rest (8 * (i - vs.length)) _).1 $$ H2
  isplitl [H2]
  · iapply anyBytes_of (by simp; omega) $$ H2
  ihave ⟨H3, H4⟩ := (bytesQ_split _ 8 _).1 $$ H3
  rw [m1, m2, hd, ← hw, ← ptsN_eq_bytes]
  isplitl [H3]
  · iexists w; iapply ptsN_mv (by bv_omega) $$ H3
  iapply bytesQ_at (by bv_omega) $$ H4
omit HG in
/-- Close an array's data block after appending `k` `undefined`s and `w`. -/
theorem arr_ext_close (vs : List (BitVec 64)) (R : List Byte) (d : Addr) (k : Nat) (w : BitVec 64) :
    bytesAt d rwPerm (wordsBytes vs) ∗
      bytesAt (d + BitVec.ofNat 64 (8 * vs.length)) rwPerm (wordsBytes (List.replicate k undefV)) ∗
      ptsN (d + BitVec.ofNat 64 (8 * (vs.length + k))) (.own 1) rwPerm 8 w ∗
      bytesAt (d + BitVec.ofNat 64 (8 * (vs.length + k)) + 8#64) rwPerm R ⊢
    bytesAt d rwPerm (wordsBytes (vs ++ List.replicate k undefV ++ [w]) ++ R) := by
  have e : wordsBytes (vs ++ List.replicate k undefV ++ [w]) ++ R =
      wordsBytes vs ++ (wordsBytes (List.replicate k undefV) ++ (bytesOf 8 w ++ R)) := by
    simp [wordsBytes]
  rw [e]
  iintro ⟨H1, H2, H3, H4⟩
  iapply (bytesQ_append _ _ d).2
  iframe H1
  rw [wordsBytes_length]
  iapply (bytesQ_append _ _ _).2
  iframe H2
  iapply (bytesQ_append _ _ _).2
  simp only [bytesOf_length, wordsBytes_length, List.length_replicate]
  rw [← ptsN_eq_bytes]
  isplitl [H3]; · iapply ptsN_mv (by bv_omega) $$ H3
  iapply bytesQ_at (by bv_omega) $$ H4
theorem valOks_undef : ∀ k : Nat, ⊢ [∗list] v ∈ List.replicate k undefV, valOk v
  | 0 => by iintro; simp only [List.replicate, BigSepL.bigSepL_nil]; iempintro
  | k + 1 => by
    iintro
    simp only [List.replicate]
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iapply special_valOk; unfold IsSpecial undefV ptrMask; decide
    iapply valOks_undef k
theorem valOks_set (vs : List (BitVec 64)) (i : Nat) (w : BitVec 64) (h : i < vs.length) :
    ([∗list] v ∈ vs, valOk v) ∗ □ valOk w ⊢ [∗list] v ∈ vs.set i w, valOk v := by
  iintro ⟨Hvs, #Hw⟩
  ihave ⟨-, Hcl⟩ := BigSepL.bigSepL_insert_acc (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem h) $$ Hvs
  iapply Hcl $$ Hw
/-- Open the heap at the array `a`, also exposing the allocator's state. -/
theorem rtWorld_arrA {a : Addr} :
    ⊢ objAt a .arr -∗ rtWorld -∗ ∃ os vs, arrRaw a vs ∗ ([∗list] v ∈ vs, valOk v) ∗ osIs os ∗
      stdStreams os ∗ errno ∗ allocInv ∗
      (arrBody a -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  ihave ⟨%vs, Hr, Hvs⟩ := (show objBody a .arr ⊢ iprop(∃ vs, arrRaw a vs ∗ [∗list] v ∈ vs, valOk v)
    from .rfl) $$ Hb
  iexists os, vs; iframe Hr Hvs Hos HS He HA
  iintro Hb Hos HS He HA
  ihave HH := Hcl $$ [Hb]
  · unfold objBody; iexact Hb
  unfold rtWorld; iexists os; iframe
omit G HG in
theorem se_sext (n : Nat) (h : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have e : ∀ v : BitVec 32, v < 0x80000000#32 → v.signExtend 64 = v.setWidth 64 := by intro v; bv_decide
  rw [e _ (by bv_omega)]; apply BitVec.eq_of_toNat_eq; simp; omega
omit G HG in
theorem se_sw (n : Nat) : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp
omit G HG in
theorem se_x8 (n : Nat) (h : n < 2 ^ 28) :
    BitVec.ofNat 64 n <<< 32#6 >>> 29#6 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega
section se
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * seW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option hygiene false in
/-- Close the unchanged array opened by `rtWorld_arrA`. -/
local macro "se_arr_close" : tactic => `(tactic| (
  ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs] Hos HS He HA
  · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists cap, d, rest
    isplitr; · ipureintro; exact hac
    iframe; unfold mblock; iframe; ipureintro; exact hdm))
/-- `FKeep` across `to_number` (`hf1`) and updates of `fa0`/`fa4`/`fa5`. -/
local macro "se_fk" : tactic => `(tactic|
  repeat' (first | (apply FAgS.fkeep; assumption) | refine FKeep.updk ?_ _ (by decide) _))
set_option hygiene false in
/-- Assemble `seM` from the frame pieces. -/
local macro "se_asm" : tactic => `(tactic| (
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [Hl]; · iexact Hl
  isplitl [HJ]; · iexact HJ
  iexact K))
end se

set_option hygiene false in
/-- Return `s3` (the value) from `rt_set_elem` on a non-array path. -/
local macro "se_ret0" : tactic => `(tactic| (
  sl_regs z hz
  iapply K $$ %z %f [] [H0 H1 H2 H3 H4 H5 Hl] HW HJ
  · have hzc : Clobbers x z (1 :: 2 :: 8 :: 19 :: callerSaved) := by subst hz; eclobu (fun _ _ => rfl)
    ipureintro; refine ⟨clob_fix (clob_fix (clob_fix (clob_fix hzc (by subst hz; sl_simp))
      (by subst hz; sl_simp; try bv_omega)) (by subst hz; sl_simp)) (by subst hz; sl_simp), hg,
      by subst hz; sl_simp⟩
  iapply se_close x nj hsl
  iframe Hl
  isplitl [H0]; · first | iexact H0 | (iexists _; iexact H0)
  isplitl [H1]; · first | iexact H1 | (iexists _; iexact H1)
  isplitl [H2]; · first | iexact H2 | (iexists _; iexact H2)
  isplitl [H3]; · first | iexact H3 | (iexists _; iexact H3)
  isplitl [H4]; · first | iexact H4 | (iexists _; iexact H4)
  first | iexact H5 | (iexists _; iexact H5)))
set_option hygiene false in
/-- Name the registers `y` inside the array branch. -/
local macro "se_regs" : tactic => `(tactic| (
  sl_regs y hy
  have hyS : SE x y := ⟨by subst hy; eclobu (fun _ _ => rfl), by subst hy; sl_simp; try bv_omega,
    by subst hy; sl_simp⟩
  have hy8 : y 8 = x 10 &&& ptrMask := by subst hy; sl_simp))
set_option hygiene false in
/-- Assemble `seM` from the frame pieces. -/
local macro "se_asm'" : tactic => `(tactic| (
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [Hl]; · iexact Hl
  isplitl [HJ]; · iexact HJ
  iexact K))
/-- `rt_set_elem(a, i, v)` (`40009c44`): for valid values, store `v` into `a[i]` if `a` is an array
(growing it as needed) and return `v` (or exit with an error). -/
spec_theorem rt_set_elem_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * seW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (seW nj) -∗ rtWorld -∗ joinSt nj -∗ seK x f nj Φ -∗
      WP (AExpr.run ⟨&rt_set_elem#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
