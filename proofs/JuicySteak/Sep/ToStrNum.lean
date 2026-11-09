import JuicySteak.Sep.ToStr
import JuicySteak.Sep.Strtod

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-! ## The number path (`number_to_cstr`, inlined into `to_string`) -/

/-- The number path's frame: the 64-byte scratch `A` at `sp` (digits and `tmp`), the buffer `B` at
`sp + 64`, and `fs0`, `s3`–`s6` saved. -/
abbrev nmF (x f : Nat → BitVec 64) (A B : List Byte) : IP :=
  iprop(bytesAt (x 2 - 256) rwPerm A ∗ bytesAt (x 2 - 192) rwPerm B ∗ word8 (x 2 - 128) ∗
    sv (x 2 - 120) (f 8) ∗ slots (x 2 - 112) 6 ∗ sv (x 2 - 64) (x 22) ∗ sv (x 2 - 56) (x 21) ∗
    sv (x 2 - 48) (x 20) ∗ sv (x 2 - 40) (x 19))

/-- The state of the number path. -/
abbrev nmM (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) (A B : List Byte) : IP :=
  iprop(nmF x f A B ∗
    (sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1)) ∗
    slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - 32) ∗ rtWorld ∗ joinSt nj ∗ tsK x f nj Φ)

/-- Registers on the number path. -/
def NS (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: callerSaved) ∧ y 2 = x 2 - 256

/-- FP registers on the number path: `fs0` holds the number. -/
def FN (f g : Nat → BitVec 64) : Prop := ∀ r, r ≠ 8 → r ≠ 10 → r ≠ 14 → r ≠ 15 → g r = f r

omit HG in
theorem nm_close (x : Nat → BitVec 64) {A : List Byte} (hA : A.length = 64) (w f8 : BitVec 64)
    (W : Nat → BitVec 64) :
    bytesAt (x 2 - 256) rwPerm A ∗ ptsN (x 2 - 128) (.own 1) rwPerm 8 w ∗ sv (x 2 - 120) f8 ∗
      slots (x 2 - 112) 6 ∗ sv (x 2 - 64) (W 22) ∗ sv (x 2 - 56) (W 21) ∗ sv (x 2 - 48) (W 20) ∗
      sv (x 2 - 40) (W 19) ⊢ slots (x 2 - 256) 8 ∗ slots (x 2 - 128) 12 := by
  iintro ⟨HA, Hw, Hf, Hs, H22, H21, H20, H19⟩
  isplitl [HA]; · iapply bytes_slots 8 _ A (by omega) $$ HA
  iapply slots_succ.2; isplitl [Hw]; · iexists _; iexact Hw
  iapply slots_succ.2; isplitl [Hf]; · iexists _; iapply ptsN_mv (by bv_omega) $$ Hf
  ihave Hs := slots_mv (b := x 2 - 128 + 8 + 8) (by bv_omega) $$ Hs
  iapply (slots_split (a := x 2 - 128 + 8 + 8) (b := x 2 - 64) 6 4 (by bv_omega)).2
  iframe Hs
  iapply slots_succ.2; isplitl [H22]; · iexists _; iexact H22
  iapply slots_succ.2; isplitl [H21]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H21
  iapply slots_succ.2; isplitl [H20]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H20
  iapply slots_succ.2; isplitl [H19]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H19
  simp only [slots]; iempintro

omit G HG in
theorem fmt_ecd (a : List (BitVec 64)) (h : 2 ≤ a.length) :
    ∃ mr, FmtS [101, 37, 99, 37, 100] a [] mr ∧ mr ≤ 28 := by
  have hd := FmtS.dir [100] (a.drop 1) [] [] 26 0 ?_ (FmtS.nil _)
  · have hc := FmtS.dir [99, 37, 100] a [] [] 1 26 ?_ ?_
    · exact ⟨_, FmtS.lit 101 _ _ _ _ (by decide) hc, by decide⟩
    · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
        Dir.nargs, intMax]; omega
    · simpa [parseDir, pw, pflags, pnum, pprec, plen, Dir.nargs, Dir.hasArg, Dir.isInt] using hd
  · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
      Dir.nargs, intMax]; omega

omit G HG in
theorem sext_small (v : BitVec 64) (h : v.toNat < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v) = v := by
  have : v < 0x80000000#64 := by bv_omega
  bv_decide

omit HG in
/-- Access to the `n` bytes at offset `i` of a byte range. -/
theorem bytes_sub {a : Addr} (L : List Byte) (i n : Nat) (h : i + n ≤ L.length) :
    bytesAt a rwPerm L ⊢ bytesAt (a + BitVec.ofNat 64 i) rwPerm ((L.drop i).take n) ∗
      (∀ L', ⌜L'.length = n⌝ -∗ bytesAt (a + BitVec.ofNat 64 i) rwPerm L' -∗
        bytesAt a rwPerm (L.take i ++ L' ++ L.drop (i + n))) := by
  have e : L = L.take i ++ ((L.drop i).take n ++ L.drop (i + n)) := by
    conv => lhs; rw [← List.take_append_drop i L, ← List.take_append_drop n (L.drop i)]
    rw [List.drop_drop]
  have hti : (L.take i).length = i := by simp; omega
  have htn : ((L.drop i).take n).length = n := by simp; omega
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append (L.take i) _ a).1 $$ [H]
  · rw [← e]; iexact H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hti, htn]
  iframe H2
  iintro %L' %hl H2
  iapply (bytesQ_append _ _ _).2
  isplitl [H1 H2]
  · iapply (bytesQ_append _ _ _).2
    iframe H1
    rw [hti]; iexact H2
  iapply bytesQ_mv _ $$ H3
  simp only [List.length_append, hti, hl]; bv_omega

omit HG in
/-- `bytes_sub`, forgetting the contents. -/
theorem bytes_sub' {a : Addr} (L : List Byte) (i n : Nat) (h : i + n ≤ L.length) :
    bytesAt a rwPerm L ⊢ bytesAt (a + BitVec.ofNat 64 i) rwPerm ((L.drop i).take n) ∗
      (∀ L', ⌜L'.length = n⌝ -∗ bytesAt (a + BitVec.ofNat 64 i) rwPerm L' -∗
        ∃ M, ⌜M.length = L.length⌝ ∗ bytesAt a rwPerm M) := by
  iintro H
  ihave ⟨H, Hk⟩ := bytes_sub L i n h $$ H
  iframe H
  iintro %L' %hl H
  iexists (L.take i ++ L' ++ L.drop (i + n)); isplitr
  · ipureintro; simp [hl]; omega
  iapply Hk $$ %_ %hl H

omit HG in
theorem bytes_forget {a : Addr} {p : Perm} (L : List Byte) (n : Nat) (h : L.length = n) :
    bytesAt a p L ⊢ ∃ M, ⌜M.length = n⌝ ∗ bytesAt a p M := by
  iintro H; iexists L; isplitr
  · ipureintro; exact h
  iexact H

set_option hygiene false in
/-- Repack `nmM` from `HA`, `HB`, `HF` and `HR`. -/
macro "nm_pack" : tactic => `(tactic| (
  isplitl [HA HB HF]
  · isplitl [HA]; · iexact HA
    isplitl [HB]; · iexact HB
    iexact HF
  iexact HR))

omit HG in
/-- `memcpy` between two byte buffers, forgetting the contents. -/
theorem nm_cpy {w g : Nat → BitVec 64} {A B : List Byte} {a b : Addr} {Φ : Byte → IP} (s d n : Nat)
    (hs : s + n ≤ A.length) (hd : d + n ≤ B.length) (hn : n < 2 ^ 64) (h0 : w 0 = 0)
    (h11 : w 11 = a + BitVec.ofNat 64 s) (h10 : w 10 = b + BitVec.ofNat 64 d)
    (h12 : w 12 = BitVec.ofNat 64 n) :
    ⊢ textCode -∗ bytesAt a rwPerm A -∗ bytesAt b rwPerm B -∗
      (∀ A' B' x', ⌜A'.length = A.length ∧ B'.length = B.length ∧ Clobbers w x' [11, 12, 14, 15]⌝ -∗
        bytesAt a rwPerm A' -∗ bytesAt b rwPerm B' -∗ WP (AExpr.run ⟨w 1 &&& ~~~1#64, x', g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&memcpy#64, w, g⟩) {{ Φ }} := by
  iintro #Hc HA HB Hk
  ihave ⟨HS, HkA⟩ := bytes_sub' A s n hs $$ HA
  ihave ⟨HD, HkB⟩ := bytes_sub' B d n hd $$ HB
  ihave HS := bytesQ_mv (b := w 11) h11.symm $$ HS
  ihave HD := bytesQ_mv (b := w 10) h10.symm $$ HD
  iapply memcpy_spec w g (.own 1) rwPerm rwPerm rfl rfl rfl ((A.drop s).take n) ((B.drop d).take n)
    (by simp; omega) (by simp only [List.length_take, List.length_drop]; omega)
    (by rw [h12, List.length_take, List.length_drop, Nat.min_eq_left (by omega)]) h0 $$ Hc HS HD
  iintro HS HD %x' %hcl
  ihave HS := bytesQ_mv (b := a + BitVec.ofNat 64 s) h11 $$ HS
  ihave HD := bytesQ_mv (b := b + BitVec.ofNat 64 d) h10 $$ HD
  ihave ⟨%A1, %hA1, HA⟩ := HkA $$ %_ %(by simp; omega) HS
  ihave ⟨%B1, %hB1, HB⟩ := HkB $$ %_ %(by simp; omega) HD
  iapply Hk $$ %A1 %B1 %x' %⟨hA1, hB1, hcl⟩ HA HB

theorem nm_subw (K M : Nat) (h : M ≤ K) (hK : K < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 K) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 M))
      = BitVec.ofNat 64 (K - M) := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 K) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 M)
      = BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (K - M)) by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
        omega]
  exact sext_small _ (by simp; omega)

theorem nm_slt (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  have h1 : BitVec.ofNat 64 a < 0x8000000000000000#64 := by bv_omega
  have h2 : BitVec.ofNat 64 b < 0x8000000000000000#64 := by bv_omega
  have : (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) := by
    revert h1 h2; generalize BitVec.ofNat 64 a = u; generalize BitVec.ofNat 64 b = v; intro h1 h2; bv_decide
  rw [this]; congr 1; apply propext; constructor <;> intro h <;> bv_omega

theorem nm_zext (Z : Nat) (h : Z < 2 ^ 32) : BitVec.ofNat 64 Z <<< 32#6 >>> 32#6 = BitVec.ofNat 64 Z := by
  have : BitVec.ofNat 64 Z < 0x100000000#64 := by bv_omega
  revert this; generalize BitVec.ofNat 64 Z = v; intro; bv_decide

theorem nm_sext_not (A : BitVec 64) (Z : Nat) (hZ : Z ≤ 5)
    (hA : BitVec.extractLsb' 0 32 A = BitVec.ofNat 32 (4294967295 - Z)) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (A ^^^ 18446744073709551615#64)) = BitVec.ofNat 64 Z := by
  have e : BitVec.extractLsb' 0 32 (A ^^^ 18446744073709551615#64) = BitVec.extractLsb' 0 32 A ^^^ 4294967295#32 := by
    bv_decide
  rw [e, hA]
  rcases (by omega : Z = 0 ∨ Z = 1 ∨ Z = 2 ∨ Z = 3 ∨ Z = 4 ∨ Z = 5) with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem nm_zext_subw (v : BitVec 64) (M K : Nat) (hv : BitVec.extractLsb' 0 32 v = BitVec.ofNat 32 (M - 1))
    (hKM : K < M) (hM : M ≤ 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 K)) <<< 32#6 >>> 32#6
      + 1#64 = BitVec.ofNat 64 (M - K) := by
  rw [hv]
  have : BitVec.ofNat 32 (M - 1) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 K) = BitVec.ofNat 32 (M - 1 - K) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat]
    omega
  rw [this]
  generalize hw : BitVec.ofNat 32 (M - 1 - K) = w
  have hw' : w.toNat = M - 1 - K := by rw [← hw]; simp; omega
  have : BitVec.signExtend 64 w <<< 32#6 >>> 32#6 = BitVec.setWidth 64 w := by bv_decide
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hw']
  omega

theorem nm_add3 (a : BitVec 64) (σ M K : Nat) (h : M ≤ K) :
    a + BitVec.ofNat 64 σ + BitVec.ofNat 64 M + 1#64 + BitVec.ofNat 64 (K - M)
      = a + BitVec.ofNat 64 (σ + K + 1) := by
  bv_omega

theorem nm_add2 (a : BitVec 64) (p q : Nat) :
    a + BitVec.ofNat 64 p + BitVec.ofNat 64 q = a + BitVec.ofNat 64 (p + q) := by
  bv_omega

theorem nm_ext_add_one (A : BitVec 64) :
    BitVec.extractLsb' 0 32 (A + 1#64) = BitVec.extractLsb' 0 32 A + 1#32 := by bv_decide

theorem nm_sext_small32 (b : BitVec 32) (h : b ≤ 0x7fffffff#32) :
    BitVec.signExtend 64 b = BitVec.ofNat 64 b.toNat := by
  have : BitVec.signExtend 64 b = BitVec.setWidth 64 b := by bv_decide
  rw [this]; apply BitVec.eq_of_toNat_eq; simp

theorem nm_cls2 (A : BitVec 64) (h : ¬ 20#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 A)) :
    ∃ M, M ≤ 20 ∧ BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (A + 1#64)) = BitVec.ofNat 64 (M + 1) := by
  rw [nm_ext_add_one]
  generalize BitVec.extractLsb' 0 32 A = a at *
  have ha : a ≤ 20#32 := by bv_decide
  refine ⟨a.toNat, by bv_omega, ?_⟩
  rw [nm_sext_small32 _ (by bv_decide)]; congr 1; bv_omega

theorem nm_cls3 (A : BitVec 64) (h : ¬ 5#64 < BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 A) + 6#64))) :
    ∃ Z, Z ≤ 5 ∧ BitVec.extractLsb' 0 32 A = BitVec.ofNat 32 (4294967295 - Z) := by
  generalize BitVec.extractLsb' 0 32 A = a at *
  have hb : a + 6#32 ≤ 5#32 := by bv_decide
  refine ⟨5 - (a + 6#32).toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have := BitVec.toNat_add a 6#32
  simp only [BitVec.toNat_ofNat] at *
  bv_omega

theorem nm_cls1 (A : BitVec 64) (K : Nat) (hK' : K ≤ 29)
    (h1 : ¬ (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (A + 1#64))).slt (BitVec.ofNat 64 K) = true)
    (h2 : (!(21#64).slt (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (A + 1#64)))) = true) :
    ∃ M, K ≤ M ∧ M ≤ 21 ∧ BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (A + 1#64)) = BitVec.ofNat 64 M ∧
      (K < M → BitVec.extractLsb' 0 32 A = BitVec.ofNat 32 (M - 1)) := by
  rw [nm_ext_add_one] at *
  generalize BitVec.extractLsb' 0 32 A = a at *
  have hk2 : BitVec.ofNat 64 K ≤ 29#64 := by bv_omega
  have hb : a + 1#32 ≤ 21#32 := by
    revert hk2 h1; generalize BitVec.ofNat 64 K = kk; intro hk2 h1; bv_decide
  have hs := nm_sext_small32 (a + 1#32) (by bv_decide)
  have hbn : (a + 1#32).toNat ≤ 21 := by bv_omega
  rw [hs, nm_slt _ _ (by omega) (by omega)] at h1
  refine ⟨(a + 1#32).toNat, by simp only [decide_eq_true_eq] at h1; omega, hbn, hs, fun hlt => ?_⟩
  apply BitVec.eq_of_toNat_eq
  have := BitVec.toNat_add a 1#32
  simp only [BitVec.toNat_ofNat] at *
  omega

omit G HG in
theorem nm_take_nul (A : List Byte) (P T : Nat) (hPT : P ≤ T) (h : A[24 + T]? = some 0) :
    (A.drop (24 + P)).take (T - P + 1) = (A.drop (24 + P)).take (T - P) ++ [0] := by
  rw [List.take_succ, List.getElem?_drop, show 24 + P + (T - P) = 24 + T by omega, h]; rfl

omit G HG in
theorem nm_addiw (i d : Nat) (h : i + d < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 i + BitVec.ofNat 64 d)) = BitVec.ofNat 64 (i + d) := by
  rw [show BitVec.ofNat 64 i + BitVec.ofNat 64 d = BitVec.ofNat 64 (i + d) by bv_omega]
  exact sext_small _ (by simp; omega)

omit HG in
theorem rtCtx_sdRo {pm : Perm} : rtCtx pm ⊢ sdRo pm := by
  refine rtCtx_ro.trans ?_
  unfold roImg
  refine (bytesQ_split postText 0xb44 _).1.trans (sep_elim_right.trans ?_)
  rw [postText_length, Nat.min_eq_left (by decide)]
  refine (bytesQ_split _ 8 _).1.trans (sep_elim_left.trans ?_)
  rw [show (postText.drop 0xb44).take 8 = [73, 110, 102, 105, 110, 105, 116, 121] by decide +kernel]
  exact .rfl

omit G HG in
theorem nm_restore (A : List Byte) (i n : Nat) : A.take i ++ (A.drop i).take n ++ A.drop (i + n) = A := by
  rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]

omit G HG in
theorem nm_ws (A ws : List Byte) (hA : A.length = 64) (hw : ws.length = 40) (j : Nat) (hj : j < 40) :
    (A.take 24 ++ ws ++ A.drop (24 + 40))[24 + j]? = some (ws.getD j 0) := by
  rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
  simp [hA]
  rw [List.getElem?_append_left (by omega)]
  simp [List.getElem?_eq_getElem (show j < ws.length by omega)]

omit G HG in
theorem fmt_prec_e (a : List (BitVec 64)) (h : 2 ≤ a.length) (hp : (a.getD 0 0).toNat ≤ 16) :
    ∃ mr, FmtS [37, 46, 42, 101] a [] mr ∧ mr ≤ 30 := by
  have hd := FmtS.dir [46, 42, 101] a [] [] 30 0 ?_ (FmtS.nil _)
  · exact ⟨_, hd, by decide⟩
  · simp [DirS, parseDir, pw, pflags, pnum, pprec, plen, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA,
      Dir.nargs, intMax, eMax, h]
    have hv : a.getD 0 0 < 17#64 := by bv_omega
    have hs : (Dir.argW a 0).slt 0#32 = false := by
      unfold Dir.argW; generalize a.getD 0 0 = v at *; bv_decide
    have ht : (Dir.argW a 0).toInt.toNat ≤ 16 := by
      have h16 : Dir.argW a 0 < 17#32 := by unfold Dir.argW; generalize a.getD 0 0 = v at *; bv_decide
      rw [BitVec.toInt_eq_toNat_of_msb (by unfold Dir.argW at *; generalize a.getD 0 0 = v at *; bv_decide)]
      have := BitVec.lt_def.1 h16; simp at this; omega
    rw [hs]; simp only [Bool.false_eq_true, if_false]; omega

omit G HG in
theorem nm_out_e {out : List Byte} (h : (101#8 : Byte) ∈ out) :
    ∃ E, E < out.length ∧ out.getD E 0 = 101#8 := by
  obtain ⟨E, hE, he⟩ := List.mem_iff_getElem.1 h
  exact ⟨E, hE, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hE]; simpa using he⟩

section nm
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 8000000 in
/-- `40008830`: `*a0 = 0`, restore `s3`–`s6` and `fs0`, then the common tail. -/
theorem tn_830 {y g : Nat → BitVec 64} {A B : List Byte} (j : Nat) (hj : j < 64) (hy : NS x y)
    (hg : FN f g) (h9 : y 9 = x 2 - 192) (h10 : y 10 = x 2 - 192 + BitVec.ofNat 64 j)
    (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x368#64, y, g⟩) {{ Φ }} := by
  obtain ⟨hy, hy2⟩ := hy
  iintro #HC #HΦ ⟨⟨HA, HB, ⟨%w, Hw⟩, Hf, Hs, H22, H21, H20, H19⟩, HSv, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hb, Hk⟩ := buf_acc B j 1 (by omega) $$ HB
  ihave Hb := ptsN_mv (b := y 10) h10.symm $$ Hb
  sl_step Hc with Hb
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  rw [hy0]
  ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 j) h10 $$ Hb
  ihave HB := Hk $$ Hb
  sl_step Hc with H19
  sl_step Hc with H20
  sl_step Hc with H21
  sl_step Hc with H22
  sl_step Hc with Hf
  sl_step Hc
  sl_regs z hz
  obtain ⟨s, r, hs0, hsr⟩ := nul_split (B.take j ++ bytesOf 1 (0 : BitVec 8) ++ B.drop (j + 1))
    ⟨j, by simp [bytesOf]; omega, by simp [bytesOf, List.getD_eq_getElem?_getD, hB, show min j 64 = j by omega]⟩
  have hzT : TS x z := ⟨by
    subst hz; intro r hr; simp only [updX]
    by_cases a : r = 22; · subst a; simp
    by_cases b : r = 21; · subst b; simp
    by_cases c : r = 20; · subst c; simp
    by_cases d : r = 19; · subst d; simp
    simp only [a, b, c, d, false_and, if_false]
    exact hy r (by simp [callerSaved] at hr ⊢; omega), by subst hz; sl_simp; exact hy2⟩
  iapply ts_tail (f := f) (s := s) (r := r) hx0 hgp hsp hsl hzT (fun r a b c => by
    by_cases d : r = 8
    · subst d; simp [updF]
    · simp only [updF, d, if_false]; exact hg r d a b c) (by subst hz; sl_simp; exact h9) hs0
    (by have := congrArg List.length hsr; simp [bytesOf] at this; omega) $$ HC HΦ
  ihave ⟨H0, H2⟩ := nm_close x hA w (f 8) x $$ [HA Hw Hf Hs H22 H21 H20 H19]
  · iframe
  isplitl [H0 HB H2]
  · iframe H0 H2; rw [← hsr]; iexact HB
  iframe

set_option maxHeartbeats 8000000 in
/-- `40008778`: `a0 = s0 + sprintf(s0, "e%c%d", a2, abs(s4))`, then the final NUL. -/
theorem tn_778 {y g : Nat → BitVec 64} {A B : List Byte} (P : Nat) (hP : P ≤ 35) (hy : NS x y)
    (hg : FN f g) (h9 : y 9 = x 2 - 192) (h8 : y 8 = x 2 - 192 + BitVec.ofNat 64 P)
    (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x2b0#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hW := tsW_ge nj
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HSv, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HFm := rtCtx_fmt $$ HC
  ihave #Hd := (rtCtx_ro.trans ((roImg_str 0xb5c [101, 37, 99, 37, 100] (by decide +kernel) (by decide)).trans
    (show _ ⊢ bytesQ &"e%c%d"#64 .discard pm ([101, 37, 99, 37, 100] ++ [0]) from .rfl))) $$ HC
  rw [show tsW nj - 32 = tsW nj - 32 - 166 + 166 by omega]
  ihave ⟨Hl, Hs⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1584)
    (tsW nj - 32 - 166) 166 (by bv_omega)).1 $$ Hl
  ihave ⟨%os, Hos, HS, He, HA', HH, Hbn, Hdg, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave ⟨HB1, HB2⟩ := (bytesQ_split B P (x 2 - 192)).1 $$ HB
  ihave ⟨HB2, HB3⟩ := (bytesQ_split (B.drop P) 29 _).1 $$ HB2
  iterate 7 sl_step Hc
  sl_regs w hw
  have hw2 : w 2 = x 2 - 256 := by subst hw; sl_simp; exact hy2
  have hw10 : w 10 = x 2 - 192 + BitVec.ofNat 64 P := by subst hw; sl_simp; exact h8
  have hw11 : w 11 = &"e%c%d"#64 := by subst hw; sl_simp
  have hwN : NS x w := ⟨by subst hw; eclobu hy.1, hw2⟩
  iapply sprintf_spec (x := w) (f := g) (os := os) (m := 28) (dqf := .discard) (pf := pm)
    (fs := [101, 37, 99, 37, 100]) (ss := []) (by subst hw; sl_simp; try exact hy0) (by rw [hw2]; bv_omega)
    hpm (by decide) (by decide) pm hpm (fmt_ecd _ (by simp)) (by decide)
    (by rw [hw2]; bv_omega) (ws0 := ((B.drop P).take 29)) (by simp; omega) $$ Hc HFm [Hs] Hos [HB2] [] [] Hbn Hdg
  · rw [hw2]; iapply slots_mv (by bv_omega) $$ Hs
  · rw [hw10]; iapply bytesQ_mv (by rw [hB, Nat.min_eq_left (by omega : P ≤ 64)]) $$ HB2
  · rw [hw11]; iexact Hd
  · simp only [strsAt]; iempintro
  iintro %os' %x' %f' %out %ws %⟨hcl, hfa, hsf, hol, -, hso, hx10⟩ Hs Hos HB2 - - Hbn Hdg
  obtain ⟨hwl, -, -⟩ := hso
  have hpc : w 1 &&& 18446744073709551614#64 = &to_string+0x2cc#64 := by subst hw; sl_simp
  rw [hpc]; clear hpc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have hvN : NS x v := ⟨by subst hv; eclobu (Clobbers.trans hwN.1 (Clobbers.mono hcl (by simp [callerSaved]))),
    by subst hv; sl_simp; rw [hcl 2 (by decide), hw2]⟩
  have hx8 : x' 8 = x 2 - 192 + BitVec.ofNat 64 P := by rw [hcl 8 (by decide)]; subst hw; sl_simp; exact h8
  have hx9 : x' 9 = x 2 - 192 := by rw [hcl 9 (by decide)]; subst hw; sl_simp; exact h9
  have hr : pfRet out.length = BitVec.ofNat 64 out.length := by unfold pfRet; rw [if_neg (by omega)]
  iapply tn_830 (A := A) (B := B.take P ++ ws ++ (B.drop P).drop 29) hx0 hgp hsp hsl (P + out.length)
    (by omega) hvN (fun r a b c d => (hfa r b).trans (hg r a b c d))
    (by subst hv; sl_simp; exact hx9) (by subst hv; sl_simp; rw [hx8, hx10, hr]; bv_omega) hA
    (by simp [hB, hwl]; omega) $$ HC HΦ
  isplitl [HA HB1 HB2 HB3 HF]
  · isplitl [HA]; · iexact HA
    isplitr [HF]
    · iapply (bytesQ_append _ _ _).2
      isplitl [HB1 HB2]
      · iapply (bytesQ_append _ _ _).2
        isplitl [HB1]; · iexact HB1
        iapply bytesQ_mv _ $$ HB2
        rw [hw10]; simp [hB, show min P 64 = P by omega]
      iapply bytesQ_mv _ $$ HB3
      simp [hB, hwl, show min P 64 = P by omega, show min 29 (64 - P) = 29 by omega]; bv_omega
    iexact HF
  isplitl [HSv]; · iexact HSv
  isplitl [Hl Hs]
  · ihave Hs := slots_mv (b := x 2 - 1584) (by rw [hw2]; bv_omega) $$ Hs
    ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1584)
      (tsW nj - 32 - 166) 166 (by bv_omega)).2 $$ [Hl Hs]
    · iframe
    rw [show tsW nj - 32 - 166 + 166 = tsW nj - 32 by omega]; iexact Hl
  isplitl [Hos HS He HA' HH Hbn Hdg Hsd]
  · unfold rtWorld; iexists os'; iframe; iapply stdStreams_same hsf $$ HS
  iframe

set_option maxHeartbeats 8000000 in
/-- `40008964`: the exponent's sign (`s5 ≤ 0` → `'-'`). -/
theorem tn_964 {y g : Nat → BitVec 64} {A B : List Byte} (P : Nat) (hP : P ≤ 35) (hy : NS x y)
    (hg : FN f g) (h9 : y 9 = x 2 - 192) (h8 : y 8 = x 2 - 192 + BitVec.ofNat 64 P)
    (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x49c#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  sl_step Hc
  sl_cases hb
  · sl_regs z hz
    iapply tn_778 hx0 hgp hsp hsl P hP (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h8) hA hB $$ HC HΦ H
  · sl_step Hc
    sl_step Hc
    sl_regs z hz
    iapply tn_778 hx0 hgp hsp hsl P hP (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h8) hA hB $$ HC HΦ H

set_option maxHeartbeats 8000000 in
/-- `40008940`: `'.'` and the other `s2 - 1` digits, then the exponent. -/
theorem tn_940 {y g : Nat → BitVec 64} {A B : List Byte} (σ K : Nat) (hσ : σ ≤ 1) (hK : 2 ≤ K)
    (hK' : K ≤ 30) (hy : NS x y) (hg : FN f g) (h9 : y 9 = x 2 - 192)
    (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ) (h18 : y 18 = BitVec.ofNat 64 K)
    (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x478#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hb, Hk⟩ := buf_acc B (σ + 1) 1 (by omega) $$ HB
  iterate 5 sl_step Hc
  ihave Hb := ptsN_mv (b := y 19 + 1) (by rw [h19]; bv_omega) $$ Hb
  sl_step Hc with Hb
  ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 (σ + 1)) (by rw [h19]; bv_omega) $$ Hb
  ihave HB := Hk $$ Hb
  ihave ⟨%B1, %hB1, HB⟩ := bytes_forget _ 64 (by simp [bytesOf, hB]; omega) $$ HB
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  ihave ⟨HS, HkA⟩ := bytes_sub' A 1 (K - 1) (by omega) $$ HA
  ihave ⟨HD, HkB⟩ := bytes_sub' B1 (σ + 2) (K - 1) (by omega) $$ HB
  iapply memcpy_spec w g (.own 1) rwPerm rwPerm rfl rfl rfl ((A.drop 1).take (K - 1)) ((B1.drop (σ + 2)).take (K - 1))
    (by simp [hB1, hA]; omega)
    (by simp [hA]; omega) (by
      subst hw; sl_simp; rw [h18, show BitVec.ofNat 64 K + 18446744073709551615#64 = BitVec.ofNat 64 (K - 1) by bv_omega,
        sext_small _ (by simp; omega), List.length_take, List.length_drop, hA, Nat.min_eq_left (by omega)])
    (by subst hw; sl_simp; try exact hy0)
    $$ Hc [HS] [HD]
  · subst hw; sl_simp; rw [hy2]; iapply bytesQ_mv _ $$ HS; bv_omega
  · subst hw; sl_simp; rw [h19]; iapply bytesQ_mv _ $$ HD; bv_omega
  iintro HS HD %x' %hcl
  have hpc : w 1 &&& ~~~1#64 = &to_string+0x498#64 := by subst hw; sl_simp
  rw [hpc]; clear hpc
  sl_step Hc
  sl_regs z hz
  have hx8 : x' 8 = w 8 := hcl 8 (by decide)
  have hx18 : x' 18 = w 18 := hcl 18 (by decide)
  ihave HS := bytesQ_mv (b := x 2 - 256 + BitVec.ofNat 64 1) (by subst hw; sl_simp; rw [hy2]; try bv_omega) $$ HS
  ihave HD := bytesQ_mv (b := x 2 - 192 + BitVec.ofNat 64 (σ + 2)) (by subst hw; sl_simp; rw [h19]; try bv_omega) $$ HD
  ihave ⟨%A1, %hA1, HA⟩ := HkA $$ %_ %(by simp [hA]; omega) HS
  ihave ⟨%B2, %hB2, HB⟩ := HkB $$ %_ %(by simp [hB1]; omega) HD
  iapply tn_964 hx0 hgp hsp hsl (σ + 1 + K) (by omega) (y := z) (A := A1) (B := B2)
    ⟨by subst hz; eclobu (Clobbers.trans (show Clobbers x w _ by subst hw; eclobu hy.1) (Clobbers.mono hcl (by simp [callerSaved]))),
      by subst hz; sl_simp; rw [hcl 2 (by decide)]; subst hw; sl_simp; exact hy2⟩ hg
    (by subst hz; sl_simp; rw [hcl 9 (by decide)]; subst hw; sl_simp; exact h9)
    (by subst hz; sl_simp; rw [hx8, hx18]; subst hw; sl_simp; rw [h19, h18]; bv_omega)
    (by simp [hA1, hA]) (by simp [hB2, hB1]) $$ HC HΦ
  isplitl [HA HB HF]
  · isplitl [HA]; · iexact HA
    isplitl [HB]; · iexact HB
    iexact HF
  iexact HR

set_option maxHeartbeats 8000000 in
/-- `4000892c`: `B[σ] = A[0]`; one digit goes straight to the exponent, more to `40008940`. -/
theorem tn_92c {y g : Nat → BitVec 64} {A B : List Byte} (σ K : Nat) (hσ : σ ≤ 1)
    (hK' : K ≤ 30) (hy : NS x y) (hg : FN f g) (h9 : y 9 = x 2 - 192)
    (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ) (h18 : y 18 = BitVec.ofNat 64 K)
    (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x464#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Ha, HkA⟩ := buf_acc A 0 1 (by omega) $$ HA
  ihave Ha := ptsN_mv (b := y 2) (by rw [hy2]; bv_omega) $$ Ha
  sl_step Hc with Ha
  ihave Ha := ptsN_mv (b := x 2 - 256) (by rw [hy2]) $$ Ha
  ihave HA := HkA $$ Ha
  ihave ⟨%A1, %hA1, HA⟩ := bytes_forget _ 64 (by simp [bytesOf, hA]) $$ HA
  sl_step Hc
  sl_step Hc
  ihave ⟨Hb, HkB⟩ := buf_acc B σ 1 (by omega) $$ HB
  ihave Hb := ptsN_mv (b := y 19) (by rw [h19]; try bv_omega) $$ Hb
  sl_step Hc with Hb
  ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 σ) (by rw [h19]; try bv_omega) $$ Hb
  ihave HB := HkB $$ Hb
  ihave ⟨%B1, %hB1, HB⟩ := bytes_forget _ 64 (by simp [bytesOf, hB]; omega) $$ HB
  sl_step Hc
  sl_cases hb
  · sl_regs z hz
    iapply tn_964 hx0 hgp hsp hsl (σ + 1) (by omega) (y := z) (A := A1) (B := B1)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; rw [h19]; bv_omega) hA1 hB1 $$ HC HΦ
    isplitl [HA HB HF]
    · isplitl [HA]; · iexact HA
      isplitl [HB]; · iexact HB
      iexact HF
    iexact HR
  · sl_regs z hz
    have hK : 2 ≤ K := by
      simp only [hy0, h18] at hb
      rcases (by omega : K = 0 ∨ K = 1 ∨ 2 ≤ K) with rfl | rfl | h
      · revert hb; decide
      · revert hb; decide
      · exact h
    iapply tn_940 hx0 hgp hsp hsl σ K hσ hK hK' (y := z) (A := A1) (B := B1)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact h18)
      hA1 hB1 $$ HC HΦ
    isplitl [HA HB HF]
    · isplitl [HA]; · iexact HA
      isplitl [HB]; · iexact HB
      iexact HF
    iexact HR

set_option maxHeartbeats 8000000 in
/-- `40008760`: `B[σ] = A[0]` (positive exponent); more than one digit goes to `40008940`. -/
theorem tn_760 {y g : Nat → BitVec 64} {A B : List Byte} (σ K : Nat) (hσ : σ ≤ 1)
    (hK' : K ≤ 30) (hy : NS x y) (hg : FN f g) (h9 : y 9 = x 2 - 192)
    (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ) (h18 : y 18 = BitVec.ofNat 64 K)
    (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x298#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Ha, HkA⟩ := buf_acc A 0 1 (by omega) $$ HA
  ihave Ha := ptsN_mv (b := y 2) (by rw [hy2]; bv_omega) $$ Ha
  sl_step Hc with Ha
  ihave Ha := ptsN_mv (b := x 2 - 256) (by rw [hy2]) $$ Ha
  ihave HA := HkA $$ Ha
  ihave ⟨%A1, %hA1, HA⟩ := bytes_forget _ 64 (by simp [bytesOf, hA]) $$ HA
  sl_step Hc
  ihave ⟨Hb, HkB⟩ := buf_acc B σ 1 (by omega) $$ HB
  ihave Hb := ptsN_mv (b := y 19) (by rw [h19]; try bv_omega) $$ Hb
  sl_step Hc with Hb
  ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 σ) (by rw [h19]; try bv_omega) $$ Hb
  ihave HB := HkB $$ Hb
  ihave ⟨%B1, %hB1, HB⟩ := bytes_forget _ 64 (by simp [bytesOf, hB]; omega) $$ HB
  sl_step Hc
  sl_cases hb
  · sl_regs z hz
    have hK : 2 ≤ K := by
      simp only [hy0, h18] at hb
      rcases (by omega : K = 0 ∨ K = 1 ∨ 2 ≤ K) with rfl | rfl | h
      · revert hb; decide
      · revert hb; decide
      · exact h
    iapply tn_940 hx0 hgp hsp hsl σ K hσ hK hK' (y := z) (A := A1) (B := B1)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact h18)
      hA1 hB1 $$ HC HΦ
    isplitl [HA HB HF]
    · isplitl [HA]; · iexact HA
      isplitl [HB]; · iexact HB
      iexact HF
    iexact HR
  · sl_step Hc
    sl_step Hc
    sl_regs z hz
    iapply tn_778 hx0 hgp hsp hsl (σ + 1) (by omega) (y := z) (A := A1) (B := B1)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; rw [h19]; bv_omega) hA1 hB1 $$ HC HΦ
    isplitl [HA HB HF]
    · isplitl [HA]; · iexact HA
      isplitl [HB]; · iexact HB
      iexact HF
    iexact HR

set_option maxHeartbeats 8000000 in
/-- `4000881c`: `memcpy(o, digits, K); o += K`, then the terminator. -/
theorem tn_81c {y g : Nat → BitVec 64} {A B : List Byte} (P K : Nat) (hPK : P + K < 64) (hy : NS x y)
    (hg : FN f g) (h9 : y 9 = x 2 - 192) (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 P)
    (h18 : y 18 = BitVec.ofNat 64 K) (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x354#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  iterate 4 sl_step Hc
  sl_regs w hw
  iapply nm_cpy (a := x 2 - 256) (b := x 2 - 192) 0 P K (by omega) (by omega) (by omega) (by subst hw; sl_simp; try exact hy0)
    (by subst hw; sl_simp; rw [hy2]; try bv_omega) (by subst hw; sl_simp; exact h19)
    (by subst hw; sl_simp; exact h18) $$ Hc HA HB
  iintro %A1 %B1 %x' %⟨hA1, hB1, hcl⟩ HA HB
  have hpc : w 1 &&& ~~~1#64 = &to_string+0x364#64 := by subst hw; sl_simp
  rw [hpc]; clear hpc
  sl_step Hc
  sl_regs z hz
  iapply tn_830 hx0 hgp hsp hsl (P + K) hPK (y := z) (A := A1) (B := B1)
    ⟨by subst hz; eclobu (Clobbers.trans (show Clobbers x w _ by subst hw; eclobu hy.1) (Clobbers.mono hcl (by simp [callerSaved]))),
      by subst hz; sl_simp; rw [hcl 2 (by decide)]; subst hw; sl_simp; exact hy2⟩ hg
    (by subst hz; sl_simp; rw [hcl 9 (by decide)]; subst hw; sl_simp; exact h9)
    (by subst hz; sl_simp; rw [hcl 19 (by decide), hcl 18 (by decide)]; subst hw; sl_simp; rw [h19, h18]; bv_omega)
    (by rw [hA1, hA]) (by rw [hB1, hB]) $$ HC HΦ
  nm_pack

set_option maxHeartbeats 8000000 in
/-- The zero loop at `40008800`: `do *p++ = '0'; while (++j < Z)`, then `o += Z` and the digits. -/
theorem tn_800 (σ K Z W : Nat) (hZW : Z ≤ W) (hW : W ≤ 5) (hσK : σ + K ≤ 29) :
    ∀ r j {y g : Nat → BitVec 64} {A B : List Byte}, j + r + 1 = W → NS x y → FN f g →
    y 9 = x 2 - 192 → y 11 = 48#64 → y 13 = x 2 - 192 + BitVec.ofNat 64 (σ + 2 + j) →
    y 14 = BitVec.ofNat 64 j → y 12 = BitVec.ofNat 64 Z → y 19 = x 2 - 192 + BitVec.ofNat 64 (σ + 2) →
    y 18 = BitVec.ofNat 64 K → A.length = 64 → B.length = 64 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x338#64, y, g⟩) {{ Φ }} := by
  intro r
  induction r with
  | zero =>
    intro j y g A B hj hy hg h9 h11 h13 h14 h12 h19 h18 hA hB
    iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
    ihave #Hc := rtCtx_text $$ HC
    ihave ⟨Hb, HkB⟩ := buf_acc B (σ + 2 + j) 1 (by omega) $$ HB
    ihave Hb := ptsN_mv (b := y 13) (by rw [h13]) $$ Hb
    sl_step Hc with Hb
    ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 (σ + 2 + j)) (by rw [h13]) $$ Hb
    ihave HB := HkB $$ Hb
    ihave ⟨%B1, %hB1, HB⟩ := bytes_forget _ 64 (by simp [bytesOf, hB]; omega) $$ HB
    iterate 3 sl_step Hc
    have hj1 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 14 + 1#64)) = BitVec.ofNat 64 (j + 1) := by
      rw [h14, show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) by bv_omega]
      exact sext_small _ (by simp; omega)
    sl_cases hb
    · rw [hj1, h12, nm_slt _ _ (by omega) (by omega)] at hb; simp at hb; omega
    · iterate 3 sl_step Hc
      sl_regs z hz
      iapply tn_81c hx0 hgp hsp hsl (σ + 2 + Z) K (by omega) (y := z) (A := A) (B := B1)
        ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
        (by subst hz; sl_simp; exact h9)
        (by subst hz; sl_simp; rw [h19, h12, nm_zext _ (by omega)]; bv_omega)
        (by subst hz; sl_simp; exact h18) hA hB1 $$ HC HΦ
      nm_pack
  | succ r ih =>
    intro j y g A B hj hy hg h9 h11 h13 h14 h12 h19 h18 hA hB
    iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
    ihave #Hc := rtCtx_text $$ HC
    ihave ⟨Hb, HkB⟩ := buf_acc B (σ + 2 + j) 1 (by omega) $$ HB
    ihave Hb := ptsN_mv (b := y 13) (by rw [h13]) $$ Hb
    sl_step Hc with Hb
    ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 (σ + 2 + j)) (by rw [h13]) $$ Hb
    ihave HB := HkB $$ Hb
    ihave ⟨%B1, %hB1, HB⟩ := bytes_forget _ 64 (by simp [bytesOf, hB]; omega) $$ HB
    iterate 3 sl_step Hc
    have hj1 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 14 + 1#64)) = BitVec.ofNat 64 (j + 1) := by
      rw [h14, show BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) by bv_omega]
      exact sext_small _ (by simp; omega)
    sl_cases hb
    · sl_regs z hz
      iapply ih (j + 1) (y := z) (A := A) (B := B1) (by omega)
        ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
        (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h11)
        (by subst hz; sl_simp; rw [h13]; bv_omega) (by subst hz; sl_simp; exact hj1)
        (by subst hz; sl_simp; exact h12) (by subst hz; sl_simp; exact h19)
        (by subst hz; sl_simp; exact h18) hA hB1 $$ HC HΦ
      nm_pack
    · iterate 3 sl_step Hc
      sl_regs z hz
      iapply tn_81c hx0 hgp hsp hsl (σ + 2 + Z) K (by omega) (y := z) (A := A) (B := B1)
        ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
        (by subst hz; sl_simp; exact h9)
        (by subst hz; sl_simp; rw [h19, h12, nm_zext _ (by omega)]; bv_omega)
        (by subst hz; sl_simp; exact h18) hA hB1 $$ HC HΦ
      nm_pack

set_option maxHeartbeats 8000000 in
/-- `400087d0` (exponent `-(Z+1)`, `Z ≤ 5`): `0.`, `Z` zeros and the digits. -/
theorem tn_7d0 {y g : Nat → BitVec 64} {A B : List Byte} (σ K Z : Nat) (hσ : σ ≤ 1) (hσK : σ + K ≤ 29)
    (hZ : Z ≤ 5) (hy : NS x y) (hg : FN f g) (h9 : y 9 = x 2 - 192)
    (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ) (h18 : y 18 = BitVec.ofNat 64 K)
    (h20 : BitVec.extractLsb' 0 32 (y 20) = BitVec.ofNat 32 (4294967295 - Z))
    (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x308#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  ihave ⟨Hb, HkB⟩ := buf_acc B σ 1 (by omega) $$ HB
  ihave Hb := ptsN_mv (b := y 19) (by rw [h19]; try bv_omega) $$ Hb
  sl_step Hc with Hb
  ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 σ) (by rw [h19]; try bv_omega) $$ Hb
  ihave HB := HkB $$ Hb
  ihave ⟨%B1, %hB1, HB⟩ := bytes_forget _ 64 (by simp [bytesOf, hB]; omega) $$ HB
  sl_step Hc
  sl_step Hc
  ihave ⟨Hb, HkB⟩ := buf_acc B1 (σ + 1) 1 (by omega) $$ HB
  ihave Hb := ptsN_mv (b := y 19 + 1) (by rw [h19]; bv_omega) $$ Hb
  sl_step Hc with Hb
  ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 (σ + 1)) (by rw [h19]; bv_omega) $$ Hb
  ihave HB := HkB $$ Hb
  ihave ⟨%B2, %hB2, HB⟩ := bytes_forget _ 64 (by simp [bytesOf, hB1]; omega) $$ HB
  iterate 4 sl_step Hc
  have h2 : y 19 + 2#64 = x 2 - 192 + BitVec.ofNat 64 (σ + 2) := by rw [h19]; bv_omega
  sl_cases hb
  · sl_regs z hz
    iapply tn_81c hx0 hgp hsp hsl (σ + 2) K (by omega) (y := z) (A := A) (B := B2)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h2)
      (by subst hz; sl_simp; exact h18) hA hB2 $$ HC HΦ
    nm_pack
  · iterate 3 sl_step Hc
    sl_regs z hz
    iapply tn_800 hx0 hgp hsp hsl σ K Z (max Z 1) (by omega) (by omega) hσK (max Z 1 - 1) 0
      (y := z) (A := A) (B := B2) (by omega)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; try simp [hy0])
      (by subst hz; sl_simp; exact h2) (by subst hz; sl_simp; try simp [hy0])
      (by subst hz; sl_simp; exact nm_sext_not _ Z hZ h20)
      (by subst hz; sl_simp; exact h2) (by subst hz; sl_simp; exact h18) hA hB2 $$ HC HΦ
    nm_pack

set_option maxHeartbeats 8000000 in
/-- `40008b10` (`M < K`): `digits[0..M) . digits[M..K)`. -/
theorem tn_b10 {y g : Nat → BitVec 64} {A B : List Byte} (σ K M : Nat) (hσK : σ + K ≤ 29) (hMK : M < K)
    (hy : NS x y) (hg : FN f g) (h9 : y 9 = x 2 - 192) (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ)
    (h18 : y 18 = BitVec.ofNat 64 K) (h21 : y 21 = BitVec.ofNat 64 M) (h22 : y 22 = BitVec.ofNat 64 M)
    (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x648#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  iterate 4 sl_step Hc
  sl_regs w hw
  iapply nm_cpy (a := x 2 - 256) (b := x 2 - 192) 0 σ M (by omega) (by omega) (by omega)
    (by subst hw; sl_simp; try exact hy0) (by subst hw; sl_simp; rw [hy2]; try bv_omega)
    (by subst hw; sl_simp; exact h19) (by subst hw; sl_simp; exact h21) $$ Hc HA HB
  iintro %A1 %B1 %x' %⟨hA1, hB1, hcl⟩ HA HB
  have hpc : w 1 &&& ~~~1#64 = &to_string+0x658#64 := by subst hw; sl_simp
  rw [hpc]; clear hpc
  have e0 : x' 0 = 0 := by rw [hcl 0 (by decide)]; subst hw; sl_simp; try exact hy0
  have e2 : x' 2 = x 2 - 256 := by rw [hcl 2 (by decide)]; subst hw; sl_simp; exact hy2
  have e9 : x' 9 = x 2 - 192 := by rw [hcl 9 (by decide)]; subst hw; sl_simp; exact h9
  have e18 : x' 18 = BitVec.ofNat 64 K := by rw [hcl 18 (by decide)]; subst hw; sl_simp; exact h18
  have e19 : x' 19 = x 2 - 192 + BitVec.ofNat 64 σ := by rw [hcl 19 (by decide)]; subst hw; sl_simp; exact h19
  have e21 : x' 21 = BitVec.ofNat 64 M := by rw [hcl 21 (by decide)]; subst hw; sl_simp; exact h21
  have e22 : x' 22 = BitVec.ofNat 64 M := by rw [hcl 22 (by decide)]; subst hw; sl_simp; exact h22
  have hxw : Clobbers x x' (1::2::8::9::18::19::20::21::22::callerSaved) :=
    Clobbers.trans (show Clobbers x w _ by subst hw; eclobu hy.1) (Clobbers.mono hcl (by simp [callerSaved]))
  iterate 7 sl_step Hc
  ihave ⟨Hb, HkB⟩ := buf_acc B1 (σ + M) 1 (by omega) $$ HB
  ihave Hb := ptsN_mv (b := x' 19 + x' 21) (by rw [e19, e21]; bv_omega) $$ Hb
  sl_step Hc with Hb
  ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 (σ + M)) (by rw [e19, e21]; bv_omega) $$ Hb
  ihave HB := HkB $$ Hb
  ihave ⟨%B2, %hB2, HB⟩ := bytes_forget _ 64 (by simp [bytesOf, hB1, hB]; omega) $$ HB
  sl_step Hc
  sl_regs w2 hw2
  have hsub : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x' 18) - BitVec.extractLsb' 0 32 (x' 22))
      = BitVec.ofNat 64 (K - M) := by rw [e18, e22]; exact nm_subw K M (by omega) (by omega)
  iapply nm_cpy (a := x 2 - 256) (b := x 2 - 192) M (σ + M + 1) (K - M) (by omega) (by omega) (by omega)
    (by subst hw2; sl_simp; try exact e0) (by subst hw2; sl_simp; rw [e2, e21])
    (by subst hw2; sl_simp; rw [e19, e21]; bv_omega) (by subst hw2; sl_simp; exact hsub) $$ Hc HA HB
  iintro %A2 %B3 %x'' %⟨hA2, hB3, hcl2⟩ HA HB
  have hpc : w2 1 &&& ~~~1#64 = &to_string+0x67c#64 := by subst hw2; sl_simp
  rw [hpc]; clear hpc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply tn_830 hx0 hgp hsp hsl (σ + K + 1) (by omega) (y := z) (A := A2) (B := B3)
    ⟨by subst hz; eclobu (Clobbers.trans (show Clobbers x w2 _ by subst hw2; eclobu hxw)
        (Clobbers.mono hcl2 (by simp [callerSaved]))),
      by subst hz; sl_simp; rw [hcl2 2 (by decide)]; subst hw2; sl_simp; exact e2⟩ hg
    (by subst hz; sl_simp; rw [hcl2 9 (by decide)]; subst hw2; sl_simp; exact e9)
    (by subst hz; sl_simp; rw [hcl2 10 (by decide), hcl2 22 (by decide)]; subst hw2; sl_simp
        rw [hsub, e19, e21, nm_add3 _ _ _ _ (by omega)])
    (by rw [hA2, hA1, hA]) (by rw [hB3, hB2]) $$ HC HΦ
  nm_pack

set_option maxHeartbeats 8000000 in
/-- The zero-fill loop at `40008b7c`: `do *o++ = '0'; while (o != end)`. -/
theorem tn_b7c (E : Nat) (hE : E < 64) :
    ∀ r P {y g : Nat → BitVec 64} {A B : List Byte}, P + r + 1 = E → NS x y → FN f g →
    y 9 = x 2 - 192 → y 14 = 48#64 → y 15 = x 2 - 192 + BitVec.ofNat 64 P →
    y 10 = x 2 - 192 + BitVec.ofNat 64 E → A.length = 64 → B.length = 64 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x6b4#64, y, g⟩) {{ Φ }} := by
  intro r
  induction r with
  | zero =>
    intro P y g A B hP hy hg h9 h14 h15 h10 hA hB
    iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
    ihave #Hc := rtCtx_text $$ HC
    sl_step Hc
    ihave ⟨Hb, HkB⟩ := buf_acc B P 1 (by omega) $$ HB
    ihave Hb := ptsN_mv (b := y 15 + 1#64 + 18446744073709551615#64) (by rw [h15]; bv_omega) $$ Hb
    sl_step Hc with Hb
    ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 P) (by rw [h15]; bv_omega) $$ Hb
    ihave HB := HkB $$ Hb
    ihave ⟨%B1, %hB1, HB⟩ := bytes_forget _ 64 (by simp [bytesOf, hB]; omega) $$ HB
    sl_step Hc
    sl_cases hb
    · exfalso; revert hb; rw [h10, h15]; simp; bv_omega
    · sl_step Hc
      sl_regs z hz
      iapply tn_830 hx0 hgp hsp hsl E hE (y := z) (A := A) (B := B1)
        ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
        (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h10) hA hB1 $$ HC HΦ
      nm_pack
  | succ r ih =>
    intro P y g A B hP hy hg h9 h14 h15 h10 hA hB
    iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
    ihave #Hc := rtCtx_text $$ HC
    sl_step Hc
    ihave ⟨Hb, HkB⟩ := buf_acc B P 1 (by omega) $$ HB
    ihave Hb := ptsN_mv (b := y 15 + 1#64 + 18446744073709551615#64) (by rw [h15]; bv_omega) $$ Hb
    sl_step Hc with Hb
    ihave Hb := ptsN_mv (b := x 2 - 192 + BitVec.ofNat 64 P) (by rw [h15]; bv_omega) $$ Hb
    ihave HB := HkB $$ Hb
    ihave ⟨%B1, %hB1, HB⟩ := bytes_forget _ 64 (by simp [bytesOf, hB]; omega) $$ HB
    sl_step Hc
    sl_cases hb
    · sl_regs z hz
      iapply ih (P + 1) (y := z) (A := A) (B := B1) (by omega)
        ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
        (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h14)
        (by subst hz; sl_simp; rw [h15]; bv_omega) (by subst hz; sl_simp; exact h10) hA hB1 $$ HC HΦ
      nm_pack
    · exfalso; revert hb; rw [h10, h15]; simp; bv_omega

set_option maxHeartbeats 8000000 in
/-- `40008b4c` (`K ≤ M ≤ 21`): `digits[0..K)` followed by `M - K` zeros. -/
theorem tn_b4c {y g : Nat → BitVec 64} {A B : List Byte} (σ K M : Nat) (hσ : σ ≤ 1) (hKM : K ≤ M)
    (hM : M ≤ 21) (hy : NS x y) (hg : FN f g) (h9 : y 9 = x 2 - 192)
    (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ) (h18 : y 18 = BitVec.ofNat 64 K)
    (h8 : y 8 = BitVec.ofNat 64 K) (h21 : y 21 = BitVec.ofNat 64 M)
    (h20 : K < M → BitVec.extractLsb' 0 32 (y 20) = BitVec.ofNat 32 (M - 1))
    (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x684#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  iterate 4 sl_step Hc
  sl_regs w hw
  iapply nm_cpy (a := x 2 - 256) (b := x 2 - 192) 0 σ K (by omega) (by omega) (by omega)
    (by subst hw; sl_simp; try exact hy0) (by subst hw; sl_simp; rw [hy2]; try bv_omega)
    (by subst hw; sl_simp; exact h19) (by subst hw; sl_simp; exact h18) $$ Hc HA HB
  iintro %A1 %B1 %x' %⟨hA1, hB1, hcl⟩ HA HB
  have hpc : w 1 &&& ~~~1#64 = &to_string+0x694#64 := by subst hw; sl_simp
  rw [hpc]; clear hpc
  have e0 : x' 0 = 0 := by rw [hcl 0 (by decide)]; subst hw; sl_simp; try exact hy0
  have e2 : x' 2 = x 2 - 256 := by rw [hcl 2 (by decide)]; subst hw; sl_simp; exact hy2
  have e8 : x' 8 = BitVec.ofNat 64 K := by rw [hcl 8 (by decide)]; subst hw; sl_simp; exact h8
  have e9 : x' 9 = x 2 - 192 := by rw [hcl 9 (by decide)]; subst hw; sl_simp; exact h9
  have e18 : x' 18 = BitVec.ofNat 64 K := by rw [hcl 18 (by decide)]; subst hw; sl_simp; exact h18
  have e19 : x' 19 = x 2 - 192 + BitVec.ofNat 64 σ := by rw [hcl 19 (by decide)]; subst hw; sl_simp; exact h19
  have e20 : x' 20 = y 20 := by rw [hcl 20 (by decide)]; subst hw; sl_simp
  have e21 : x' 21 = BitVec.ofNat 64 M := by rw [hcl 21 (by decide)]; subst hw; sl_simp; exact h21
  have hxw : Clobbers x x' (1::2::8::9::18::19::20::21::22::callerSaved) :=
    Clobbers.trans (show Clobbers x w _ by subst hw; eclobu hy.1) (Clobbers.mono hcl (by simp [callerSaved]))
  have h15 : x' 19 + x' 18 = x 2 - 192 + BitVec.ofNat 64 (σ + K) := by rw [e19, e18]; bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hb <;> rw [e18, e21, nm_slt _ _ (by omega) (by omega)] at hb
  · have hKM' : K = M := by simp at hb; omega
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    iapply tn_830 hx0 hgp hsp hsl (σ + K) (by omega) (y := z) (A := A1) (B := B1)
      ⟨by subst hz; eclobu hxw, by subst hz; sl_simp; exact e2⟩ hg
      (by subst hz; sl_simp; exact e9) (by subst hz; sl_simp; exact h15)
      (by rw [hA1, hA]) (by rw [hB1, hB]) $$ HC HΦ
    nm_pack
  · have hKM' : K < M := by simp at hb; omega
    iterate 6 sl_step Hc
    sl_regs z hz
    iapply tn_b7c hx0 hgp hsp hsl (σ + M) (by omega) (M - K - 1) (σ + K) (y := z) (A := A1) (B := B1)
      (by omega) ⟨by subst hz; eclobu hxw, by subst hz; sl_simp; exact e2⟩ hg
      (by subst hz; sl_simp; exact e9) (by subst hz; sl_simp; try simp [e0])
      (by subst hz; sl_simp; exact h15)
      (by subst hz; sl_simp; rw [e20, e8, h15, nm_zext_subw _ M K (h20 hKM') hKM' (by omega), nm_add2]; congr 2; omega)
      (by rw [hA1, hA]) (by rw [hB1, hB]) $$ HC HΦ
    nm_pack

set_option maxHeartbeats 8000000 in
/-- The case dispatch at `40008754` on the decimal exponent `N = e + 1` (`e` from `atoi`). -/
theorem tn_754 {y g : Nat → BitVec 64} {A B : List Byte} (σ K : Nat) (hσ : σ ≤ 1) (hσK : σ + K ≤ 29)
    (hy : NS x y) (hg : FN f g) (h9 : y 9 = x 2 - 192)
    (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ) (h18 : y 18 = BitVec.ofNat 64 K)
    (h8 : y 8 = BitVec.ofNat 64 K)
    (h21 : y 21 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 20 + 1#64)))
    (h22 : y 22 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 20 + 1#64)))
    (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x28c#64, y, g⟩) {{ Φ }} := by
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  sl_cases h1
  · iterate 3 sl_step Hc
    sl_cases h2
    · obtain ⟨M, hM, hN⟩ := nm_cls2 (y 20) h2
      rw [h21, hN, h18, nm_slt _ _ (by omega) (by omega)] at h1
      simp only [decide_eq_true_eq] at h1
      sl_regs z hz
      iapply tn_b10 hx0 hgp hsp hsl σ K (M + 1) hσK h1 (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg (by subst hz; sl_simp; exact h9)
        (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact h18)
        (by subst hz; sl_simp; rw [h21, hN]) (by subst hz; sl_simp; rw [h22, hN]) hA hB $$ HC HΦ H
    · iterate 3 sl_step Hc
      sl_cases h3
      · sl_regs z hz
        iapply tn_92c hx0 hgp hsp hsl σ K hσ (by omega) (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg (by subst hz; sl_simp; exact h9)
          (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact h18) hA hB $$ HC HΦ H
      · obtain ⟨Z, hZ, hA20⟩ := nm_cls3 (y 20) h3
        sl_regs z hz
        iapply tn_7d0 hx0 hgp hsp hsl σ K Z hσ hσK hZ (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg (by subst hz; sl_simp; exact h9)
          (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact h18)
          (by subst hz; sl_simp; exact hA20) hA hB $$ HC HΦ H
  · sl_step Hc
    sl_step Hc
    sl_cases h2
    · rw [h21, h18] at h1; rw [h21] at h2
      obtain ⟨M, hKM, hM, hN, hA20⟩ := nm_cls1 (y 20) K (by omega) h1 h2
      sl_regs z hz
      iapply tn_b4c hx0 hgp hsp hsl σ K M hσ hKM hM (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
        (by subst hz; sl_simp; exact h9)
        (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact h18) (by subst hz; sl_simp; exact h8)
        (by subst hz; sl_simp; rw [h21, hN]) (fun h => by subst hz; sl_simp; exact hA20 h) hA hB $$ HC HΦ H
    · sl_regs z hz
      iapply tn_760 hx0 hgp hsp hsl σ K hσ (by omega) (y := z) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
        (by subst hz; sl_simp; exact h9)
        (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact h18) hA hB $$ HC HΦ H

set_option maxHeartbeats 8000000 in
/-- The trailing-zero loop at `4000874c`: `while (k > 1 && digits[k-1] == '0') k--`. -/
theorem tn_74c (σ : Nat) (hσ : σ ≤ 1) :
    ∀ K {y g : Nat → BitVec 64} {A B : List Byte}, σ + K ≤ 29 → NS x y → FN f g →
    y 9 = x 2 - 192 → y 19 = x 2 - 192 + BitVec.ofNat 64 σ →
    y 8 = BitVec.ofNat 64 K → y 12 = 1#64 → y 11 = 48#64 →
    y 21 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 20 + 1#64)) →
    y 22 = BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 20 + 1#64)) → A.length = 64 → B.length = 64 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x284#64, y, g⟩) {{ Φ }} := by
  intro K
  induction K with
  | zero =>
    intro y g A B hσK hy hg h9 h19 h8 h12 h11 h21 h22 hA hB
    have hs : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 8)) = BitVec.ofNat 64 0 := by
      rw [h8]; exact sext_small _ (by simp)
    iintro #HC #HΦ H
    ihave #Hc := rtCtx_text $$ HC
    sl_step Hc
    sl_step Hc
    sl_cases hb
    · exfalso; revert hb; rw [hs, h12]; decide
    · sl_regs z hz
      iapply tn_754 hx0 hgp hsp hsl σ 0 hσ hσK (y := z)
        ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2⟩ hg
        (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact hs)
        (by subst hz; sl_simp; exact h8) (by subst hz; sl_simp; exact h21) (by subst hz; sl_simp; exact h22)
        hA hB $$ HC HΦ H
  | succ K ih =>
    intro y g A B hσK hy hg h9 h19 h8 h12 h11 h21 h22 hA hB
    have hy2 := hy.2
    have hs : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 8)) = BitVec.ofNat 64 (K + 1) := by
      rw [h8]; exact sext_small _ (by simp; omega)
    iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
    ihave #Hc := rtCtx_text $$ HC
    sl_step Hc
    sl_step Hc
    sl_cases h1 <;> rw [hs, h12, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      nm_slt _ _ (by omega) (by omega)] at h1 <;> simp only [decide_eq_true_eq] at h1
    · have hK1 : y 8 + 18446744073709551615#64 = BitVec.ofNat 64 K := by rw [h8]; bv_omega
      sl_step Hc
      sl_step Hc
      ihave ⟨Ha, HkA⟩ := buf_acc A K 1 (by omega) $$ HA
      ihave Ha := ptsN_mv (b := y 2 + (y 8 + 18446744073709551615#64)) (by rw [hy2, hK1]) $$ Ha
      sl_step Hc with Ha
      ihave Ha := ptsN_mv (b := x 2 - 256 + BitVec.ofNat 64 K) (by rw [hy2, hK1]) $$ Ha
      ihave HA := HkA $$ Ha
      ihave ⟨%A1, %hA1, HA⟩ := bytes_forget _ 64 (by simp [bytesOf, hA]; omega) $$ HA
      sl_step Hc
      sl_cases h2
      · sl_regs z hz
        iapply tn_754 hx0 hgp hsp hsl σ (K + 1) hσ hσK (y := z) (A := A1) (B := B)
          ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
          (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact hs)
          (by subst hz; sl_simp; exact h8) (by subst hz; sl_simp; exact h21) (by subst hz; sl_simp; exact h22)
          hA1 hB $$ HC HΦ
        nm_pack
      · sl_step Hc
        sl_regs z hz
        iapply ih (y := z) (A := A1) (B := B) (by omega)
          ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
          (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact hK1)
          (by subst hz; sl_simp; exact h12) (by subst hz; sl_simp; exact h11)
          (by subst hz; sl_simp; exact h21) (by subst hz; sl_simp; exact h22) hA1 hB $$ HC HΦ
        nm_pack
    · sl_regs z hz
      iapply tn_754 hx0 hgp hsp hsl σ (K + 1) hσ hσK (y := z) (A := A) (B := B)
        ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
        (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact hs)
        (by subst hz; sl_simp; exact h8) (by subst hz; sl_simp; exact h21) (by subst hz; sl_simp; exact h22)
        hA hB $$ HC HΦ
      nm_pack

set_option maxHeartbeats 8000000 in
/-- `atoi(tmp + P)` at `40008714` (the exponent of the `%e` output), then the trailing-zero loop. -/
theorem tn_714 {y g : Nat → BitVec 64} {A B : List Byte} (σ K P T : Nat) (hσ : σ ≤ 1) (hσK : σ + K ≤ 29)
    (hPT : P ≤ T) (hT : T < 40) (hAT : A[24 + T]? = some 0) (hy : NS x y) (hg : FN f g)
    (h9 : y 9 = x 2 - 192) (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ) (h8 : y 8 = BitVec.ofNat 64 K)
    (h10 : y 10 = BitVec.ofNat 64 P) (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x24c#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  have hW := tsW_ge nj
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HSv, Hl, HW, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  rw [show tsW nj - 32 = tsW nj - 36 + 4 by omega]
  ihave ⟨Hl, Hs⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 288)
    (tsW nj - 36) 4 (by bv_omega)).1 $$ Hl
  ihave ⟨%os, Hos, HS, He, HAl, HH, Hbn, Hdg, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave ⟨Hstr, HkA⟩ := bytes_sub' A (24 + P) (T - P + 1) (by omega) $$ HA
  rw [nm_take_nul A P T hPT hAT]
  iterate 3 sl_step Hc
  sl_regs w hw
  have hw2 : w 2 = x 2 - 256 := by subst hw; sl_simp; exact hy2
  iapply atoi_spec w g (.own 1) rwPerm ((A.drop (24 + P)).take (T - P)) Φ (by subst hw; sl_simp; try exact hy0)
    (by subst hw; sl_simp; exact hy3) (by rw [hw2]; bv_omega) rfl $$ Hc [Hs] He [Hstr]
  · rw [hw2]; iapply slots_mv (by bv_omega) $$ Hs
  · iapply bytesQ_mv _ $$ Hstr; subst hw; sl_simp; rw [hy2, h10]; bv_omega
  iintro %x' %hcl Hs He Hstr
  have hpc : w 1 &&& ~~~1#64 = &to_string+0x258#64 := by subst hw; sl_simp
  rw [hpc]; clear hpc
  have e9 : x' 9 = x 2 - 192 := by rw [hcl 9 (by decide)]; subst hw; sl_simp; exact h9
  have e19 : x' 19 = x 2 - 192 + BitVec.ofNat 64 σ := by rw [hcl 19 (by decide)]; subst hw; sl_simp; exact h19
  have e8 : x' 8 = BitVec.ofNat 64 K := by rw [hcl 8 (by decide)]; subst hw; sl_simp; exact h8
  have e0 : x' 0 = 0 := by rw [hcl 0 (by decide)]; subst hw; sl_simp; try exact hy0
  have hxw : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: callerSaved) :=
    Clobbers.trans (show Clobbers x w _ by subst hw; eclobu hy.1) (Clobbers.mono hcl (by simp [callerSaved]))
  have e2 : x' 2 = x 2 - 256 := by rw [hcl 2 (by decide)]; exact hw2
  ihave HSs := slots_mv (b := x 2 - 288) (by rw [hw2]; bv_omega) $$ Hs
  ihave Hstr := bytesQ_mv (b := x 2 - 256 + BitVec.ofNat 64 (24 + P)) (by subst hw; sl_simp; rw [hy2, h10]; bv_omega) $$ Hstr
  ihave ⟨%A1, %hA1, HA⟩ := HkA $$ %_ %(by simp [hA]; omega) Hstr
  iterate 6 sl_step Hc
  sl_regs z hz
  iapply tn_74c hx0 hgp hsp hsl σ hσ K (y := z) (A := A1) hσK
    ⟨by subst hz; eclobu hxw, by subst hz; sl_simp; exact e2⟩ hg
    (by subst hz; sl_simp; exact e9) (by subst hz; sl_simp; exact e19) (by subst hz; sl_simp; exact e8)
    (by subst hz; sl_simp) (by subst hz; sl_simp) (by subst hz; sl_simp) (by subst hz; sl_simp)
    (by rw [hA1, hA]) hB $$ HC HΦ
  isplitl [HA HB HF]
  · isplitl [HA]; · iexact HA
    isplitl [HB]; · iexact HB
    iexact HF
  iframe HSv
  isplitl [Hl HSs]
  · ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 288)
      (tsW nj - 36) 4 (by bv_omega)).2 $$ [Hl HSs]
    · iframe
    rw [show tsW nj - 36 + 4 = tsW nj - 32 by omega]; iexact Hl
  isplitl [Hos HS He HAl HH Hbn Hdg Hsd]
  · unfold rtWorld; iexists os; iframe
  iframe


set_option maxHeartbeats 8000000 in
/-- The scan step at `4000866c`: read `tmp[i+1]`; on `'e'` go to `atoi`, else continue. -/
theorem tn_66c {y g : Nat → BitVec 64} {A B : List Byte} (σ i K T E : Nat) (b : Nat → Byte) (hσ : σ ≤ 1)
    (hσK : σ + K ≤ i + 1) (hT : T ≤ 30) (hiE : i < E) (hET : E < T) (hbE : b E = 101#8) (hbT : b T = 0)
    (hb : ∀ j, i < j → j ≤ T → A[24 + j]? = some (b j)) (hy : NS x y) (hg : FN f g)
    (h9 : y 9 = x 2 - 192) (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ) (h8 : y 8 = BitVec.ofNat 64 K)
    (h13 : y 13 = BitVec.ofNat 64 i) (h14 : y 14 = x 2 - 256 + BitVec.ofNat 64 (24 + i))
    (h16 : y 16 = 46#64) (h11 : y 11 = 101#64) (hA : A.length = 64) (hB : B.length = 64)
    (ih : ∀ K' {y g : Nat → BitVec 64} {A : List Byte}, σ + K' ≤ i + 1 → NS x y → FN f g →
      y 9 = x 2 - 192 → y 19 = x 2 - 192 + BitVec.ofNat 64 σ →
      (∀ j, i + 1 < j → j ≤ T → A[24 + j]? = some (b j)) → i + 1 < E → y 8 = BitVec.ofNat 64 K' →
      y 13 = BitVec.ofNat 64 (i + 1) → y 14 = x 2 - 256 + BitVec.ofNat 64 (24 + (i + 1)) →
      y 16 = 46#64 → y 11 = 101#64 → A.length = 64 →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x190#64, y, g⟩) {{ Φ }}) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x1a4#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hl := hb (i + 1) (by omega) (by omega)
  have hgd : A.getD (24 + (i + 1)) 0 = b (i + 1) := by simp [List.getD_eq_getElem?_getD, hl]
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hd, HAw⟩ := bytesQ_read A (24 + (i + 1)) (x 2 - 256) (by omega) $$ HA
  sl_step Hc with Hd
  ihave HA := HAw $$ Hd
  rw [hgd]
  iterate 3 sl_step Hc
  sl_cases h1
  · sl_step Hc
    sl_regs z hz
    iapply tn_714 hx0 hgp hsp hsl σ K (i + 2) T hσ (by omega) (by omega) (by omega)
      (by rw [← hbT]; exact hb T (by omega) (Nat.le_refl T)) (y := z)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; exact h8)
      (by subst hz; sl_simp; rw [h13]; exact nm_addiw i 2 (by omega)) hA hB $$ HC HΦ
    nm_pack
  · have hne : i + 1 ≠ E := by
      rintro rfl; apply h1; rw [hbE, h11]; decide
    iterate 2 sl_step Hc
    sl_regs z hz
    iapply ih K (y := z) (by omega) ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19)
      (fun j h1 h2 => hb j (by omega) h2) (by omega) (by subst hz; sl_simp; exact h8)
      (by subst hz; sl_simp; rw [h13]; exact nm_addiw i 1 (by omega))
      (by subst hz; sl_simp; rw [h14]; bv_omega) (by subst hz; sl_simp; exact h16)
      (by subst hz; sl_simp; exact h11) hA $$ HC HΦ
    nm_pack

set_option maxHeartbeats 8000000 in
/-- The scan loop head at `40008658`: store a non-`'.'` byte as the next digit. -/
theorem tn_658s {y g : Nat → BitVec 64} {A B : List Byte} (σ i K T E : Nat) (b : Nat → Byte) (hσ : σ ≤ 1)
    (hσK : σ + K ≤ i) (hT : T ≤ 30) (hiE : i < E) (hET : E < T) (hbE : b E = 101#8) (hbT : b T = 0)
    (hb : ∀ j, i < j → j ≤ T → A[24 + j]? = some (b j)) (hy : NS x y) (hg : FN f g)
    (h9 : y 9 = x 2 - 192) (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ) (h8 : y 8 = BitVec.ofNat 64 K)
    (h13 : y 13 = BitVec.ofNat 64 i) (h14 : y 14 = x 2 - 256 + BitVec.ofNat 64 (24 + i))
    (h16 : y 16 = 46#64) (h11 : y 11 = 101#64) (hA : A.length = 64) (hB : B.length = 64)
    (ih : ∀ K' {y g : Nat → BitVec 64} {A : List Byte}, σ + K' ≤ i + 1 → NS x y → FN f g →
      y 9 = x 2 - 192 → y 19 = x 2 - 192 + BitVec.ofNat 64 σ →
      (∀ j, i + 1 < j → j ≤ T → A[24 + j]? = some (b j)) → i + 1 < E → y 8 = BitVec.ofNat 64 K' →
      y 13 = BitVec.ofNat 64 (i + 1) → y 14 = x 2 - 256 + BitVec.ofNat 64 (24 + (i + 1)) →
      y 16 = 46#64 → y 11 = 101#64 → A.length = 64 →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x190#64, y, g⟩) {{ Φ }}) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x190#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  sl_cases h1
  · iapply tn_66c hx0 hgp hsp hsl σ i K T E b hσ (by omega) hT hiE hET hbE hbT hb hy hg h9 h19 h8 h13 h14
      h16 h11 hA hB ih $$ HC HΦ H
  icases H with ⟨⟨HA, HB, HF⟩, HR⟩
  ihave ⟨Hd, HAw⟩ := bytesQ_write A K (x 2 - 256) (by omega) $$ HA
  iterate 2 sl_step Hc
  sl_step Hc with Hd
  ihave HA := HAw $$ Hd
  sl_step Hc
  sl_regs z hz
  iapply tn_66c hx0 hgp hsp hsl σ i (K + 1) T E b hσ (by omega) hT hiE hET hbE hbT
    (A := A.set K (BitVec.extractLsb' 0 8 (y 15))) (fun j h1 h2 => by rw [List.getElem?_set_ne (by omega : K ≠ 24 + j)]; exact hb j h1 h2) (y := z)
    ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
    (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19)
    (by subst hz; sl_simp; rw [h8]; exact nm_addiw K 1 (by omega))
    (by subst hz; sl_simp; exact h13) (by subst hz; sl_simp; exact h14) (by subst hz; sl_simp; exact h16)
    (by subst hz; sl_simp; exact h11) (by simp [hA]) hB ih $$ HC HΦ
  nm_pack

/-- The digit-scan loop from `40008658`, by induction on the distance to the `'e'`. -/
theorem tn_658 (σ T E : Nat) (b : Nat → Byte) (hσ : σ ≤ 1) (hT : T ≤ 30) (hET : E < T) (hbE : b E = 101#8)
    (hbT : b T = 0) :
    ∀ d i K {y g : Nat → BitVec 64} {A B : List Byte}, E = i + 1 + d → NS x y → FN f g →
    y 9 = x 2 - 192 → y 19 = x 2 - 192 + BitVec.ofNat 64 σ → σ + K ≤ i →
    (∀ j, i < j → j ≤ T → A[24 + j]? = some (b j)) → y 8 = BitVec.ofNat 64 K → y 13 = BitVec.ofNat 64 i →
    y 14 = x 2 - 256 + BitVec.ofNat 64 (24 + i) → y 16 = 46#64 → y 11 = 101#64 →
    A.length = 64 → B.length = 64 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x190#64, y, g⟩) {{ Φ }} := by
  intro d
  induction d with
  | zero =>
    intro i K y g A B hE hy hg h9 h19 hσK hb h8 h13 h14 h16 h11 hA hB
    exact tn_658s hx0 hgp hsp hsl σ i K T E b hσ hσK hT (by omega) hET hbE hbT hb hy hg h9 h19 h8 h13 h14
      h16 h11 hA hB fun _ _ _ _ _ _ _ _ _ _ h => absurd h (by omega)
  | succ d ih =>
    intro i K y g A B hE hy hg h9 h19 hσK hb h8 h13 h14 h16 h11 hA hB
    exact tn_658s hx0 hgp hsp hsl σ i K T E b hσ hσK hT (by omega) hET hbE hbT hb hy hg h9 h19 h8 h13 h14
      h16 h11 hA hB fun K' y g A hK' hy hg h9 h19 hb _ h8 h13 h14 h16 h11 hA =>
        ih (i + 1) K' (by omega) hy hg h9 h19 hK' hb h8 h13 h14 h16 h11 hA hB

set_option maxHeartbeats 8000000 in
/-- The digit scan's entry at `4000863c`, at `tmp[σ]` (after the sign). -/
theorem tn_63c {y g : Nat → BitVec 64} {A B : List Byte} (σ T E : Nat) (b : Nat → Byte) (hσ : σ ≤ 1)
    (hT : T ≤ 30) (hσE : σ ≤ E) (hET : E < T) (hbE : b E = 101#8) (hbT : b T = 0)
    (hb : ∀ j, σ < j → j ≤ T → A[24 + j]? = some (b j)) (hy : NS x y) (hg : FN f g)
    (h9 : y 9 = x 2 - 192) (h19 : y 19 = x 2 - 192 + BitVec.ofNat 64 σ)
    (h15 : y 15 = BitVec.setWidth 64 (b σ)) (h13 : y 13 = BitVec.ofNat 64 σ)
    (h10 : y 10 = BitVec.ofNat 64 (σ + 1)) (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x174#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  iintro #HC #HΦ H
  ihave #Hc := rtCtx_text $$ HC
  iterate 7 sl_step Hc
  sl_cases h1
  · sl_regs z hz
    iapply tn_714 hx0 hgp hsp hsl σ 0 (σ + 1) T hσ (by omega) (by omega) (by omega)
      (by rw [← hbT]; exact hb T (by omega) (Nat.le_refl T)) (y := z)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19) (by subst hz; sl_simp; rfl)
      (by subst hz; sl_simp; exact h10) hA hB $$ HC HΦ H
  · have hne : σ ≠ E := by
      rintro rfl; apply h1; rw [h15, hbE]; decide
    sl_regs z hz
    iapply tn_658 hx0 hgp hsp hsl σ T E b hσ hT hET hbE hbT (E - σ - 1) σ 0 (y := z) (by omega)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h19) (by omega) hb
      (by subst hz; sl_simp; rfl) (by subst hz; sl_simp; exact h13)
      (by subst hz; sl_simp; rw [hy2, h13]; bv_omega) (by subst hz; sl_simp) (by subst hz; sl_simp)
      hA hB $$ HC HΦ H

set_option maxHeartbeats 8000000 in
/-- The sign check at `40008620`: copy a leading `'-'` of the `%e` output to the buffer, then scan. -/
theorem tn_620 {y g : Nat → BitVec 64} {A B : List Byte} (T E : Nat) (b : Nat → Byte) (hT : T ≤ 30)
    (hET : E < T) (hbE : b E = 101#8) (hbT : b T = 0) (hb : ∀ j, j ≤ T → A[24 + j]? = some (b j))
    (hy : NS x y) (hg : FN f g) (hA : A.length = 64) (hB : B.length = 64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x158#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hgd : ∀ j, j ≤ T → A.getD (24 + j) 0 = b j := fun j hj => by
    simp [List.getD_eq_getElem?_getD, hb j hj]
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hd, HAw⟩ := bytesQ_read A (24 + 0) (x 2 - 256) (by omega) $$ HA
  sl_step Hc with Hd
  ihave HA := HAw $$ Hd
  rw [hgd 0 (by omega)]
  iterate 2 sl_step Hc
  sl_cases h1
  · have hE0 : E ≠ 0 := by
      rintro rfl; rw [hbE] at h1; exact absurd h1 (by decide)
    ihave ⟨Hd, HBw⟩ := bytesQ_write B 0 (x 2 - 192) (by omega) $$ HB
    sl_step Hc with Hd
    ihave HB := HBw $$ Hd
    sl_step Hc
    ihave ⟨Hd, HAw⟩ := bytesQ_read A (24 + 1) (x 2 - 256) (by omega) $$ HA
    sl_step Hc with Hd
    ihave HA := HAw $$ Hd
    rw [hgd 1 (by omega)]
    iterate 4 sl_step Hc
    sl_regs z hz
    iapply tn_63c hx0 hgp hsp hsl 1 T E b (by omega) hT (by omega) hET hbE hbT (fun j _ hj => hb j hj) (y := z)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; rw [hy2]; bv_omega) (by subst hz; sl_simp; rw [hy2]; bv_omega)
      (by subst hz; sl_simp; try rfl) (by subst hz; sl_simp; try rfl) (by subst hz; sl_simp; try rfl) hA
      (B := B.set 0 _) (by simp [hB]) $$ HC HΦ
    nm_pack
  · iterate 4 sl_step Hc
    sl_regs z hz
    iapply tn_63c hx0 hgp hsp hsl 0 T E b (by omega) hT (by omega) hET hbE hbT (fun j _ hj => hb j hj) (y := z)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy2⟩ hg
      (by subst hz; sl_simp; rw [hy2]; bv_omega) (by subst hz; sl_simp; rw [hy2]; bv_omega)
      (by subst hz; sl_simp; try rfl) (by subst hz; sl_simp; try rfl) (by subst hz; sl_simp; try rfl) hA hB $$ HC HΦ
    nm_pack


set_option maxHeartbeats 8000000 in
/-- After `snprintf(tmp, 40, "%.*e", p, d)` at `4000860c`: `strtod(tmp)`, compare, and either
retry with precision `p + 1` or go to the sign check. -/
theorem tn_60c {y g : Nat → BitVec 64} {A B : List Byte} (p : Nat) (hp : p ≤ 16) (dv : BitVec 64)
    (T E : Nat) (b : Nat → Byte) (hT : T ≤ 30) (hET : E < T) (hbE : b E = 101#8) (hbT : b T = 0)
    (hb : ∀ j, j ≤ T → A[24 + j]? = some (b j)) (hy : NS x y) (hg : FN f g)
    (h8 : y 8 = BitVec.ofNat 64 p) (h9 : y 9 = &"%sw"#64) (h18 : y 18 = 17#64) (hg8 : g 8 = dv)
    (hA : A.length = 64) (hB : B.length = 64)
    (ih : p + 1 ≤ 16 → ∀ {y g : Nat → BitVec 64} {A : List Byte}, NS x y → FN f g →
      y 8 = BitVec.ofNat 64 (p + 1) → y 9 = &"%sw"#64 → y 18 = 17#64 → g 8 = dv → A.length = 64 →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x12c#64, y, g⟩) {{ Φ }}) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x144#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  have hW := tsW_ge nj
  have hAT : A[24 + T]? = some 0 := hbT ▸ hb T (Nat.le_refl T)
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HSv, Hl, HW, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HSd := rtCtx_sdRo $$ HC
  rw [show tsW nj - 32 = tsW nj - 46 + 14 by omega]
  ihave ⟨Hl, Hs⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 368)
    (tsW nj - 46) 14 (by bv_omega)).1 $$ Hl
  ihave ⟨%os, Hos, HS, He, HAl, HH, Hbn, Hdg, ⟨Hsd, Hnum, Hden⟩⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗
    stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave ⟨%ds, %hds, Hsd⟩ := anyBytes_open _ _ $$ Hsd
  ihave ⟨Hstr, HkA⟩ := bytes_sub A (24 + 0) (T - 0 + 1) (by omega) $$ HA
  rw [nm_take_nul A 0 T (by omega) hAT]
  iterate 3 sl_step Hc
  sl_regs w hw
  have hw2 : w 2 = x 2 - 256 := by subst hw; sl_simp; exact hy2
  iapply strtod_spec (x := w) (f := g) (str := (A.drop (24 + 0)).take (T - 0)) (dq := .own 1) (ps := rwPerm)
    (Φ := Φ) (by subst hw; sl_simp; try exact hy0) (by subst hw; sl_simp; exact hy3) (by rw [hw2]; bv_omega)
    rfl hpm hds $$ Hc HSd [Hs] [Hstr He Hsd Hnum Hden]
  · rw [hw2]; iapply slots_mv (by bv_omega) $$ Hs
  · isplitl [Hstr]
    · iapply bytesQ_mv _ $$ Hstr; subst hw; sl_simp; rw [hy2]; try bv_omega
    isplitr
    · ileft; ipureintro; subst hw; sl_simp
    iframe
  iintro %x' %f' %⟨hcl, hfa⟩ Hs ⟨%ds', %hds', Hstr, -, He, Hsd, Hnum, Hden⟩
  have hpc : w 1 &&& 18446744073709551614#64 = &to_string+0x150#64 := by subst hw; sl_simp
  rw [hpc]; clear hpc
  have e9 : x' 9 = &"%sw"#64 := by rw [hcl 9 (by decide)]; subst hw; sl_simp; exact h9
  have e8 : x' 8 = BitVec.ofNat 64 p := by rw [hcl 8 (by decide)]; subst hw; sl_simp; exact h8
  have e18 : x' 18 = 17#64 := by rw [hcl 18 (by decide)]; subst hw; sl_simp; exact h18
  have e0 : x' 0 = 0 := by rw [hcl 0 (by decide)]; subst hw; sl_simp; try exact hy0
  have e2 : x' 2 = x 2 - 256 := by rw [hcl 2 (by decide)]; exact hw2
  have f8 : f' 8 = dv := (hfa 8 (by decide) (by decide) (by decide)).trans hg8
  have hfn : FN f f' := fun r h1 h2 h3 h4 => (hfa r h2 h3 h4).trans (hg r h1 h2 h3 h4)
  have hxw : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: callerSaved) :=
    Clobbers.trans (show Clobbers x w _ by subst hw; eclobu hy.1) (Clobbers.mono hcl (by simp [callerSaved]))
  ihave Hs := slots_mv (b := x 2 - 368) (by rw [hw2]; bv_omega) $$ Hs
  ihave Hstr := bytesQ_mv (b := x 2 - 256 + BitVec.ofNat 64 (24 + 0)) (by subst hw; sl_simp; rw [hy2]; try bv_omega) $$ Hstr
  rw [← nm_take_nul A 0 T (by omega) hAT]
  ihave HA := HkA $$ %_ %(by simp [hA]; omega) Hstr
  rw [nm_restore A (24 + 0) (T - 0 + 1)]
  ihave HR : iprop((sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1)) ∗
      slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - 32) ∗ rtWorld ∗ joinSt nj ∗ tsK x f nj Φ)
      $$ [HSv Hl Hs Hos HS He HAl HH Hbn Hdg Hsd Hnum Hden HR]
  · iframe HSv
    isplitl [Hl Hs]
    · ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 368)
        (tsW nj - 46) 14 (by bv_omega)).2 $$ [Hl Hs]
      · iframe
      rw [show tsW nj - 46 + 14 = tsW nj - 32 by omega]; iexact Hl
    isplitl [Hos HS He HAl HH Hbn Hdg Hsd Hnum Hden]
    · ihave Hsd : anyBytes sdDig 801 $$ [Hsd]
      · unfold anyBytes; iexists ds'; iframe; ipureintro; exact hds'
      unfold rtWorld; iexists os; iframe
      isplitl [Hsd]; · iexact Hsd
      isplitl [Hnum]; · iexact Hnum
      iexact Hden
    iframe
  iterate 2 sl_step Hc
  sl_cases h1
  · iterate 2 sl_step Hc
    sl_cases h2
    · sl_regs z hz
      iapply tn_620 hx0 hgp hsp hsl T E b hT hET hbE hbT hb (y := z)
        ⟨by subst hz; eclobu hxw, by subst hz; sl_simp; exact e2⟩ hfn hA hB $$ HC HΦ
      nm_pack
    · have hp1 : p + 1 ≤ 16 := by
        rw [e8, e18, nm_addiw p 1 (by omega)] at h2
        rcases Nat.lt_or_ge p 16 with h | h
        · omega
        · exact absurd (by rw [show p + 1 = 17 by omega]) h2
      sl_regs z hz
      iapply ih hp1 (y := z) ⟨by subst hz; eclobu hxw, by subst hz; sl_simp; exact e2⟩ hfn
        (by subst hz; sl_simp; rw [e8]; exact nm_addiw p 1 (by omega)) (by subst hz; sl_simp; exact e9)
        (by subst hz; sl_simp; exact e18) f8 hA $$ HC HΦ
      nm_pack
  · sl_regs z hz
    iapply tn_620 hx0 hgp hsp hsl T E b hT hET hbE hbT hb (y := z)
      ⟨by subst hz; eclobu hxw, by subst hz; sl_simp; exact e2⟩ hfn hA hB $$ HC HΦ
    nm_pack

set_option maxHeartbeats 8000000 in
/-- `400085f4`: `snprintf(tmp, 40, "%.*e", p, dv)`. -/
theorem tn_5f4 {y g : Nat → BitVec 64} {A B : List Byte} (p : Nat) (hp : p ≤ 16) (dv : BitVec 64)
    (hfin : dv >>> 52#6 &&& 2047#64 ≠ 2047#64) (hy : NS x y) (hg : FN f g)
    (h8 : y 8 = BitVec.ofNat 64 p) (h9 : y 9 = &"%sw"#64) (h18 : y 18 = 17#64) (hg8 : g 8 = dv)
    (hA : A.length = 64) (hB : B.length = 64)
    (ih : p + 1 ≤ 16 → ∀ {y g : Nat → BitVec 64} {A : List Byte}, NS x y → FN f g →
      y 8 = BitVec.ofNat 64 (p + 1) → y 9 = &"%sw"#64 → y 18 = 17#64 → g 8 = dv → A.length = 64 →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x12c#64, y, g⟩) {{ Φ }}) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x12c#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hW := tsW_ge nj
  iintro #HC #HΦ ⟨⟨HA, HB, HF⟩, HSv, Hl, HW, HR⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HFm := rtCtx_fmt $$ HC
  ihave #Hd := (rtCtx_ro.trans ((roImg_str 0xb54 [37, 46, 42, 101] (by decide +kernel) (by decide)).trans
    (show _ ⊢ bytesQ &"%.*e"#64 .discard pm ([37, 46, 42, 101] ++ [0]) from .rfl))) $$ HC
  rw [show tsW nj - 32 = tsW nj - 32 - 166 + 166 by omega]
  ihave ⟨Hl, Hs⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1584)
    (tsW nj - 32 - 166) 166 (by bv_omega)).1 $$ Hl
  ihave ⟨%os, Hos, HS, He, HAl, HH, Hbn, Hdg, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗
    stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave ⟨Hb, HkA⟩ := bytes_sub A 24 40 (by omega) $$ HA
  iterate 6 sl_step Hc
  sl_regs w hw
  have hw2 : w 2 = x 2 - 256 := by subst hw; sl_simp; exact hy2
  have hw10 : w 10 = x 2 - 256 + BitVec.ofNat 64 24 := by subst hw; sl_simp; rw [hy2]
  have hw12 : w 12 = &"%.*e"#64 := by subst hw; sl_simp; rw [h9]; rfl
  have hw11 : w 11 = 40#64 := by subst hw; sl_simp
  have hw13 : w 13 = BitVec.ofNat 64 p := by subst hw; sl_simp; exact h8
  have hw14 : w 14 = dv := by subst hw; sl_simp; exact hg8
  iapply snprintf_spec (x := w) (f := g) (os := os) (m := 30) (dqf := .discard) (pf := pm)
    (fs := [37, 46, 42, 101]) (ss := []) (by subst hw; sl_simp; try exact hy0) (by rw [hw2]; bv_omega) hpm
    (by decide) (by decide) pm hpm (fmt_prec_e _ (by simp [snArgs]) (by simp [snArgs]; rw [hw13]; simp; omega))
    (by rw [hw11]; decide) (by rw [hw11]; decide) (by rw [hw2]; bv_omega)
    (ws0 := (A.drop 24).take 40) (by rw [hw11]; simp [hA]) $$ Hc HFm [Hs] Hos [Hb] [] [] Hbn Hdg
  · rw [hw2]; iapply slots_mv (by bv_omega) $$ Hs
  · rw [hw10]; iexact Hb
  · rw [hw12]; iexact Hd
  · simp only [strsAt]; iempintro
  iintro %os' %x' %f' %out %ws %⟨hcl, hfa, hsf, hlen, hE, hso, -⟩ Hs Hos Hb - - Hbn Hdg
  obtain ⟨hwl, hpre, hw0⟩ := hso
  rw [hw11] at hwl hw0 hpre
  simp only [show (40#64 : BitVec 64).toNat = 40 from rfl] at hwl hw0 hpre
  rw [show min out.length (40 - 1) = out.length by omega] at hw0
  obtain ⟨E, hEl, hEe⟩ := nm_out_e (hE (EObA.here _ _ (by decide) (by
    rw [show (parseDir [46, 42, 101]).valSlot = 1 by decide]; simp [snArgs]; rw [hw14]; exact hfin)))
  have hpc : w 1 &&& 18446744073709551614#64 = &to_string+0x144#64 := by subst hw; sl_simp
  rw [hpc]; clear hpc
  have hfn : FN f f' := fun r h1 h2 h3 h4 => (hfa r h2).trans (hg r h1 h2 h3 h4)
  have hxw : Clobbers x x' (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: 22 :: callerSaved) :=
    Clobbers.trans (show Clobbers x w _ by subst hw; eclobu hy.1) (Clobbers.mono hcl (by simp [callerSaved]))
  have e9 : x' 9 = &"%sw"#64 := by rw [hcl 9 (by decide)]; subst hw; sl_simp; exact h9
  have e8 : x' 8 = BitVec.ofNat 64 p := by rw [hcl 8 (by decide)]; subst hw; sl_simp; exact h8
  have e18 : x' 18 = 17#64 := by rw [hcl 18 (by decide)]; subst hw; sl_simp; exact h18
  have e2 : x' 2 = x 2 - 256 := by rw [hcl 2 (by decide)]; exact hw2
  have f8 : f' 8 = dv := (hfa 8 (by decide)).trans hg8
  ihave Hs := slots_mv (b := x 2 - 1584) (by rw [hw2]; bv_omega) $$ Hs
  rw [hw10]
  ihave HA := HkA $$ %ws %hwl Hb
  ihave HR : iprop((sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1)) ∗
      slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj - 32) ∗ rtWorld ∗ joinSt nj ∗ tsK x f nj Φ)
      $$ [HSv Hl Hs Hos HS He HAl HH Hbn Hdg Hsd HR]
  · iframe HSv
    isplitl [Hl Hs]
    · ihave Hl := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * tsW nj)) (b := x 2 - 1584)
        (tsW nj - 32 - 166) 166 (by bv_omega)).2 $$ [Hl Hs]
      · iframe
      rw [show tsW nj - 32 - 166 + 166 = tsW nj - 32 by omega]; iexact Hl
    isplitl [Hos HS He HAl HH Hbn Hdg Hsd]
    · unfold rtWorld; iexists os'; iframe; iapply stdStreams_same hsf $$ HS
    iframe
  iapply tn_60c hx0 hgp hsp hsl p hp dv out.length E (fun j => ws.getD j 0) hlen hEl
    (by rw [hpre E hEl (by omega)]; exact hEe) hw0
    (fun j hj => nm_ws A ws hA hwl j (by omega)) (y := x') ⟨hxw, e2⟩ hfn e8 e9 e18 f8
    (by simp [hA, hwl]) hB ih $$ HC HΦ
  nm_pack

/-- The precision loop from `&to_string+0x12c`. -/
theorem tn_loop (dv : BitVec 64) (hfin : dv >>> 52#6 &&& 2047#64 ≠ 2047#64) {B : List Byte}
    (hB : B.length = 64) : ∀ d p {y g : Nat → BitVec 64} {A : List Byte}, p + d = 16 → NS x y → FN f g →
      y 8 = BitVec.ofNat 64 p → y 9 = &"%sw"#64 → y 18 = 17#64 → g 8 = dv → A.length = 64 →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ nmM x f nj Φ A B -∗ WP (AExpr.run ⟨&to_string+0x12c#64, y, g⟩) {{ Φ }} := by
  intro d
  induction d with
  | zero =>
    intro p y g A hp hy hg h8 h9 h18 hg8 hA
    exact tn_5f4 hx0 hgp hsp hsl p (by omega) dv hfin hy hg h8 h9 h18 hg8 hA hB fun h => absurd h (by omega)
  | succ d ih =>
    intro p y g A hp hy hg h8 h9 h18 hg8 hA
    exact tn_5f4 hx0 hgp hsp hsl p (by omega) dv hfin hy hg h8 h9 h18 hg8 hA hB
      fun _ _ _ _ hy hg h8 h9 h18 hg8 hA => ih (p + 1) (by omega) hy hg h8 h9 h18 hg8 hA

omit hx0 hgp hsp hsl in
theorem nm_fin (v : BitVec 64) (h : ¬ (v &&& 9218868437227405312#64 = 9218868437227405312#64)) :
    v >>> 52#6 &&& 2047#64 ≠ 2047#64 := by
  intro h'; apply h; bv_decide

set_option maxHeartbeats 8000000 in
/-- The number path's entry at `&to_string+0xfc` (a finite double `a0`): save `s3`–`s6` and `fs0`, then
format. -/
theorem tn_5c4 {y g : Nat → BitVec 64} (hy : TS x y) (hg : FAgS f g)
    (hfin : ¬ (y 10 &&& 9218868437227405312#64 = 9218868437227405312#64)) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsM x f nj Φ -∗ WP (AExpr.run ⟨&to_string+0xfc#64, y, g⟩) {{ Φ }} := by
  have hy2 := hy.2
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hW := tsW_ge nj
  have hg8 : g 8 = f 8 := hg 8 (by decide) (by decide) (by decide)
  iintro #HC #HΦ ⟨⟨Hs, HSv⟩, Hl, HW, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨HA, H⟩ := (slots_split (a := x 2 - 256) (b := x 2 - 192) 8 20 (by bv_omega)).1 $$ Hs
  ihave ⟨HB, H⟩ := (slots_split (a := x 2 - 192) (b := x 2 - 128) 8 12 (by bv_omega)).1 $$ H
  ihave ⟨Hw, H⟩ := slots_succ.1 $$ H
  ihave ⟨⟨%w1, H1⟩, H⟩ := slots_succ.1 $$ H
  ihave ⟨H6, H⟩ := (slots_split (a := x 2 - 128 + 8 + 8) (b := x 2 - 64) 6 4 (by bv_omega)).1 $$ H
  ihave ⟨⟨%w22, H22⟩, H⟩ := slots_succ.1 $$ H
  ihave ⟨⟨%w21, H21⟩, H⟩ := slots_succ.1 $$ H
  ihave ⟨⟨%w20, H20⟩, H⟩ := slots_succ.1 $$ H
  ihave ⟨⟨%w19, H19⟩, -⟩ := slots_succ.1 $$ H
  ihave H1 := ptsN_mv (b := y 2 + 136) (by rw [hy2]; bv_omega) $$ H1
  ihave H19 := ptsN_mv (b := y 2 + 216) (by rw [hy2]; bv_omega) $$ H19
  ihave H20 := ptsN_mv (b := y 2 + 208) (by rw [hy2]; bv_omega) $$ H20
  ihave H21 := ptsN_mv (b := y 2 + 200) (by rw [hy2]; bv_omega) $$ H21
  ihave H22 := ptsN_mv (b := y 2 + 192) (by rw [hy2]; bv_omega) $$ H22
  ihave H6 := slots_mv (b := x 2 - 112) (by bv_omega) $$ H6
  ihave HA := slots_any 8 _ $$ HA
  ihave HB := slots_any 8 _ $$ HB
  ihave ⟨%A, %hA, HA⟩ := anyBytes_open _ _ $$ HA
  ihave ⟨%B, %hB, HB⟩ := anyBytes_open _ _ $$ HB
  sl_step Hc with H1
  sl_step Hc with H19
  sl_step Hc
  sl_step Hc with H20
  sl_step Hc with H21
  sl_step Hc with H22
  iterate 4 sl_step Hc
  sl_regs z hz
  have hz2 : z 2 = x 2 - 256 := by subst hz; sl_simp; exact hy2
  have hyx : ∀ j, 19 ≤ j → j ≤ 22 → y j = x j := fun j h1 h2 => hy.1 j (by simp [callerSaved]; omega)
  iapply tn_loop hx0 hgp hsp hsl (y 10) (nm_fin _ hfin) hB 16 0 (y := z) (g := updF g 8 (y 10)) (A := A) rfl
    ⟨by subst hz; eclobu (Clobbers.mono hy.1 (by simp [callerSaved])), hz2⟩ (fun r h1 h2 h3 h4 => by simp [updF, h1]; exact hg r h2 h3 h4)
    (by subst hz; sl_simp; rfl) (by subst hz; sl_simp) (by subst hz; sl_simp) (by simp [updF]) hA $$ HC HΦ
  isplitl [HA HB Hw H1 H6 H19 H20 H21 H22]
  · isplitl [HA]; · iexact HA
    isplitl [HB]; · iexact HB
    isplitl [Hw]; · iexact Hw
    isplitl [H1]; · rw [← hg8]; iapply ptsN_mv (by rw [hy2]; bv_omega) $$ H1
    isplitl [H6]; · iexact H6
    isplitl [H22]; · rw [← hyx 22 (by omega) (by omega)]; iapply ptsN_mv (by rw [hy2]; bv_omega) $$ H22
    isplitl [H21]; · rw [← hyx 21 (by omega) (by omega)]; iapply ptsN_mv (by rw [hy2]; bv_omega) $$ H21
    isplitl [H20]; · rw [← hyx 20 (by omega) (by omega)]; iapply ptsN_mv (by rw [hy2]; bv_omega) $$ H20
    rw [← hyx 19 (by omega) (by omega)]; iapply ptsN_mv (by rw [hy2]; bv_omega) $$ H19
  iframe

end nm
end JuicySteak.Sep
