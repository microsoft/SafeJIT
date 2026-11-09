/-
`rt_set_elem` (`40009c44`): `a[i] = v`.
-/
import JuicySteak.Sep.GetElem

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- `rt_set_elem`'s stack: its 6-word frame above `to_number`'s. -/
def seW (nj : Nat) : Nat := tnW nj + 6

/-- The continuation of `rt_set_elem`: it returns the stored value. -/
abbrev seK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ x' 10 = x 12⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (seW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- The state inside `rt_set_elem`'s full frame (without the heap). -/
abbrev seM (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(word8 (x 2 - 48) ∗ sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗
    sv (x 2 - 16) (x 8) ∗ sv (x 2 - 8) (x 1) ∗ slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (tnW nj) ∗
    joinSt nj ∗ seK x f nj Φ)

/-- Registers inside `rt_set_elem`'s frame: `s3` holds the value. -/
def SE (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) ∧ y 2 = x 2 - 48 ∧ y 19 = x 12

theorem se_open (x : Nat → BitVec 64) (nj : Nat) (hsl : 8 * seW nj ≤ (x 2).toNat) :
    slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (seW nj) ⊢
      (word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗
        word8 (x 2 - 8)) ∗ slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (tnW nj) := by
  have e := slots_split (a := x 2 - BitVec.ofNat 64 (8 * seW nj)) (tnW nj) 6 (b := x 2 - 48)
    (by unfold seW at hsl ⊢; bv_omega)
  rw [show tnW nj + 6 = seW nj from rfl] at e
  iintro Hl
  ihave ⟨Hl, Hs⟩ := e.1 $$ Hl
  iframe Hl
  ihave ⟨H0, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ Hs
  iframe H0
  isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  iexists _; iapply ptsN_mv (by bv_omega) $$ H5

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
/-- `"RangeError: unsupported array index"` -/
def seIdxMsg : List Byte := sb "RangeError: unsupported array index"
/-- `"RangeError: array index too large"` -/
def seBigMsg : List Byte := sb "RangeError: array index too large"

omit G HG in
theorem seErr_img : (postText.drop 3164).take ((seErrPre ++ [37, 115]).length + 1) = seErrPre ++ [37, 115] ++ [0] := by
  decide +kernel
omit G HG in
theorem seIdx_img : (postText.drop 3204).take (seIdxMsg.length + 1) = seIdxMsg ++ [0] := by
  decide +kernel
omit G HG in
theorem seBig_img : (postText.drop 3244).take (seBigMsg.length + 1) = seBigMsg ++ [0] := by
  decide +kernel

omit G in
theorem seErr_fmt (a : Addr) (args : List (BitVec 64)) (s : List Byte) {dq : DFrac} {pm : Perm}
    (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s) :
    FmtS (seErrPre ++ [37, 115]) (a :: args) [⟨a, dq, pm, s⟩] (seErrPre.length + (s.length + 0)) := by
  have hp : parseDir [115#8] =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := [] } := by rfl
  refine FmtS.lits _ (by decide +kernel) ?_
  refine (show [(⟨a, dq, pm, s⟩ : StrR)] = [⟨a, dq, pm, s⟩] ++ [] from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hp, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  · simp only [hp, Dir.hasArg, Dir.isInt, Dir.nargs]
    exact FmtS.nil _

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
set_option maxHeartbeats 2000000 in
/-- The `undefined`-fill loop of `rt_set_elem` (`40009ddc`). -/
theorem se_fill_loop (f : Nat → BitVec 64) (Φ : Byte → IP) :
    ∀ (k : Nat) (x : Nat → BitVec 64), 0 < k → 8 * k < 2 ^ 64 → x 0 = 0 → (x 15).toNat % 8 = 0 →
    x 14 = x 15 + BitVec.ofNat 64 (8 * k) → x 13 = undefV →
    ⊢ textCode -∗ anyBytes (x 15) (8 * k) -∗
      (bytesAt (x 15) rwPerm (wordsBytes (List.replicate k undefV)) -∗
        WP (AExpr.run ⟨&rt_set_elem+0x1a4#64, updX x 15 (x 14), f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_set_elem+0x198#64, x, f⟩) {{ Φ }}
  | 0, _, hk, _, _, _, _, _ => absurd hk (by decide)
  | 1, x, _, hlen, hx0, hal, h14, h13 => by
    iintro #Hc Hb K
    ihave ⟨⟨%w, H0⟩, -⟩ := anyBytes_succ8 0 $$ Hb
    sl_step Hc with H0
    sl_step Hc
    sl_step Hc
    rw [h13]
    rw [if_neg (by simp only [Decidable.not_not, h14])]
    have : (updX x 15 (x 15 + 8#64)) = updX x 15 (x 14) := by rw [h14]
    rw [this]
    iapply K
    iapply words_step 0
    iframe H0
    simp only [wordsBytes, List.replicate, List.flatMap_nil, bytesQ_nil]; iempintro
  | k + 2, x, _, hlen, hx0, hal, h14, h13 => by
    iintro #Hc Hb K
    ihave ⟨⟨%w, H0⟩, Hb⟩ := anyBytes_succ8 (k + 1) $$ Hb
    sl_step Hc with H0
    sl_step Hc
    sl_step Hc
    rw [h13]
    rw [if_pos (by rw [h14]; bv_omega)]
    have IH := se_fill_loop f Φ (k + 1) (updX x 15 (x 15 + 8#64)) (by omega) (by omega)
      (by simpa using hx0) (by simp; bv_omega) (by simp [h14]; bv_omega) (by simpa using h13)
    simp (disch := decide) only [updX_same, updX_ne] at IH
    iapply IH $$ Hc Hb
    iintro Hb
    rw [show updX (updX x 15 (x 15 + 8#64)) 15 (x 14) = updX x 15 (x 14) by
      funext j; simp only [updX]; split <;> rfl]
    iapply K
    iapply words_step (k + 1) $$ [H0 Hb]
    iframe

omit HG in
set_option maxHeartbeats 2000000 in
/-- The capacity-doubling loop of `rt_set_elem` (`40009d78`). -/
theorem se_dbl (g : Nat → BitVec 64) (Φ : Byte → IP) (i : Nat) (hi : i < 2 ^ 27) :
    ∀ (n c : Nat) (y : Nat → BitVec 64), i + 1 - c ≤ n → 0 < c → c ≤ i → y 0 = 0 →
    y 18 = BitVec.ofNat 64 c → y 9 = BitVec.ofNat 64 i →
    ⊢ textCode -∗ (∀ c', ⌜i < c' ∧ c' ≤ 2 * i⌝ -∗
        WP (AExpr.run ⟨&rt_set_elem+0x13c#64, updX y 18 (BitVec.ofNat 64 c'), g⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_set_elem+0x134#64, y, g⟩) {{ Φ }}
  | 0, c, y, hn, hc, hci, _, _, _ => absurd hn (by omega)
  | n + 1, c, y, hn, hc, hci, hy0, h18, h9 => by
    iintro #Hc K
    sl_step Hc
    have e : ∀ v : BitVec 64, v < 0x8000000#64 →
        BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v <<< 1#5) = v + v := by intro v; bv_decide
    rw [h18, e _ (by bv_omega), show BitVec.ofNat 64 c + BitVec.ofNat 64 c = BitVec.ofNat 64 (2 * c) by
      apply BitVec.eq_of_toNat_eq; simp; omega]
    sl_step Hc
    sl_cases hb
    · have IH := se_dbl g Φ i hi n (2 * c) (updX y 18 (BitVec.ofNat 64 (2 * c))) (by omega) (by omega)
        (by (try simp only [h9] at hb); bv_omega) (by simpa using hy0) (by simp) (by simpa using h9)
      iapply IH $$ Hc
      iintro %c' %hc'
      rw [show updX (updX y 18 (BitVec.ofNat 64 (2 * c))) 18 (BitVec.ofNat 64 c') =
        updX y 18 (BitVec.ofNat 64 c') by funext j; simp only [updX]; split <;> rfl]
      iapply K $$ %c' %hc'
    · iapply K $$ %(2 * c) %⟨by (try simp only [h9] at hb); bv_omega, by omega⟩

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

theorem valOks_ext (vs : List (BitVec 64)) (k : Nat) (w : BitVec 64) :
    ([∗list] v ∈ vs, valOk v) ∗ □ valOk w ⊢ [∗list] v ∈ vs ++ List.replicate k undefV ++ [w], valOk v := by
  iintro ⟨Hvs, #Hw⟩
  iapply BigSepL.bigSepL_snoc.2
  isplitl [Hvs]
  · iapply BigSepL.bigSepL_append.2
    iframe Hvs
    iapply valOks_undef k
  iexact Hw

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

/-- Reassemble an array after appending `undefined`s up to index `i` and storing `w` there. -/
theorem arr_ext_body {a d : Addr} {vs : List (BitVec 64)} {cap : Nat} {rest : List Byte} {i : Nat} {w : BitVec 64}
    (hli : vs.length ≤ i) (hic : i < cap) (hcap : cap < 2 ^ 28) (hr : (wordsBytes vs ++ rest).length = 8 * cap)
    (hdm : d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64) :
    ptsN (a + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (i + 1)) ∗
      ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ anyBytes (a + 12#64) 4 ∗
      ptsN (a + 16#64) (.own 1) rwPerm 8 d ∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * cap)) ∗
      anyBytes (d - 8) 8 ∗ bytesAt d rwPerm (wordsBytes vs) ∗
      bytesAt (d + BitVec.ofNat 64 (8 * vs.length)) rwPerm (wordsBytes (List.replicate (i - vs.length) undefV)) ∗
      ptsN (d + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w ∗
      bytesAt (d + BitVec.ofNat 64 (8 * i) + 8#64) rwPerm (rest.drop (8 * (i - vs.length) + 8)) ∗
      ([∗list] v ∈ vs, valOk v) ∗ □ valOk w ⊢ arrBody a := by
  have hlen : (vs ++ List.replicate (i - vs.length) undefV ++ [w]).length = i + 1 := by simp; omega
  simp only [List.length_append, wordsBytes_length] at hr
  iintro ⟨Hal, Hacap, Hpad, Hd, Hdh, Hdp, Hb1, Hb2, Hs, Hb4, Hvs, #Hw⟩
  unfold arrBody arrRaw
  iexists vs ++ List.replicate (i - vs.length) undefV ++ [w]
  isplitl [Hal Hacap Hpad Hd Hdh Hdp Hb1 Hb2 Hs Hb4]
  · iexists cap, d, rest.drop (8 * (i - vs.length) + 8)
    rw [hlen]
    isplitr; · ipureintro; omega
    iframe Hal Hacap Hpad Hd
    unfold mblock
    isplitr
    · ipureintro; refine ⟨hdm.1, hdm.2.1, hdm.2.2, ?_⟩
      simp only [List.length_append, wordsBytes_length, List.length_drop, hlen]; omega
    iframe Hdh Hdp
    iapply arr_ext_close vs _ d (i - vs.length) w
    rw [show vs.length + (i - vs.length) = i by omega]
    iframe
  iapply (valOks_ext vs (i - vs.length) w)
  isplitl [Hvs]; · iexact Hvs
  iexact Hw

theorem se_bv15 (d u : BitVec 64) (h : u < 4294967296#64) :
    d + u <<< 32#6 >>> 32#6 <<< 3#6 = d + 8#64 * u := by bv_decide

theorem se_bv14 (d u v : BitVec 64) (hu : u < v) (hv : v ≤ 99999999#64) :
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
        (BitVec.extractLsb' 0 32 (v + 18446744073709551615#64))) - BitVec.extractLsb' 0 32 u) <<< 32#6 >>> 32#6 +
      u <<< 32#6 >>> 32#6) <<< 3#6 + (d + 8#64) = d + 8#64 * v := by bv_decide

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

set_option maxHeartbeats 8000000 in
/-- `40009d2c`: store `s3` into slot `s1` of the data `a0`, and return. -/
theorem se_store {y g : Nat → BitVec 64} {i : Nat} {w : BitVec 64} (hy : SE x y) (hg : FKeep f g)
    (hi : y 9 <<< 32#6 >>> 29#6 = BitVec.ofNat 64 (8 * i)) (ha : (y 10).toNat % 8 = 0) :
    ⊢ textCode -∗ ptsN (y 10 + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗
      (ptsN (y 10 + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 (x 12) -∗ rtWorld) -∗ seM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_set_elem+0xe8#64, y, g⟩) {{ Φ }} := by
  iintro #Hc Hv Hcl ⟨H0, H1, H2, H3, H4, H5, Hl, HJ, K⟩
  obtain ⟨hyA, hy2, hy19⟩ := hy
  sl_step Hc
  sl_step Hc with H4
  sl_step Hc with H5
  sl_step Hc
  sl_step Hc
  rw [hi]
  have hal : (y 10 + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  sl_step Hc with Hv
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc
  ihave HW := Hcl $$ [Hv]
  · rw [hy19]; iexact Hv
  sl_regs z hz
  iapply K $$ %z %g [] [H0 H1 H2 H3 H4 H5 Hl] HW HJ
  · ipureintro; refine ⟨by subst hz; restore_clob hyA, hg, by subst hz; sl_simp; exact hy19⟩
  iapply se_close x nj hsl
  iframe Hl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  iexists _; iexact H5

/-- Split off `js_error`'s stack from below the frame. -/
theorem se_jsl : slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (tnW nj) ⊢ slots (x 2 - 48 - 1360) 170 := by
  have := tsW_ge nj
  iintro Hl
  ihave ⟨-, Hl⟩ := (slots_split_top 170 (by unfold tnW tsW; omega) (k := tnW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * seW nj)) (b := x 2 - 48 - 1360)
    (by unfold seW tnW tsW at hsl ⊢; bv_omega)).1 $$ Hl
  iexact Hl

set_option maxHeartbeats 8000000 in
/-- `40009d0c`/`40009e24`: a `RangeError` with a constant message. Never returns. -/
theorem se_cst {y g : Nat → BitVec 64} {pc : Addr} (hy : SE x y) (hpc : pc = &rt_set_elem+0xc8#64 ∨ pc = &rt_set_elem+0x1e0#64) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (tnW nj) -∗ rtWorld -∗
      WP (AExpr.run ⟨pc, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ Hl HW
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨hyA, hy2, -⟩ := hy
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hyA 3 (by decide)).trans hgp
  have := tsW_ge nj
  ihave Hl := se_jsl hx0 hgp hsp hsl $$ Hl
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  rcases hpc with rfl | rfl
  · ihave HM := roImg_str (pm := pm) 3204 _ seIdx_img (by decide) $$ HI
    iterate 3 sl_step Hc
    sl_regs v hv
    iapply js_error_lit (x := v) (fs := seIdxMsg) (by subst hv; sl_simp; try exact hy0)
      (by subst hv; sl_simp; exact hy3) (by subst hv; sl_simp; rw [hy2]; bv_omega)
      (by subst hv; sl_simp; rw [hy2]; unfold seW tnW tsW at hsl; bv_omega) hpm hpm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      $$ Hc HF HR [Hl] Hos HS [HM] Hbn Hd HΦ
    · subst hv; sl_simp; rw [hy2]; iexact Hl
    · subst hv; sl_simp; iexact HM
  · ihave HM := roImg_str (pm := pm) 3244 _ seBig_img (by decide) $$ HI
    iterate 3 sl_step Hc
    sl_regs v hv
    iapply js_error_lit (x := v) (fs := seBigMsg) (by subst hv; sl_simp; try exact hy0)
      (by subst hv; sl_simp; exact hy3) (by subst hv; sl_simp; rw [hy2]; bv_omega)
      (by subst hv; sl_simp; rw [hy2]; unfold seW tnW tsW at hsl; bv_omega) hpm hpm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      $$ Hc HF HR [Hl] Hos HS [HM] Hbn Hd HΦ
    · subst hv; sl_simp; rw [hy2]; iexact Hl
    · subst hv; sl_simp; iexact HM

set_option maxHeartbeats 8000000 in
/-- `40009e04`: `null[i] = v` or `undefined[i] = v`: a `TypeError`. Never returns. -/
theorem se_tyErr {y g : Nat → BitVec 64} (hy : SE x y) (h10 : y 10 = x 10) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ word8 (x 2 - 32) -∗ word8 (x 2 - 24) -∗ word8 (x 2 - 16) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (tnW nj) -∗ rtWorld -∗
      WP (AExpr.run ⟨&rt_set_elem+0x1c0#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hv ⟨%w2, H2⟩ ⟨%w3, H3⟩ ⟨%w4, H4⟩ Hl HW
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨hyA, hy2, -⟩ := hy
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hyA 3 (by decide)).trans hgp
  have := tsW_ge nj
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by subst hw; sl_simp; try exact hy0
  iapply type_name_spec (x := w) hw0 $$ HC []
  · rw [show w 10 = x 10 by subst hw; sl_simp; exact h10]; iexact Hv
  iintro %x2 %hc2 #HT
  sl_ret hw
  have h0 : x2 0 = 0 := by rw [hc2 0 (by decide)]; exact hw0
  have h2 : x2 2 = x 2 - 48 := by rw [hc2 2 (by decide)]; subst hw; sl_simp; exact hy2
  have h3 : x2 3 = gpAddr := by rw [hc2 3 (by decide)]; subst hw; sl_simp; exact hy3
  ihave ⟨%s, %⟨ha, -, hsl'⟩, %h0s, HT⟩ := (show tyName pm (x2 10) ⊢ iprop(∃ s, ⌜x2 10 ≠ 0 ∧ 37 ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜0 ∉ s⌝ ∗ bytesQ (x2 10) .discard pm (s ++ [0])) from .rfl) $$ HT
  iterate 4 sl_step Hc
  sl_regs v hv
  ihave Hl := se_jsl hx0 hgp hsp hsl $$ Hl
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
  ihave HM := roImg_str (pm := pm) 3164 _ seErr_img (by decide) $$ HI
  iapply js_error_spec (x := v) (ss := [⟨x2 10, .discard, pm, s⟩]) (fs := seErrPre ++ [37, 115])
    (by subst hv; sl_simp; try exact h0) (by subst hv; sl_simp; exact h3)
    (by subst hv; sl_simp; rw [h2]; bv_omega)
    (by subst hv; sl_simp; rw [h2]; unfold seW tnW tsW at hsl; bv_omega) hpm hpm
    (by decide +kernel) (by decide +kernel)
    ⟨_, by subst hv; sl_simp; exact seErr_fmt _ _ s ha hpm h0s, by simp only [seErrPre, sb]; simp; omega⟩
    $$ Hc HF HR [Hl] Hos HS [HM] [HT] Hbn Hd HΦ
  · subst hv; sl_simp; rw [h2]; iexact Hl
  · subst hv; sl_simp; iexact HM
  · simp only [strsAt]; isplitl; · iexact HT
    iempintro

set_option maxHeartbeats 16000000 in
/-- `40009de8`: set `len` to `s1 + 1`, then store. -/
theorem se_tail {y g : Nat → BitVec 64} {a d : Addr} {vs : List (BitVec 64)} {cap : Nat} {rest : List Byte}
    {i : Nat} {lw : BitVec 32} (hy : SE x y) (hg : FKeep f g) (h8 : y 8 = a) (h9 : y 9 = BitVec.ofNat 64 i)
    (h10 : y 10 = d) (hli : vs.length ≤ i) (hic : i < cap) (hi : i ≤ 99999999) (hcap : cap < 2 ^ 28)
    (hr : (wordsBytes vs ++ rest).length = 8 * cap)
    (hdm : d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64)
    (ha : a.toNat % 16 = 0 ∧ 16 ≤ a.toNat ∧ a.toNat < 2 ^ 38) :
    ⊢ textCode -∗ □ valOk (x 12) -∗ ptsN (a + 4#64) (.own 1) rwPerm 4 lw -∗
      ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ anyBytes (a + 12#64) 4 -∗
      ptsN (a + 16#64) (.own 1) rwPerm 8 d -∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * cap)) -∗
      anyBytes (d - 8) 8 -∗ bytesAt d rwPerm (wordsBytes vs) -∗
      bytesAt (d + BitVec.ofNat 64 (8 * vs.length)) rwPerm (wordsBytes (List.replicate (i - vs.length) undefV)) -∗
      word8 (d + BitVec.ofNat 64 (8 * i)) -∗
      bytesAt (d + BitVec.ofNat 64 (8 * i) + 8#64) rwPerm (rest.drop (8 * (i - vs.length) + 8)) -∗
      ([∗list] v ∈ vs, valOk v) -∗ (arrBody a -∗ rtWorld) -∗ seM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_set_elem+0x1a4#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #Hw Hal Hacap Hpad Hd Hdh Hdp Hb1 Hb2 ⟨%w0, Hs⟩ Hb4 Hvs Hcl HM
  have hal4 : (y 8 + 4#64).toNat % 4 = 0 := by rw [h8]; bv_omega
  sl_step Hc
  rw [← h8] at *
  sl_step Hc with Hal
  have e1 : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (y 9 + 1#64))) =
      BitVec.ofNat 32 (i + 1) := by
    have e : ∀ v : BitVec 64, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v)) =
      BitVec.extractLsb' 0 32 v := by intro v; bv_decide
    rw [e, h9]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  rw [e1]
  sl_step Hc
  sl_regs z hz
  have hz9 : z 9 = BitVec.ofNat 64 i := by subst hz; sl_simp; try exact h9
  iapply se_store hx0 hgp hsp hsl (y := z) (i := i) (w := w0)
    ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2.1, by subst hz; sl_simp; exact hy.2.2⟩ hg
    (by rw [hz9]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega)
    (by subst hz; sl_simp; rw [h10]; omega) $$ Hc [Hs] [Hcl Hal Hacap Hpad Hd Hdh Hdp Hb1 Hb2 Hb4 Hvs] HM
  · subst hz; sl_simp; rw [h10]; iexact Hs
  iintro Hs
  iapply Hcl
  iapply arr_ext_body hli hic hcap hr hdm
  iframe Hal Hacap Hpad Hd Hdh Hdp Hb1 Hb2
  isplitl [Hs]; · subst hz; sl_simp; rw [h10]; iexact Hs
  iframe Hb4 Hvs
  iexact Hw

set_option maxHeartbeats 16000000 in
/-- `40009d9c`: fill the elements from `len` up to the index `s1` with `undefined`, then `se_tail`. -/
theorem se_fill {y g : Nat → BitVec 64} {a d : Addr} {vs : List (BitVec 64)} {cap : Nat} {rest : List Byte}
    {i : Nat} (hy : SE x y) (hg : FKeep f g) (h8 : y 8 = a) (h9 : y 9 = BitVec.ofNat 64 i)
    (h10 : y 10 = d) (h15 : y 15 = BitVec.ofNat 64 vs.length) (hli : vs.length ≤ i) (hic : i < cap)
    (hi : i ≤ 99999999) (hcap : cap < 2 ^ 28)
    (hr : (wordsBytes vs ++ rest).length = 8 * cap)
    (hdm : d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64)
    (ha : a.toNat % 16 = 0 ∧ 16 ≤ a.toNat ∧ a.toNat < 2 ^ 38) :
    ⊢ textCode -∗ □ valOk (x 12) -∗ ptsN (a + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) -∗
      ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ anyBytes (a + 12#64) 4 -∗
      ptsN (a + 16#64) (.own 1) rwPerm 8 d -∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * cap)) -∗
      anyBytes (d - 8) 8 -∗ bytesAt d rwPerm (wordsBytes vs ++ rest) -∗
      ([∗list] v ∈ vs, valOk v) -∗ (arrBody a -∗ rtWorld) -∗ seM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_set_elem+0x158#64, y, g⟩) {{ Φ }} := by
  iintro #Hc #Hw Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs Hcl HM
  have hr' := hr
  simp only [List.length_append, wordsBytes_length] at hr'
  ihave ⟨Hb1, Hany, Hs, Hb4⟩ := arr_ext_open vs rest d i hli (by omega) $$ Hdb
  sl_step Hc
  sl_cases hb
  · have hil : i = vs.length := by rw [h15, h9] at hb; bv_omega
    iapply se_tail hx0 hgp hsp hsl hy hg h8 h9 h10 hli hic hi hcap hr hdm ha
      $$ Hc Hw Hal Hacap Hpad Hd Hdh Hdp Hb1 [] Hs Hb4 Hvs Hcl HM
    rw [← hil, Nat.sub_self]; simp only [List.replicate, wordsBytes, List.flatMap_nil, bytesQ_nil]; iempintro
  have hlt : vs.length < i := by rw [h15, h9] at hb; bv_omega
  iterate 15 sl_step Hc
  sl_regs z hz
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hzS : SE x z := ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; try exact hy.2.1,
    by subst hz; sl_simp; try exact hy.2.2⟩
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz8 : z 8 = a := by subst hz; sl_simp; try exact h8
  have hz9 : z 9 = BitVec.ofNat 64 i := by subst hz; sl_simp; try exact h9
  have hz10 : z 10 = d := by subst hz; sl_simp; try exact h10
  have hz13 : z 13 = undefV := by subst hz; sl_simp; (try rw [hy0]); decide
  have hu : BitVec.ofNat 64 vs.length < BitVec.ofNat 64 i := by bv_omega
  have hv : BitVec.ofNat 64 i ≤ 99999999#64 := by bv_omega
  have hz15 : z 15 = d + BitVec.ofNat 64 (8 * vs.length) := by
    subst hz; sl_simp; rw [h15, h10, show BitVec.ofNat 64 (8 * vs.length) = 8#64 * BitVec.ofNat 64 vs.length by
      apply BitVec.eq_of_toNat_eq; simp <;> omega]
    exact se_bv15 _ _ (by bv_omega)
  have hz14 : z 14 = d + 8#64 * BitVec.ofNat 64 i := by
    subst hz; sl_simp; rw [h15, h10, h9]; exact se_bv14 _ _ _ hu hv
  iapply se_fill_loop g Φ (i - vs.length) z (by omega) (by omega) hz0 (by rw [hz15]; bv_omega)
    (by rw [hz14, hz15]; bv_omega) hz13 $$ Hc [Hany]
  · rw [hz15]; iexact Hany
  iintro Hb2
  sl_regs w hw
  iapply se_tail hx0 hgp hsp hsl (y := w) ⟨by subst hw; eclobu hzS.1, by subst hw; sl_simp; exact hzS.2.1,
      by subst hw; sl_simp; exact hzS.2.2⟩ hg (by subst hw; sl_simp; exact hz8) (by subst hw; sl_simp; exact hz9)
    (by subst hw; sl_simp; exact hz10) hli hic hi hcap hr hdm ha
    $$ Hc Hw Hal Hacap Hpad Hd Hdh Hdp Hb1 [Hb2] Hs Hb4 Hvs Hcl HM
  rw [hz15]; iexact Hb2

set_option maxHeartbeats 16000000 in
/-- `40009d78`: grow the data block past the index `s1` (doubling `cap`) with `realloc`, then fill. -/
theorem se_grow {y g : Nat → BitVec 64} {a d : Addr} {vs : List (BitVec 64)} {cap : Nat} {rest : List Byte}
    {i : Nat} {os : OS} (hy : SE x y) (hg : FKeep f g) (h8 : y 8 = a) (h9 : y 9 = BitVec.ofNat 64 i)
    (h10 : y 10 = d) (h18 : y 18 = BitVec.ofNat 64 cap) (hli : vs.length ≤ i) (hci : cap ≤ i) (hc0 : 0 < cap)
    (hi : i ≤ 99999999) (hr : (wordsBytes vs ++ rest).length = 8 * cap)
    (hdm : d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64)
    (ha : a.toNat % 16 = 0 ∧ 16 ≤ a.toNat ∧ a.toNat < 2 ^ 38) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 12) -∗ ptsN (a + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) -∗
      ptsN (a + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ anyBytes (a + 12#64) 4 -∗
      ptsN (a + 16#64) (.own 1) rwPerm 8 d -∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * cap)) -∗
      anyBytes (d - 8) 8 -∗ bytesAt d rwPerm (wordsBytes vs ++ rest) -∗
      ([∗list] v ∈ vs, valOk v) -∗ (arrBody a -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ rtWorld) -∗
      osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗ seM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_set_elem+0x134#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hw Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs Hcl Hos HS He HA ⟨H0, H1, H2, H3, H4, H5, Hl, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, #HR, -⟩ := rtCtx_open $$ HC
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  have hy2 := hy.2.1
  have := tsW_ge nj
  iapply se_dbl g Φ i (by omega) (i + 1) cap y (by omega) hc0 hci hy0 h18 h9 $$ Hc
  iintro %c' %hc'
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave ⟨Hl, Hs⟩ := (slots_split_top 10 (by unfold tnW; omega) (k := tnW nj)
    (a := x 2 - BitVec.ofNat 64 (8 * seW nj)) (b := x 2 - 48 - 80)
    (by unfold seW tnW at hsl ⊢; bv_omega)).1 $$ Hl
  sl_regs z hz
  have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) := by subst hz; eclobu hy.1
  have hz11 : z 11 = BitVec.ofNat 64 (8 * c') := by subst hz; sl_simp; exact se_x8 c' (by omega)
  iapply realloc_spec z g os (by subst hz; sl_simp; try exact hy0) (by subst hz; sl_simp; try exact hy3)
    (by subst hz; sl_simp; rw [hy2]; bv_omega) (wordsBytes vs ++ rest) Φ $$ Hc Hos He HA [Hs] [Hdh Hdp Hdb]
  · subst hz; sl_simp; rw [hy2]; iexact Hs
  · iright; subst hz; sl_simp; rw [h10]; unfold mblock; rw [hr]; iframe
    ipureintro; exact ⟨hdm.1, hdm.2.1, by omega, rfl⟩
  iintro %z' %hc - Hm HA Hs Hos He
  sl_ret hz
  have hz'A : Clobbers x z' (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) := hzA.trans (hc.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))))
  have h'0 : z' 0 = 0 := (hz'A 0 (by decide)).trans hx0
  have h'3 : z' 3 = gpAddr := (hz'A 3 (by decide)).trans hgp
  have h'2 : z' 2 = x 2 - 48 := by rw [hc 2 (by decide)]; subst hz; sl_simp; exact hy2
  have h'8 : z' 8 = a := by rw [hc 8 (by decide)]; subst hz; sl_simp; exact h8
  have h'9 : z' 9 = BitVec.ofNat 64 i := by rw [hc 9 (by decide)]; subst hz; sl_simp; exact h9
  have h'18 : z' 18 = BitVec.ofNat 64 c' := by rw [hc 18 (by decide)]; subst hz; sl_simp
  have h'19 : z' 19 = x 12 := by rw [hc 19 (by decide)]; subst hz; sl_simp; exact hy.2.2
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    ihave Hl := (slots_split_top 10 (by unfold tnW; omega) (k := tnW nj)
      (a := x 2 - BitVec.ofNat 64 (8 * seW nj)) (b := x 2 - 48 - 80)
      (by unfold seW tnW at hsl ⊢; bv_omega)).2 $$ [Hl Hs]
    · iframe Hl; subst hz; sl_simp; rw [hy2]; iexact Hs
    ihave ⟨-, Hl⟩ := (slots_split_top 18 (by unfold tnW; omega) (k := tnW nj)
      (a := x 2 - BitVec.ofNat 64 (8 * seW nj)) (b := x 2 - 48 - 144)
      (by unfold seW tnW at hsl ⊢; bv_omega)).1 $$ Hl
    iapply oom_part (Φ := Φ) (by sl_simp; try exact h'0) (by sl_simp; exact h'3)
      (by sl_simp; rw [h'2]; bv_omega) hpm $$ Hc HR [Hl] Hos HS HΦ
    sl_simp; rw [h'2]; iexact Hl
  icases Hm with (%hm | %hm | Hm)
  · exact absurd hm hb
  · exfalso; rw [hz11, BitVec.toNat_ofNat, hr] at hm; omega
  rw [hz11] at *
  simp only [BitVec.toNat_ofNat] at *
  have e8 : 8 * c' % 2 ^ 64 = 8 * c' := by omega
  rw [e8]
  ihave ⟨%hdm', Hdh, Hdp, Hdb⟩ := (show mblock (z' 10) (8 * c') (wordsBytes vs ++ rest ++
      List.replicate (8 * c' - (wordsBytes vs ++ rest).length) 0) ⊢
    iprop(⌜(z' 10).toNat % 16 = 0 ∧ 16 ≤ (z' 10).toNat ∧ (z' 10).toNat + 8 * c' < 2 ^ 64 ∧
      (wordsBytes vs ++ rest ++ List.replicate (8 * c' - (wordsBytes vs ++ rest).length) 0).length = 8 * c'⌝ ∗
      ptsN (z' 10 - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * c')) ∗
      anyBytes (z' 10 - 8) 8 ∗ bytesAt (z' 10) rwPerm (wordsBytes vs ++ rest ++
        List.replicate (8 * c' - (wordsBytes vs ++ rest).length) 0)) from .rfl) $$ Hm
  have hal4 : (z' 8 + 4#64).toNat % 4 = 0 := by rw [h'8]; bv_omega
  have hal8 : (z' 8 + 8#64).toNat % 4 = 0 := by rw [h'8]; bv_omega
  have hal16 : (z' 8 + 16#64).toNat % 8 = 0 := by rw [h'8]; bv_omega
  sl_step Hc with Hal
  sl_step Hc with Hd
  sl_step Hc with Hacap
  rw [h'18, se_sw]
  sl_regs u hu
  rw [List.append_assoc] at hdm' ⊢
  have hc'28 : c' < 2 ^ 28 := by omega
  have hlen31 : vs.length < 2 ^ 31 := by omega
  iapply se_fill hx0 hgp hsp hsl (y := u) (a := a) (d := z' 10) (vs := vs) (cap := c')
    (rest := rest ++ List.replicate (8 * c' - (wordsBytes vs ++ rest).length) 0) (i := i)
    ⟨by subst hu; eclobu hz'A, by subst hu; sl_simp; exact h'2, by subst hu; sl_simp; exact h'19⟩ hg
    (by subst hu; sl_simp; exact h'8) (by subst hu; sl_simp; exact h'9) (by subst hu; sl_simp)
    (by subst hu; sl_simp; exact se_sext _ hlen31) hli (by omega) hi hc'28 hdm'.2.2.2
    ⟨hdm'.1, hdm'.2.1, hdm'.2.2.1⟩ ha
    $$ Hc Hw Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs [Hcl Hos HS He HA] [H0 H1 H2 H3 H4 H5 Hl Hs HJ K]
  · iintro Hb; iapply Hcl $$ Hb Hos HS He HA
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [Hl Hs]
  · iapply (slots_split_top 10 (by unfold tnW; omega) (k := tnW nj)
      (a := x 2 - BitVec.ofNat 64 (8 * seW nj)) (b := x 2 - 48 - 80)
      (by unfold seW tnW at hsl ⊢; bv_omega)).2
    iframe Hl; subst hz; sl_simp; rw [hy2]; iexact Hs
  isplitl [HJ]; · iexact HJ
  iexact K

set_option hygiene false in
/-- Close the unchanged array opened by `rtWorld_arrA`. -/
local macro "se_arr_close" : tactic => `(tactic| (
  ihave HW := Hcl $$ [Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs] Hos HS He HA
  · unfold arrBody arrRaw; iexists vs; iframe Hvs; iexists cap, d, rest
    isplitr; · ipureintro; exact hac
    iframe; unfold mblock; iframe; ipureintro; exact hdm))

set_option maxHeartbeats 16000000 in
/-- `40009d20`: store `s3` into the array `s0` at the index `s1`, growing it if needed. -/
theorem se_idx {y g : Nat → BitVec 64} {a : Addr} (hy : SE x y) (hg : FKeep f g) (h8 : y 8 = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 12) -∗ □ objAt a .arr -∗ rtWorld -∗ seM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_set_elem+0xdc#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hw #Ha HW HM
  ihave #Hc := rtCtx_text $$ HC
  ihave %ha := (show objAt a .arr ⊢ iprop(⌜a.toNat % 16 = 0 ∧ 16 ≤ a.toNat ∧ a.toNat < 2 ^ 38⌝) from by
    unfold objAt; iintro ⟨%h, -⟩; ipureintro; exact h) $$ Ha
  ihave ⟨%os, %vs, Hraw, Hvs, Hos, HS, He, HA, Hcl⟩ := rtWorld_arrA $$ Ha HW
  unfold arrRaw
  icases Hraw with ⟨%cap, %d, %rest, %hac, Hal, Hacap, Hpad, Hd, Hdm⟩
  ihave ⟨%hdm, Hdh, Hdp, Hdb⟩ := (show mblock d (8 * cap) (wordsBytes vs ++ rest) ⊢
    iprop(⌜d.toNat % 16 = 0 ∧ 16 ≤ d.toNat ∧ d.toNat + 8 * cap < 2 ^ 64 ∧
      (wordsBytes vs ++ rest).length = 8 * cap⌝ ∗ ptsN (d - 16) (.own 1) rwPerm 8 (BitVec.ofNat 64 (8 * cap)) ∗
      anyBytes (d - 8) 8 ∗ bytesAt d rwPerm (wordsBytes vs ++ rest)) from .rfl) $$ Hdm
  have hal4 : (y 8 + 4#64).toNat % 4 = 0 := by rw [h8]; bv_omega
  have hal8 : (y 8 + 8#64).toNat % 4 = 0 := by rw [h8]; bv_omega
  have hal16 : (y 8 + 16#64).toNat % 8 = 0 := by rw [h8]; bv_omega
  have hlen31 : vs.length < 2 ^ 31 := by omega
  have hcap31 : cap < 2 ^ 31 := by omega
  have hy9 : y 9 = BitVec.ofNat 64 (y 9).toNat := by apply BitVec.eq_of_toNat_eq; simp
  sl_step Hc with Hal
  rw [se_sext _ hlen31]
  sl_step Hc
  sl_cases hb
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hb2
    · se_arr_close
      icases HM with ⟨-, -, -, -, -, -, Hl, -, -⟩
      sl_regs z hz
      iapply se_cst hx0 hgp hsp hsl (y := z) (pc := &rt_set_elem+0x1e0#64)
        ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2.1, by subst hz; sl_simp; exact hy.2.2⟩
        (Or.inr rfl) $$ HC HΦ Hl HW
    have hi : (y 9).toNat ≤ 99999999 := by bv_omega
    have hli : vs.length ≤ (y 9).toNat := by bv_omega
    sl_step Hc with Hacap
    rw [se_sext _ hcap31]
    sl_step Hc with Hd
    sl_step Hc
    sl_cases hb3
    · have hic : (y 9).toNat < cap := by bv_omega
      sl_regs z hz
      iapply se_fill hx0 hgp hsp hsl (y := z) (a := a) (d := d) (vs := vs) (cap := cap) (rest := rest)
        (i := (y 9).toNat)
        ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2.1, by subst hz; sl_simp; exact hy.2.2⟩ hg
        (by subst hz; sl_simp; exact h8) (by subst hz; sl_simp; exact hy9) (by subst hz; sl_simp)
        (by subst hz; sl_simp) hli hic hi (by omega) hdm.2.2.2 ⟨hdm.1, hdm.2.1, hdm.2.2.1⟩ ha
        $$ Hc Hw Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs [Hcl Hos HS He HA] HM
      iintro Hb; iapply Hcl $$ Hb Hos HS He HA
    have hci : cap ≤ (y 9).toNat := by bv_omega
    sl_step Hc
    sl_cases hb4
    · exfalso; have : BitVec.ofNat 64 cap ≠ 0 := by bv_omega
      have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
      exact this (by simpa [hy0] using hb4)
    sl_regs z hz
    iapply se_grow hx0 hgp hsp hsl (y := z) (a := a) (d := d) (vs := vs) (cap := cap) (rest := rest)
      (i := (y 9).toNat) (os := os)
      ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2.1, by subst hz; sl_simp; exact hy.2.2⟩ hg
      (by subst hz; sl_simp; exact h8) (by subst hz; sl_simp; exact hy9) (by subst hz; sl_simp)
      (by subst hz; sl_simp) hli hci hac.2.1 hi hdm.2.2.2 ⟨hdm.1, hdm.2.1, hdm.2.2.1⟩ ha
      $$ HC HΦ Hw Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs Hcl Hos HS He HA HM
  have hi : (y 9).toNat < vs.length := by bv_omega
  sl_step Hc with Hd
  sl_regs z hz
  ihave ⟨Hv, Hset⟩ := arr_set vs rest (y 9).toNat d hi $$ Hdb
  have hz10 : z 10 = d := by subst hz; sl_simp
  have hl' : (wordsBytes (vs.set (y 9).toNat (x 12)) ++ rest).length = 8 * cap := by
    have := hdm.2.2.2; simp only [List.length_append, wordsBytes_length, List.length_set] at this ⊢; exact this
  iapply se_store hx0 hgp hsp hsl (y := z) (i := (y 9).toNat) (w := vs[(y 9).toNat])
    ⟨by subst hz; eclobu hy.1, by subst hz; sl_simp; exact hy.2.1, by subst hz; sl_simp; exact hy.2.2⟩ hg
    (by subst hz; sl_simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega)
    (by rw [hz10]; omega) $$ Hc [Hv] [Hset Hal Hacap Hpad Hd Hdh Hdp Hvs Hcl Hos HS He HA] HM
  · rw [hz10]; iexact Hv
  iintro Hv
  ihave Hdb := Hset $$ %(x 12) [Hv]
  · rw [hz10]; iexact Hv
  iapply Hcl $$ [Hal Hacap Hpad Hd Hdh Hdp Hdb Hvs] Hos HS He HA
  unfold arrBody arrRaw; iexists vs.set (y 9).toNat (x 12)
  isplitl [Hal Hacap Hpad Hd Hdh Hdp Hdb]
  · iexists cap, d, rest
    rw [List.length_set]
    isplitr; · ipureintro; exact hac
    iframe; unfold mblock; iframe; ipureintro; exact ⟨hdm.1, hdm.2.1, hdm.2.2.1, hl'⟩
  iapply valOks_set vs (y 9).toNat (x 12) hi
  isplitl [Hvs]; · iexact Hvs
  iexact Hw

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

set_option hygiene false in
/-- After `to_number`: a `RangeError` for a bad index. -/
local macro "se_rng" : tactic => `(tactic| (
  sl_regs v hv
  iapply se_cst hx0 hgp hsp hsl (y := v) (pc := &rt_set_elem+0xc8#64)
    ⟨by subst hv; eclobu hx1A, by subst hv; sl_simp; exact hx12, by subst hv; sl_simp; exact hx119⟩
    (Or.inl rfl) $$ HC HΦ Hl HW))

set_option maxHeartbeats 16000000 in
/-- `40009cd8`: a non-`int32` index: `to_number`, then the range and integrality checks. -/
theorem se_num {y g : Nat → BitVec 64} {a : Addr} (hnj : nj ≤ 1000) (hy : SE x y) (hg : FKeep f g)
    (h11 : y 11 = x 11) (h8 : y 8 = a) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ □ objAt a .arr -∗ rtWorld -∗
      seM x f nj Φ -∗ WP (AExpr.run ⟨&rt_set_elem+0x94#64, y, g⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hi #Hw #Ha HW ⟨H0, H1, H2, H3, H4, H5, Hl, HJ, K⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave #HN := rtCtx_num $$ HC
  ihave ⟨%wa, #Hna⟩ := numRo_at &sdata+0x58#64 (by simp) $$ HN
  have hyA := hy.1
  have hy2 := hy.2.1
  have hy0 : y 0 = 0 := (hyA 0 (by decide)).trans hx0
  have := tsW_ge nj
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hz0 : z 0 = 0 := by subst hz; sl_simp; try exact hy0
  have hz3 : z 3 = gpAddr := by subst hz; sl_simp; exact (hyA 3 (by decide)).trans hgp
  have hz2 : z 2 = x 2 - 48 := by subst hz; sl_simp; exact hy2
  have hz10 : z 10 = x 11 := by subst hz; sl_simp; exact h11
  have hz8 : z 8 = a := by subst hz; sl_simp; exact h8
  have hz19 : z 19 = x 12 := by subst hz; sl_simp; exact hy.2.2
  have hzA : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) := by subst hz; eclobu hyA
  iapply to_number_spec (x := z) (pm := pm) hz0 hz3 (by rw [hz2]; bv_omega)
    (by rw [hz2]; unfold seW at hsl; bv_omega) hnj $$ HC HΦ [] [Hl] HW HJ [H0 H1 H2 H3 H4 H5 K]
  · rw [hz10]; iexact Hi
  · iapply slots_mv (by rw [hz2]; unfold seW; bv_omega) $$ Hl
  iintro %x1 %f1 %⟨hc1, hf1⟩ Hl HW HJ
  sl_ret hz
  have hx1A : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: callerSaved) := hzA.trans (hc1.mono fun j hj =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))))
  have hx12 : x1 2 = x 2 - 48 := by rw [hc1 2 (by decide)]; exact hz2
  have hx18 : x1 8 = a := by rw [hc1 8 (by decide)]; exact hz8
  have hx119 : x1 19 = x 12 := by rw [hc1 19 (by decide)]; exact hz19
  have hx10 : x1 0 = 0 := (hx1A 0 (by decide)).trans hx0
  have hx13 : x1 3 = gpAddr := (hx1A 3 (by decide)).trans hgp
  ihave Hl := slots_mv (b := x 2 - BitVec.ofNat 64 (8 * seW nj)) (by rw [hz2]; unfold seW; bv_omega) $$ Hl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases b1
  · se_rng
  sl_step Hc with Hna
  sl_step Hc
  sl_step Hc
  sl_cases b2
  · se_rng
  iterate 4 sl_step Hc
  sl_step Hc
  sl_cases b3
  · sl_regs v hv
    sl_fregs gv hgv
    iapply se_idx hx0 hgp hsp hsl (y := v) (g := gv)
      ⟨by subst hv; eclobu hx1A, by subst hv; sl_simp; exact hx12, by subst hv; sl_simp; exact hx119⟩
      (hg.trans (by subst hgv; se_fk)) (by subst hv; sl_simp; exact hx18)
      $$ HC HΦ Hw Ha HW [H0 H1 H2 H3 H4 H5 Hl HJ K]
    se_asm
  se_rng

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

set_option maxHeartbeats 16000000 in
/-- `rt_set_elem(a, i, v)` (`40009c44`): for valid values, store `v` into `a[i]` if `a` is an array
(growing it as needed) and return `v` (or exit with an error). -/
theorem rt_set_elem_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * seW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * seW nj)) (seW nj) -∗ rtWorld -∗ joinSt nj -∗ seK x f nj Φ -∗
      WP (AExpr.run ⟨&rt_set_elem#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Ha #Hi #Hw Hl HW HJ K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨⟨H0, ⟨%w1, H1⟩, H2, H3, H4, ⟨%w5, H5⟩⟩, Hl⟩ := se_open x nj hsl $$ Hl
  have hg : FKeep f f := fun _ _ => rfl
  sl_step Hc
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc with H5
  iterate 4 sl_step Hc
  sl_cases ho
  · icases H4 with ⟨%w4, H4⟩
    sl_step Hc
    sl_step Hc with H4
    sl_step Hc
    ihave Hv' := (show valOk (x 10) ⊢ iprop(⌜IsNum (x 10)⌝ ∨ ⌜IsSpecial (x 10)⌝ ∨
      ∃ k, ⌜x 10 >>> 48 = 0xFFFC#64⌝ ∗ objAt (x 10 &&& ptrMask) k) from .rfl) $$ Ha
    icases Hv' with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
    have t5 : x 10 <<< 16#6 >>> 16#6 = x 10 &&& ptrMask := by unfold ptrMask; bv_decide
    ihave ⟨%hp, -, #Ht, -⟩ := (show objAt (x 10 &&& ptrMask) k ⊢ iprop(⌜(x 10 &&& ptrMask).toNat % 16 = 0 ∧
      16 ≤ (x 10 &&& ptrMask).toNat ∧ (x 10 &&& ptrMask).toNat < 2 ^ 38⌝ ∗ tyIs _ k ∗
      ptsN (x 10 &&& ptrMask) .discard rwPerm 4 k.code ∗ objRest _ k) from .rfl) $$ Ho
    rw [t5]
    cases k <;> simp only [Kind.code]
    case arr =>
      sl_step Hc with Ht
      sl_step Hc
      sl_step Hc
      ge_if
      icases H3 with ⟨%w3, H3⟩
      icases H2 with ⟨%w2, H2⟩
      sl_step Hc
      sl_step Hc with H3
      sl_step Hc with H2
      iterate 3 sl_step Hc
      sl_cases hi
      · sl_step Hc
        sl_step Hc
        sl_cases hn
        · se_regs
          iapply se_cst hx0 hgp hsp hsl (pm := pm) hyS (Or.inl rfl) $$ HC HΦ Hl HW
        · se_regs
          iapply se_idx hx0 hgp hsp hsl hyS hg hy8 $$ HC HΦ Hw Ho HW [H0 H1 H2 H3 H4 H5 Hl HJ K]
          se_asm'
      · se_regs
        iapply se_num hx0 hgp hsp hsl hnj hyS hg (by subst hy; sl_simp) hy8 $$ HC HΦ Hi Hw Ho HW
          [H0 H1 H2 H3 H4 H5 Hl HJ K]
        se_asm'
    all_goals
      sl_step Hc with Ht
      sl_step Hc
      sl_step Hc
      ge_if
      sl_step Hc with H4
      sl_step Hc with H5
      sl_step Hc
      sl_step Hc with H1
      sl_step Hc
      sl_step Hc
      se_ret0
  · iterate 6 sl_step Hc
    sl_cases hn
    · sl_regs y hy
      iapply se_tyErr hx0 hgp hsp hsl (y := y) ⟨by subst hy; eclobu (fun _ _ => rfl),
        by subst hy; sl_simp; try bv_omega, by subst hy; sl_simp⟩ (by subst hy; sl_simp)
        $$ HC HΦ Ha H2 H3 H4 Hl HW
    · sl_step Hc with H5
      sl_step Hc
      sl_step Hc with H1
      sl_step Hc
      sl_step Hc
      se_ret0

end JuicySteak.Sep
