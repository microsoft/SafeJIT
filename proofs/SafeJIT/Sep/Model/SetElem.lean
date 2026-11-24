import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.GetElem
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.SetElem`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
/-- `rt_set_elem`'s stack: its 6-word frame above `to_number`'s. -/
def seW (nj : Nat) : Nat := tnW nj + 6
omit LY J in
/-- `"TypeError: Cannot set properties of "` -/
def seErrPre : List Byte := sb "TypeError: Cannot set properties of "
omit LY J in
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
omit LY J in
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
omit LY J in
omit HG in
theorem bytesQ_at {a b : Addr} {dq : DFrac} {p : Perm} {bs : List Byte} (h : a = b) :
    bytesQ a dq p bs ⊢ bytesQ b dq p bs := h ▸ .rfl
omit LY J in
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
omit LY J in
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
omit J in
theorem valOks_undef : ∀ k : Nat, ⊢ [∗list] v ∈ List.replicate k undefV, valOk v
  | 0 => by iintro; simp only [List.replicate, BigSepL.bigSepL_nil]; iempintro
  | k + 1 => by
    iintro
    simp only [List.replicate]
    iapply BigSepL.bigSepL_cons.2
    isplitl []
    · iapply special_valOk; unfold IsSpecial undefV ptrMask; decide
    iapply valOks_undef k
omit J in
theorem valOks_set (vs : List (BitVec 64)) (i : Nat) (w : BitVec 64) (h : i < vs.length) :
    ([∗list] v ∈ vs, valOk v) ∗ □ valOk w ⊢ [∗list] v ∈ vs.set i w, valOk v := by
  iintro ⟨Hvs, #Hw⟩
  ihave ⟨-, Hcl⟩ := BigSepL.bigSepL_insert_acc (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem h) $$ Hvs
  iapply Hcl $$ Hw
omit LY J in
omit G HG in
theorem se_sext (n : Nat) (h : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  have e : ∀ v : BitVec 32, v < 0x80000000#32 → v.signExtend 64 = v.setWidth 64 := by intro v; bv_decide
  rw [e _ (by bv_omega)]; apply BitVec.eq_of_toNat_eq; simp; omega
omit LY J in
omit G HG in
theorem se_sw (n : Nat) : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp
omit LY J in
omit G HG in
theorem se_x8 (n : Nat) (h : n < 2 ^ 28) :
    BitVec.ofNat 64 n <<< 32#6 >>> 29#6 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega

end SafeJIT.Sep
