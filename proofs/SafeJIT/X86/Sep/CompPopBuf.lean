/-
Buffer and list lemmas for `emit_pop` on x86 (ported from `SafeJIT.Sep.CompPop`).
-/
import SafeJIT.X86.Sep.Intf.CompPop
import SafeJIT.Sep.Model.ToStrArr

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-! ## Buffer access -/

omit HG in
/-- A range of `n` bytes at offset `i` of the contents of a growable buffer. -/
theorem xpp_gbuf_range {p : Addr} {cap : Nat} {bs : List Byte} (i n : Nat) (h : i + n ≤ bs.length) (hn : 0 < n) :
    gbuf p cap bs ⊢ ⌜(p + BitVec.ofNat 64 i).toNat = p.toNat + i ∧ p.toNat + i + n < 2 ^ 64⌝ ∗
      bytesAt (p + BitVec.ofNat 64 i) rwPerm ((bs.drop i).take n) ∗
      ∀ R, ⌜R.length = n⌝ -∗ bytesAt (p + BitVec.ofNat 64 i) rwPerm R -∗
        gbuf p cap (bs.take i ++ R ++ bs.drop (i + n)) := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  have hne : bs ++ rest ≠ [] := by intro e; have := congrArg List.length e; simp only [List.length_append, List.length_nil] at this; omega
  ihave ⟨%hm, Hb, K⟩ := oldBlk_bytes hne $$ Ho
  simp only [List.length_append] at hm
  ihave ⟨Hr, KR⟩ := bytesQ_mid (bs ++ rest) i n p (by simp only [List.length_append]; omega) $$ Hb
  isplitr
  · ipureintro; refine ⟨?_, by omega⟩; simp [BitVec.toNat_add]; omega
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  iframe Hr
  iintro %R %hl HR
  ihave Hb := KR $$ %R %hl HR
  iexists rest
  isplitr
  · ipureintro; simp only [List.length_append, List.length_take, List.length_drop]; omega
  rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  simp only [List.append_assoc]
  iapply K $$ %_ %(by simp only [List.length_append, List.length_take, List.length_drop]; omega) Hb

omit HG in
theorem xpp_gbuf_take {p : Addr} {cap : Nat} {bs : List Byte} (n : Nat) (h : n ≤ bs.length) :
    gbuf p cap bs ⊢ gbuf p cap (bs.take n) := by
  unfold gbuf
  iintro ⟨%rest, %hr, Ho⟩
  iexists bs.drop n ++ rest
  isplitr
  · ipureintro; simp only [List.length_take, List.length_append, List.length_drop]; omega
  rw [← List.append_assoc, List.take_append_drop]
  iexact Ho

omit G HG in
theorem xpp_hB_take (hs : List (BitVec 16)) (j : Nat) :
    halfsBytes (hs.take j) = (halfsBytes hs).take (2 * j) := by
  induction hs generalizing j with
  | nil => simp [halfsBytes]
  | cons a t ih =>
    cases j with
    | zero => simp [halfsBytes]
    | succ j =>
      simp only [List.take_succ_cons, halfsBytes, List.flatMap_cons] at ih ⊢
      rw [ih, show 2 * (j + 1) = 2 + 2 * j by omega, List.take_append, bytesOf_length,
        List.take_of_length_le (show (bytesOf 2 a).length ≤ 2 + 2 * j by simp), show 2 + 2 * j - 2 = 2 * j by omega]

omit HG in
/-- Read and write access to the `int16_t` at index `j` of a buffer. -/
theorem xpp_gbuf_setH {p : Addr} {cap : Nat} {hs : List (BitVec 16)} (j : Nat) (hj : j < hs.length)
    (hc : 2 * hs.length ≤ cap) :
    gbuf p cap (halfsBytes hs) ⊢
      ⌜(p + BitVec.ofNat 64 (2 * j)).toNat = p.toNat + 2 * j ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 (2 * j)) (.own 1) rwPerm 2 (hs.getD j 0) ∗
      ∀ w' : BitVec 16, ptsN (p + BitVec.ofNat 64 (2 * j)) (.own 1) rwPerm 2 w' -∗
        gbuf p cap (halfsBytes (hs.set j w')) := by
  iintro H
  ihave ⟨%w, %⟨h1, h2, h3⟩, Hw, K⟩ := gbuf_set (2 * j) 2 (by rw [hB_length]; omega) (by omega)
    (by rw [hB_length]; omega) $$ H
  have := hB_get hs j hj w h3
  subst this
  isplitr; · ipureintro; exact ⟨h1, h2⟩
  iframe Hw
  iintro %w' Hw'
  ihave HB := K $$ %w' Hw'
  rw [hB_set _ _ _ hj]
  iexact HB

/-! ## The opened emitter state -/

omit HG in
theorem xpp_emAtU_lastOp {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} :
    emAtU s e pc pd pt cap ⊢ ptsN (s + 24680#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.lastOp) ∗
      (ptsN (s + 24680#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.lastOp) -∗ emAtU s e pc pd pt cap) := by
  unfold emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  iframe H4; iintro H4; iframe

omit HG in
theorem xpp_emAtU_prevOp {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} :
    emAtU s e pc pd pt cap ⊢ ptsN (s + 24684#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.prevOp) ∗
      (ptsN (s + 24684#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.prevOp) -∗ emAtU s e pc pd pt cap) := by
  unfold emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  iframe H5; iintro H5; iframe

omit HG in
theorem xpp_emAtU_barrier {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} :
    emAtU s e pc pd pt cap ⊢ ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.barrier) ∗
      (ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.barrier) -∗ emAtU s e pc pd pt cap) := by
  unfold emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  iframe H6; iintro H6; iframe

omit HG in
theorem xpp_emAtU_pc {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} :
    emAtU s e pc pd pt cap ⊢ ptsN (s + 16#64) (.own 1) rwPerm 8 pc ∗
      (ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗ emAtU s e pc pd pt cap) := by
  unfold emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  iframe Hpc; iintro Hpc; iframe

omit G HG in
theorem xcs_sext_ofNat32 {n : Nat} (h : n < 2 ^ 16) :
    BitVec.signExtend 64 (BitVec.ofInt 32 (n : Int)) = BitVec.ofNat 64 n := by
  have : BitVec.ofInt 32 (n : Int) = BitVec.ofNat 32 n := by simp
  rw [this, cs_sext_ofNat (by omega)]

omit G HG in
theorem xcs_sext_m1 : BitVec.signExtend 64 (BitVec.ofInt 32 (-1)) = 18446744073709551615#64 := by decide

open Classical in
omit G HG in
theorem xemitPop_pop {e : Em} (h1 : ¬ e.P1) (h2 : ¬ e.P2) : e.emitPop = e.emitIns Op.POP 1 0 [] := by
  unfold Em.emitPop; rw [if_neg h1, if_neg h2]

omit G HG in
theorem xpp_ext32 {n : Nat} (h : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n by
    apply BitVec.eq_of_toNat_eq; simp; try omega, cs_sext_ofNat h]

omit G HG in
theorem xpp_inj {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) :
    BitVec.ofNat 64 n = BitVec.ofNat 64 m ↔ n = m := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · rintro rfl; try rfl

omit G HG in
theorem xpp_b {b : BitVec 8} {c : Nat} (hc : c < 256) :
    BitVec.setWidth 64 b = BitVec.ofNat 64 c ↔ b.toNat = c := by
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; apply BitVec.eq_of_toNat_eq; simp; omega

omit G HG in
theorem xpp_set (b : BitVec 8) :
    (BitVec.setWidth 64 b &&& 253#64 = 5#64) ↔ Em.IsSet b.toNat := by
  have : (BitVec.setWidth 64 b &&& 253#64 = 5#64) ↔ (b = 5#8 ∨ b = 7#8) := by bv_decide
  rw [this, Em.IsSet, Op.SET_LOCAL, Op.SET_GLOBAL]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro (h | h)
    · left; apply BitVec.eq_of_toNat_eq; simpa using h
    · right; apply BitVec.eq_of_toNat_eq; simpa using h

omit G HG in
theorem xpp_size {op : Nat} (h : Em.IsSet op) : opSize op = 3 := by
  rcases h with rfl | rfl <;> decide

omit G HG in
theorem xpp_lo {n : Nat} (h : n < 2 ^ 31) :
    BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofInt 32 (n : Int) := by
  apply BitVec.eq_of_toNat_eq; simp; try omega

omit G HG in
theorem xpp_take2 {α : Type} (c : List α) (p : Nat) (h : c.length = p + 4) :
    (c.take p ++ (((c.drop p).take 4).drop 1 ++ ((c.drop p).take 4).drop 3) ++ c.drop (p + 4)).take (p + 3) =
      c.take p ++ c.drop (p + 1) := by
  have e1 : (c.drop p).take 4 = c.drop p := List.take_of_length_le (by simp; omega)
  rw [e1, List.drop_drop, List.drop_drop, List.drop_eq_nil_of_le (by omega : c.length ≤ p + 4), List.append_nil,
    ← List.append_assoc]
  apply List.take_left'
  simp; omega

omit G HG in
theorem xpp_dset2 {α : Type} (d : List α) (a : α) (p : Nat) (h : d.length = p + 4) :
    ((d.set (p + 2) a).set (p + 1) a).take (p + 3) = d.take (p + 1) ++ [a, a] := by
  obtain ⟨A, B, rfl, hA⟩ : ∃ A B, d = A ++ B ∧ A.length = p + 1 :=
    ⟨d.take (p + 1), d.drop (p + 1), by simp, by simp; omega⟩
  simp only [List.length_append, hA] at h
  rcases B with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, B⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at h
  all_goals try omega
  rw [List.set_append_right _ _ (by omega), List.set_append_right _ _ (by omega), hA,
    show p + 2 - (p + 1) = 1 by omega, show p + 1 - (p + 1) = 0 by omega,
    List.take_left' hA]
  rw [show p + 3 = A.length + 2 by omega, List.take_append, List.take_of_length_le (by omega)]
  simp

omit G HG in
theorem xpp_dec6 {α : Type} {c : List α} {n : Nat} (h : c.length = n + 6) :
    ∃ A b0 b1 b2 b3 b4 b5, c = A ++ [b0, b1, b2, b3, b4, b5] ∧ A.length = n := by
  refine ⟨c.take n, ?_⟩
  have hd : (c.drop n).length = 6 := by simp; omega
  match hc : c.drop n, hd with
  | [b0, b1, b2, b3, b4, b5], _ =>
    exact ⟨b0, b1, b2, b3, b4, b5, by rw [← hc, List.take_append_drop], by simp; omega⟩

omit G HG in
theorem xpp1_code {α : Type} (c : List α) (n : Nat) (z : α) (h : c.length = n + 6) :
    let C := c.set n (c.getD (n + 2) z)
    (C.take (n + 1) ++ (((C.drop (n + 1)).take 5).drop 2 ++ ((C.drop (n + 1)).take 5).drop 3) ++
      C.drop (n + 1 + 5)).take (n + 4) = c.take n ++ [c.getD (n + 2) z] ++ c.drop (n + 3) := by
  obtain ⟨A, b0, b1, b2, b3, b4, b5, rfl, hA⟩ := xpp_dec6 h
  subst hA
  simp [List.set_append_right, List.getD_eq_getElem?_getD, List.take_append, List.drop_append,
    List.take_of_length_le, List.drop_eq_nil_of_le]

omit G HG in
theorem xpp1_dep {α : Type} (d : List α) (n : Nat) (z m : α) (h : d.length = n + 6) :
    (((d.set (n + 3) m).set (n + 1) (d.getD n z)).set (n + 2) m).take (n + 4) =
      d.take (n + 1) ++ [d.getD n z, m, m] := by
  obtain ⟨A, b0, b1, b2, b3, b4, b5, rfl, hA⟩ := xpp_dec6 h
  subst hA
  simp [List.set_append_right, List.getD_eq_getElem?_getD, List.take_append]

omit G HG in
theorem xpp_set_self {α : Type} (l : List α) (i : Nat) (z : α) : l.set i (l.getD i z) = l := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => show a :: l.set i ((a :: l).getD (i + 1) z) = _; rw [List.getD_cons_succ, ih]

omit G HG in
theorem xpp_b1 (b : BitVec 8) : bytesOf 1 b = [b] := by simp [bytesOf]

omit HG in
/-- Byte `i` of the code buffer of an opened emitter state. -/
theorem xpp_emAtU_byte {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} (i : Nat) (h : i < e.code.length) :
    emAtU s e pc pd pt cap ⊢ ⌜(pc + BitVec.ofNat 64 i).toNat = pc.toNat + i ∧ pc.toNat + i + 1 < 2 ^ 64⌝ ∗
      bytesAt (pc + BitVec.ofNat 64 i) rwPerm (bytesOf 1 (e.code.getD i 0)) ∗
      (bytesAt (pc + BitVec.ofNat 64 i) rwPerm (bytesOf 1 (e.code.getD i 0)) -∗ emAtU s e pc pd pt cap) := by
  unfold emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  ihave ⟨%h1, Hr, K⟩ := xpp_gbuf_range i 1 (by omega) (by omega) $$ Bc
  have e1 : (e.code.drop i).take 1 = bytesOf 1 (e.code.getD i 0) := by
    rw [xpp_b1, List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h]; rfl
  rw [e1]
  isplitr; · ipureintro; exact h1
  iframe Hr
  iintro Hr
  ihave Bc := K $$ %_ %(by simp) Hr
  have e2 : e.code.take i ++ bytesOf 1 (e.code.getD i 0) ++ e.code.drop (i + 1) = e.code := by
    rw [← e1, List.append_assoc, show e.code.drop (i + 1) = (e.code.drop i).drop 1 by simp [List.drop_drop]; try (congr 1; omega),
      List.take_append_drop, List.take_append_drop]
  rw [e2]
  iframe

omit G HG in
theorem xpp1_depx {α : Type} (d : List α) (n : Nat) (z m : α) (h : d.length = n + 6) :
    (((d.set (n + 1) (d.getD n z)).set (n + 3) m).set (n + 2) m).take (n + 4) =
      d.take (n + 1) ++ [d.getD n z, m, m] := by
  obtain ⟨A, b0, b1, b2, b3, b4, b5, rfl, hA⟩ := xpp_dec6 h
  subst hA
  simp [List.set_append_right, List.getD_eq_getElem?_getD, List.take_append]

omit G HG in
theorem xpp_dep2 (d : List (BitVec 16)) (p : Nat) (h : d.length = p + 4) :
    ((halfsBytes d).take (2 * (p + 1)) ++ bytesOf 4 (0xffffffff#32) ++ (halfsBytes d).drop (2 * (p + 1) + 4)).take
      (2 * (p + 3)) = halfsBytes (d.take (p + 1) ++ [-1, -1]) := by
  have hA : ((halfsBytes d).take (2 * (p + 1))).length = 2 * (p + 1) := by simp [hB_length]; omega
  rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega), hA,
    show 2 * (p + 3) - 2 * (p + 1) = 4 by omega, List.take_left' (bytesOf_length _ _), ← xpp_hB_take]
  simp only [halfsBytes, List.flatMap_append]
  rfl

end SafeJIT.X86.Sep
