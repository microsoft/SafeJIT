import SafeJIT.X86.Jit.Intf.XGenW
import SafeJIT.X86.Sep.Lemmas

/-! Shared lemmas of the leaf generators (`forget_all`, `deopt_if`, `note_jump`,
`jump_to_pc_if`, `call_helper`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xgl_take_set {α} (vs : List α) (n : Nat) (w : α) (h : n < vs.length) :
    (vs.set n w).take (n + 1) = vs.take n ++ [w] := by
  induction vs generalizing n with
  | nil => simp at h
  | cons v vs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.length_cons] at h ⊢
      rw [ih n (by omega)]; simp

theorem xgl_i32_cons (v : BitVec 32) (ws : List (BitVec 32)) : xjI32 (v :: ws) = bytesOf 4 v ++ xjI32 ws := by
  simp [xjI32]

/-- `jg` after `cmp j, M` (32-bit, both small). -/
theorem xgl_jg {M j : Nat} (hM : M < 2 ^ 28) (hj : j < 2 ^ 28) :
    (BitVec.ofBool (BitVec.ofNat 32 M - BitVec.ofNat 32 j == 0) = 0#1 ∧
      BitVec.ofBool (BitVec.ofNat 32 M - BitVec.ofNat 32 j).msb =
        BitVec.ofBool ((BitVec.ofNat 32 M).ssubOverflow (BitVec.ofNat 32 j))) ↔ j < M := by
  have key : ∀ x y : BitVec 32, x < 0x10000000#32 → y < 0x10000000#32 →
      ((BitVec.ofBool (x - y == 0) = 0#1 ∧ BitVec.ofBool (x - y).msb = BitVec.ofBool (x.ssubOverflow y))
        ↔ y < x) := by
    intro x y; bv_decide
  rw [key _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega),
    BitVec.lt_def]
  simp; omega

/-- `jle` not taken. -/
theorem xgl_nle {b : Bool} {y z : BitVec 1} (h : ¬(BitVec.ofBool b = 1#1 ∨ y ≠ z)) :
    BitVec.ofBool b = 0#1 ∧ y = z := by
  cases b <;> simp_all

/-- `jle`/`cmovle` after `cmp j, M` (32-bit, both small). -/
theorem xgl_le_iff {M j : Nat} (hM : M < 2 ^ 28) (hj : j < 2 ^ 28) :
    (BitVec.ofBool (BitVec.ofNat 32 M - BitVec.ofNat 32 j == 0) = 1#1 ∨
      BitVec.ofBool (BitVec.ofNat 32 M - BitVec.ofNat 32 j).msb ≠
        BitVec.ofBool ((BitVec.ofNat 32 M).ssubOverflow (BitVec.ofNat 32 j))) ↔ M ≤ j := by
  constructor
  · intro h
    refine Classical.byContradiction fun hc => ?_
    have := (xgl_jg hM hj).2 (by omega)
    rcases h with h | h
    · rw [this.1] at h; exact absurd h (by decide)
    · exact h this.2
  · intro h
    refine Classical.byContradiction fun hc => ?_
    have := (xgl_jg hM hj).1 (xgl_nle hc)
    omega

variable [G : EngineGS]

theorem xgl_word_at {pr : Perm} : ∀ (ws : List (BitVec 32)) (i : Nat) (p : Addr), i < ws.length →
    bytesAt p pr (xjI32 ws) ⊢ bytesAt (p + BitVec.ofNat 64 (4 * i)) pr (bytesOf 4 ws[i]!) ∗
      (∀ w : BitVec 32, bytesAt (p + BitVec.ofNat 64 (4 * i)) pr (bytesOf 4 w) -∗ bytesAt p pr (xjI32 (ws.set i w)))
  | [], _, _, h => absurd h (by simp)
  | v :: ws, 0, p, _ => by
    simp only [xgl_i32_cons, List.set_cons_zero, Nat.mul_zero, BitVec.add_zero,
      List.getElem!_cons_zero]
    iintro H
    ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
    iframe H1
    iintro %w Hw
    iapply (bytesQ_append (bytesOf 4 w) _ p).2
    simp only [bytesOf_length]
    iframe Hw; iexact H2
  | v :: ws, i + 1, p, h => by
    simp only [xgl_i32_cons, List.set_cons_succ, List.getElem!_cons_succ]
    iintro H
    ihave ⟨H1, H2⟩ := (bytesQ_append _ _ _).1 $$ H
    have e : p + BitVec.ofNat 64 (bytesOf 4 v).length + BitVec.ofNat 64 (4 * i) = p + BitVec.ofNat 64 (4 * (i + 1)) := by
      simp only [bytesOf_length]; rw [add_ofNat_add]; congr 2; omega
    ihave ⟨Hw, K⟩ := xgl_word_at ws i _ (by simp at h; omega) $$ H2
    rw [e]
    iframe Hw
    iintro %w Hw
    ihave H2 := K $$ %w Hw
    iapply (bytesQ_append (bytesOf 4 v) _ p).2
    iframe H1
    iexact H2

theorem xgl_xjGF {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ xjGuards j s.guards s.nguardsTotal ∗ xjFailed j s.failed ∗
      (∀ bs gs t b, xjBuf j bs -∗ xjGuards j gs t -∗ xjFailed j b -∗
        xjSt j pmp { s with buf := bs, guards := gs, nguardsTotal := t, failed := b }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe H1; iframe H5; iframe H6
  iintro %bs %gs %t %b H1 H5 H6
  iframe
  ipureintro; exact h

theorem xgl_open {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜8 * n ≤ sp.toNat⌝ ∗ slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ xjOs e.os ∗
      xjSt e.j e.pmp s ∗ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ xjLoop e s.head ∗
      bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗ xjVirt e s ∗ ⌜XTL e.i s⌝ := by
  unfold xgW xgR; exact .rfl

theorem xgl_close {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    ⌜8 * n ≤ sp.toNat⌝ ∗ slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ xjOs e.os ∗
      xjSt e.j e.pmp s ∗ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ xjLoop e s.head ∗
      bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗ xjVirt e s ∗ ⌜XTL e.i s⌝ ⊢ xgW e n sp s := by
  unfold xgW xgR; exact .rfl


theorem xgl_wb_set (vs : List (BitVec 64)) (k : Nat) (h : k < vs.length) (w : BitVec 64) :
    wordsBytes (vs.set k w) = wordsBytes (vs.take k) ++ bytesOf 8 w ++ wordsBytes (vs.drop (k + 1)) := by
  have := wordsBytes_split (vs.set k w) k (by simpa using h)
  simpa [List.take_set_of_le, List.drop_set_of_lt] using this

theorem xgl_wb_len (vs : List (BitVec 64)) : (wordsBytes vs).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [wordsBytes, List.flatMap_cons, List.length_append, bytesOf_length] at *; simp [ih]; omega

/-- Word `k` of an `mblock` of words, to be overwritten. -/
theorem xgl_mset64 {p : Addr} {n : Nat} {vs : List (BitVec 64)} {k : Nat} (h : k < vs.length) :
    mblock p n (wordsBytes vs) ⊢ ptsN (p + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 vs[k] ∗
      (∀ w : BitVec 64, ptsN (p + BitVec.ofNat 64 (8 * k)) (.own 1) rwPerm 8 w -∗
        mblock p n (wordsBytes (vs.set k w))) := by
  unfold mblock
  iintro ⟨%hm, H1, H2, H3⟩
  rw [wordsBytes_split vs k h]
  ihave ⟨A, C⟩ := (bytesQ_append _ _ _).1 $$ H3
  ihave ⟨A, P⟩ := (bytesQ_append _ _ _).1 $$ A
  have hl : (wordsBytes (vs.take k)).length = 8 * k := by
    rw [xgl_wb_len, List.length_take]; omega
  rw [hl, show (wordsBytes (List.take k vs) ++ bytesOf 8 vs[k]).length = 8 * k + 8 by
    rw [List.length_append, bytesOf_length, hl]]
  ihave P := ptsN_of_bytes $$ P
  iframe P
  iintro %w P
  isplitr
  · ipureintro
    refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
    rw [xgl_wb_len, List.length_set, ← xgl_wb_len]; exact hm.2.2.2
  iframe H1 H2
  rw [xgl_wb_set vs k h w]
  iapply (bytesQ_append _ _ _).2
  rw [List.length_append, bytesOf_length, hl]
  iframe C
  iapply (bytesQ_append _ _ _).2
  rw [hl]
  iframe A
  rw [ptsN_eq_bytes]
  iexact P

theorem xgl_xjT {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjTypes j s.stype s.ssrc s.ltype ∗ (xjTypes j s.stype s.ssrc s.ltype -∗ xjSt j pmp s) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe HT
  iintro HT
  iframe
  ipureintro; exact h

end SafeJIT.X86.Sep
