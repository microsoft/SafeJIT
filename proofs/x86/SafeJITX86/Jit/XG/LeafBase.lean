import SafeJITX86.Jit.Intf.XGenW
import SafeJITX86.Sep.Lemmas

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
      bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗ ⌜XTL e.i s⌝ := by
  unfold xgW xgR; exact .rfl

theorem xgl_close {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    ⌜8 * n ≤ sp.toNat⌝ ∗ slots (sp - BitVec.ofNat 64 (8 * n)) n ∗ xjOs e.os ∗
      xjSt e.j e.pmp s ∗ ptsN e.j (.own 1) rwPerm 8 e.fp ∗ xjLoop e s.head ∗
      bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗ ⌜XTL e.i s⌝ ⊢ xgW e n sp s := by
  unfold xgW xgR; exact .rfl


end SafeJIT.X86.Sep
