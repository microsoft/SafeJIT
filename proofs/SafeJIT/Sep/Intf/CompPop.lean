import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompOps

/-! The interface of `SafeJIT.Sep.CompPop`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-! ## Forward `memmove`

The destination `d` lies `k > 0` bytes below the source; the `n` bytes are copied front to
back, so each source byte is read before it is overwritten. The region from `d` to the end of
the source, `R`, ends up as `R.drop k ++ R.drop n`. -/

/-! ## Buffer access -/

/-! ## The opened emitter state -/

/-- `emAt` with the buffer pointers and capacity fixed, without its pure part. -/
def emAtU (s : Addr) (e : Em) (pc pd pt : Addr) (cap : Nat) : IP :=
  iprop(ptsN (s + 16#64) (.own 1) rwPerm 8 pc ∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.code.length) ∗
    ptsN (s + 28#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ ptsN (s + 32#64) (.own 1) rwPerm 8 pd ∗
    ptsN (s + 40#64) (.own 1) rwPerm 8 pt ∗
    gbuf pc cap e.code ∗ gbuf pd (2 * cap) (halfsBytes e.depth) ∗ gbuf pt cap e.tgt ∗
    ptsN (s + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.sp) ∗
    ptsN (s + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.maxSp) ∗
    ptsN (s + 56#64) (.own 1) rwPerm 1 (if e.pt then 1#8 else 0#8) ∗
    ptsN (s + 24680#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.lastOp) ∗
    ptsN (s + 24684#64) (.own 1) rwPerm 4 (BitVec.ofInt 32 e.prevOp) ∗
    ptsN (s + 24688#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 e.barrier))
/-- The pure part of `emAt`. -/
def emOk (e : Em) (cap : Nat) : Prop :=
  (e.sp ≤ 30000 ∧ e.maxSp ≤ 30000 ∧ -1 ≤ e.lastOp ∧ e.lastOp < 2 ^ 16 ∧ -1 ≤ e.prevOp ∧
      e.prevOp < 2 ^ 16 ∧ e.barrier < 2 ^ 16) ∧
  (e.code.length ≤ cap ∧ cap < 2 ^ 17 ∧ e.code.length ≤ 0xffff ∧ e.depth.length = e.code.length ∧
    e.tgt.length = e.code.length)
omit HG in
theorem emAt_open {s : Addr} {e : Em} :
    emAt s e ⊢ ∃ pc pd pt cap, ⌜emOk e cap⌝ ∗ emAtU s e pc pd pt cap := by
  unfold emAt bufAt emAtU
  iintro ⟨%hb, ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩, H1, H2, H3, H4, H5, H6⟩
  iexists pc, pd, pt, cap
  isplitr; · ipureintro; exact ⟨hb, hinv⟩
  iframe
omit HG in
theorem emAt_close {s : Addr} {e : Em} {pc pd pt : Addr} {cap : Nat} (h : emOk e cap) :
    emAtU s e pc pd pt cap ⊢ emAt s e := by
  unfold emAt bufAt emAtU
  iintro ⟨Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt, H1, H2, H3, H4, H5, H6⟩
  isplitr; · ipureintro; exact h.1
  isplitl [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · iexists pc, pd, pt, cap; isplitr; · ipureintro; exact h.2
    iframe
  iframe
omit G HG in
theorem pr_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64}
    (h : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → v k = x k)
    (hj : j ∈ [1, 2, 8, 9, 18] ∨ j ∈ callerSaved) :
    ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → updX v j w k = x k := by
  intro k hk a1 a2 a8 a9 a18
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · simp at hj; omega
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk a1 a2 a8 a9 a18
open Classical in
omit G HG in
theorem emitPop_p2 {e : Em} {p : Nat} (h1 : ¬ e.P1) (h2 : e.P2) (hp : e.prevOp = p) :
    e.emitPop = e.peep2 p := by
  unfold Em.emitPop; rw [if_neg h1, if_pos h2, hp]; rfl
omit G HG in
theorem pr_upd19 {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64}
    (h : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k)
    (hj : j ∈ [1, 2, 8, 9, 18, 19] ∨ j ∈ callerSaved) :
    ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → updX v j w k = x k := by
  intro k hk a1 a2 a8 a9 a18 a19
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · simp at hj; omega
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk a1 a2 a8 a9 a18 a19
/-- Discharges the register side condition of `pop_body1` after register writes. -/
macro "pr_tac19" : tactic => `(tactic| ((repeat (refine pr_upd19 ?_ (by decide))); first | assumption | exact fun _ _ _ _ _ _ _ _ => rfl))
/-- Discharges the register side condition of `pop_tail` after register writes. -/
macro "pr_tac" : tactic => `(tactic| ((repeat (refine pr_upd ?_ (by decide))); first | assumption | exact fun _ _ _ _ _ _ _ => rfl))
/-- The frame of `emit_pop`. -/
abbrev popFr (x : Nat → BitVec 64) (w0 w1 : BitVec (8 * 8)) : IP :=
  iprop(ptsN (x 2 - 48) (.own 1) rwPerm 8 w0 ∗ ptsN (x 2 - 48 + 8) (.own 1) rwPerm 8 w1 ∗
      ptsN (x 2 - 48 + 8 + 8) (.own 1) rwPerm 8 (x 18) ∗ ptsN (x 2 - 48 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 9) ∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 8) ∗
      ptsN (x 2 - 48 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (x 1))
/-- `emit_pop(c)` (`4000106c`): emit a `POP`, applying the two peepholes. -/
spec_theorem emit_pop_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1520 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (hI : e.Inv opn) (hs1 : 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - 1520) 190 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ eoK x f fa s e.emitPop Φ -∗
      WP (AExpr.run ⟨&emit_pop#64, x, f⟩) {{ Φ }}
