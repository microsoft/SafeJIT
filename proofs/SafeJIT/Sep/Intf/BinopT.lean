import SafeJIT.Holds
import SafeJIT.Sep.Intf.BinopD
import SafeJIT.Sep.Intf.BinopI

/-! The interface of `SafeJIT.Sep.BinopT`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

omit HG in
/-- Bytes at offset `j` of the read-only data. -/
theorem roImg_bytes {pm : Perm} (j : Nat) (s : List Byte)
    (h : (postText.drop j).take s.length = s) (hj : j ≤ postTextLen) :
    roImg pm ⊢ bytesQ (&_etext#64 + BitVec.ofNat 64 j) .discard pm s := by
  unfold roImg
  refine (bytesQ_split postText j _).1.trans (sep_elim_right.trans ?_)
  rw [postText_length, Nat.min_eq_left hj]
  refine (bytesQ_split _ s.length _).1.trans (sep_elim_left.trans ?_)
  rw [h]
/-- The jump table's targets for the comparisons. -/
def CmpT (p : BitVec 64) : Prop :=
  p = &rt_binop+0x48#64 ∨ p = &rt_binop+0xc0#64 ∨ p = &rt_binop+0x37c#64 ∨ p = &rt_binop+0x398#64 ∨ p = &rt_binop+0x2e8#64
/-- What `rt_binop(op, …)` returns besides a valid value: a boolean for the comparisons. -/
def boP (o r : BitVec 64) : Prop := 19 ≤ o.toNat ∧ o.toNat ≤ 26 → isBoolV r
set_option hygiene false in
/-- Assemble `boM` from the frame pieces. -/
local macro "bo_mk" : tactic => `(tactic| (
  isplitl [HU H1 HS H7 H8 H9]
  · isplitl [HU]; · iexact HU
    isplitl [H1]; · iexact H1
    isplitl [HS]; · iexact HS
    isplitl [H7]; · iexact H7
    isplitl [H8]; · iexact H8
    iexact H9
  isplitl [Hl]; · iexact Hl
  isplitl [HW]; · iexact HW
  isplitl [HJ]; · iexact HJ
  iexact K))
set_option hygiene false in
/-- For a non-comparison target: `boP` holds of anything. -/
local macro "bo_weak" : tactic => `(tactic| (
  ihave K := boK_mono (P := boP (x 10)) (Q := fun _ => True) (fun r _ h => absurd (hcm h) (by
    unfold CmpT
    first | decide | (rcases hpc with rfl | rfl | rfl | rfl | rfl <;> decide))) $$ K))
/-- `rt_binop(op, a, b)`: for valid values `a` and `b`, return a valid value (or exit). -/
spec_theorem rt_binop_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (boW nj) -∗ rtWorld -∗ joinSt nj -∗ boK x f nj Φ (boP (x 10)) -∗
      WP (AExpr.run ⟨&rt_binop#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
