import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.BinopD
import SafeJIT.RV.Sep.Intf.BinopI
import SafeJIT.Sep.Model.BinopT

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
/-- What `rt_binop(op, a, b)` returns besides a valid value: a boolean for the comparisons, the
exact int32 result for the bitwise operators on int32s, and (given the floating-point facts) for
`+`, `-`, `*`, `/` on integer numbers and for the comparisons on integer numbers. -/
def boQ (o a b r : BitVec 64) : Prop :=
  (19 ≤ o.toNat ∧ o.toNat ≤ 26 → isBoolV r) ∧ (Bc.IsInt a → Bc.IsInt b → ioQ o.toNat a b r) ∧
    arQ o.toNat a b r ∧ Bc.CmpRes o.toNat a b r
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
/-- For a non-comparison target: `boQ` holds of anything. -/
local macro "bo_weak" : tactic => `(tactic| (
  ihave K := boK_mono (P := boQ (x 10) (x 11) (x 12)) (Q := fun _ => True) (fun r _ => ⟨fun h => absurd (hcm h) (by
    unfold CmpT
    first | decide | (rcases hpc with rfl | rfl | rfl | rfl | rfl <;> decide)),
    fun _ _ _ hw => absurd (hio.1 (Bc.bitOp_range hw)) (by
    first | decide | (rcases hpc with rfl | rfl | rfl | rfl | rfl <;> decide)),
    fun _ _ _ _ hv _ => by
      rcases har (Bc.arith_range hv) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact absurd h (by first | decide | (rcases hpc with rfl | rfl | rfl | rfl | rfl <;> decide)),
    fun _ _ _ _ _ _ hc => absurd (hcm (Bc.cmpZ_range hc)) (by
    unfold CmpT
    first | decide | (rcases hpc with rfl | rfl | rfl | rfl | rfl <;> decide))⟩) $$ K))
/-- `rt_binop(op, a, b)`: for valid values `a` and `b`, return a valid value (or exit). -/
spec_theorem rt_binop_spec {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
    (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * boW nj)) (boW nj) -∗ rtWorld -∗ joinSt nj -∗ boK x f nj Φ (boQ (x 10) (x 11) (x 12)) -∗
      WP (AExpr.run ⟨&rt_binop#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
