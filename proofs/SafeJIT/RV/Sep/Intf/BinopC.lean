import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.BinopE
import SafeJIT.RV.Sep.Intf.BinopA
import SafeJIT.Sep.Model.BinopC

/-! The interface of `SafeJIT.Sep.BinopC`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- The boolean that `rt_binop`'s comparison tail computes for the operator `o` from `a5`, the sign
of the operands' order (`(b < a) - (a < b)`). -/
def ctB (o a5 : BitVec 64) : Bool :=
  (o == 20#64 && a5.sle 0#64) || (o == 21#64 && (0#64).slt a5) || (o == 19#64 && a5.slt 0#64) ||
    (o != 19#64 && o != 20#64 && o != 21#64 && (0#64).sle a5)
/-- What `<`, `<=`, `>`, `>=` (opcode `o`) return: a boolean, the int32 comparison on int32s. -/
def CmpQ (o a b r : BitVec 64) : Prop :=
  isBoolV r ∧ (19 ≤ o.toNat ∧ o.toNat ≤ 22 → Bc.CmpRes o.toNat a b r)
theorem P_boolV {P : BitVec 64 → Prop} {b : Bool} {c : BitVec 64} (h : P (Bc.boolV b)) (e : Bc.boolV b = c) : P c :=
  e ▸ h
theorem isBoolV_boolV (b : Bool) : isBoolV (Bc.boolV b) := by
  cases b <;> unfold isBoolV Bc.boolV Bc.vTrue Bc.vFalse <;> simp

set_option hygiene false in
/-- At `400094c0`: close via `bo_ret` with the boolean in `a0`. -/
macro "bo_cret" : tactic => `(tactic| (
  sl_regs v hv
  iapply bo_ret hx0 hgp hsp hsl (y := v) ⟨by subst hv; eclobu hyA, by subst hv; sl_simp; exact hy2⟩ hg
    (P := P) (by subst hv; sl_simp; try simp only [hy0]
                 first | exact P_boolV (hP true (by intro h; first | rfl | exact absurd h (by decide)) (by intro h; first | exact absurd h (by decide) | (unfold ctB; bv_decide))) (by decide) | exact P_boolV (hP false (by intro h; first | rfl | exact absurd h (by decide)) (by intro h; first | exact absurd h (by decide) | (unfold ctB; bv_decide))) (by decide)) $$ Hc [] Hm
  iapply special_valOk; subst hv; sl_simp
  try simp only [hy0]
  unfold IsSpecial ptrMask; decide))
section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

/-- `<`, `<=`, `>`, `>=`: strings compare by `memcmp`, everything else numerically. -/
spec_theorem bo_cmp {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h8 : y 8 = x 10) (h9 : y 9 = x 12) (h10 : y 10 = x 11) (h11 : y 11 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ (CmpQ (x 10) (x 11) (x 12)) -∗
      WP (AExpr.run ⟨&rt_binop+0x48#64, y, g⟩) {{ Φ }}

end bo

end SafeJIT.Sep
