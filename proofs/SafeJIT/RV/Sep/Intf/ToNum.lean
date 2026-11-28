import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.ToStrArr
import SafeJIT.Sep.Model.ToNum

/-! The interface of `SafeJIT.Sep.ToNum`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ## `to_number` (`40008ea0`) -/

/-- The continuation of `to_number` for the conversion of a non-int32. -/
abbrev tnK0 (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- The continuation of `to_number`: an int32 becomes `fcvt.d.w` of it, and a double (a tag
below `TAG_INT`) is itself. -/
abbrev tnK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧
      (Bc.IsInt (x 10) → f' 10 = (riscv_i32ToF64 0#3 (Bc.lo32 (x 10))).2) ∧
      (x 10 < 0xFFF9000000000000#64 → f' 10 = x 10)⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
theorem tnK_tnK0 {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} (h : ¬ Bc.IsInt (x 10))
    (h' : ¬ x 10 < 0xFFF9000000000000#64) :
    tnK x f nj Φ ⊢ tnK0 x f nj Φ := by
  iintro K %x' %f' %⟨hc, hf⟩
  iapply K $$ %x' %f' %⟨hc, hf, fun hi => absurd hi h, fun hd => absurd hd h'⟩
omit G HG in
theorem cmp_sub (j : Nat) (hj : j ∈ cmpRegs) : j ∈ callerSaved := by
  simp only [cmpRegs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
section tn
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tnW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

/-- `to_number` (`40008ea0`). -/
spec_theorem to_number_spec (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * tnW nj)) (tnW nj) -∗ rtWorld -∗ joinSt nj -∗ tnK x f nj Φ -∗
      WP (AExpr.run ⟨&to_number#64, x, f⟩) {{ Φ }}

end tn

end SafeJIT.Sep
