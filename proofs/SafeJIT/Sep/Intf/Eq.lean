import SafeJIT.Holds
import SafeJIT.Sep.Intf.ToNum

/-! The interface of `SafeJIT.Sep.Eq`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ## `strict_eq` (`40007ff4`) and `loose_eq` (`40009104`) -/

omit G HG in
theorem sext_zext {b : Nat} (hb : b < 2 ^ 31) :
    (BitVec.ofNat 32 b).signExtend 64 <<< 32#6 >>> 32#6 = BitVec.ofNat 64 b := by
  have : ∀ v : BitVec 32, v.signExtend 64 <<< 32#6 >>> 32#6 = v.setWidth 64 := fun v => by bv_decide
  rw [this]; apply BitVec.eq_of_toNat_eq; simp; omega
/-- The continuation of a comparison returning `0` or `1`. -/
abbrev eqK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧ (x' 10 = 0 ∨ x' 10 = 1)⌝ -∗
    slots (x 2 - 16) 2 -∗ rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
set_option hygiene false in
macro "eq_fin" : tactic => `(tactic| (
  iapply K $$ %_ %_ [] Hs HW; ipureintro
  refine ⟨by unfold callerSaved; clobbers, fun r h1 h2 h3 => by simp [updF, h2, h3], ?_⟩
  simp only [updX]; simp
  try exact Classical.em _
  try exact (Classical.em _).symm
  try (split <;> simp_all)))
spec_theorem strict_eq_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hx0 : x 0 = 0)
    (hsp : (x 2).toNat % 16 = 0) (hsl : 16 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗ slots (x 2 - 16) 2 -∗ rtWorld -∗ eqK x f Φ -∗
      WP (AExpr.run ⟨&strict_eq#64, x, f⟩) {{ Φ }}

/-- `loose_eq`'s stack: its 4-word frame above `to_number`'s. -/
def leW (nj : Nat) : Nat := tnW nj + 4
/-- The continuation of `loose_eq`. -/
abbrev leK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧ (x' 10 = 0 ∨ x' 10 = 1)⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (leW nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
section le
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * leW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

end le

set_option hygiene false in
macro "le_fin" : tactic => `(tactic| (
  iapply K $$ %_ %_ [] Hl HW HJ; ipureintro
  refine ⟨by unfold callerSaved; clobbers, fun _ _ _ _ => rfl, ?_⟩
  simp only [updX]; simp
  try assumption
  try exact Classical.em _
  try exact (Classical.em _).symm
  try (split <;> simp_all)))
spec_theorem loose_eq_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {nj : Nat} (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * leW nj ≤ (x 2).toNat) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (leW nj) -∗ rtWorld -∗ joinSt nj -∗ leK x f nj Φ -∗
      WP (AExpr.run ⟨&loose_eq#64, x, f⟩) {{ Φ }}
