import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.ToNum
import SafeJIT.Sep.Model.Eq

/-! The interface of `SafeJIT.Sep.Eq`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ## `strict_eq` (`40007ff4`) and `loose_eq` (`40009104`) -/

/-- The equality's result `r` on the int32s `a` and `b` is whether they are equal (given the
floating-point facts, as the int32s are compared as doubles). -/
def EqI (a b r : BitVec 64) : Prop :=
  Bc.FpExact → Bc.IsInt a → Bc.IsInt b → r = if Bc.lo32 a = Bc.lo32 b then 1 else 0

/-- The continuation of a comparison returning `0` or `1`. -/
abbrev eqK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧ (x' 10 = 0 ∨ x' 10 = 1) ∧ EqI (x 10) (x 11) (x' 10)⌝ -∗
    slots (x 2 - 16) 2 -∗ rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
theorem eqI_cvt (hF : Bc.FpExact) (a b : BitVec 64) :
    (if (riscv_f64Eq (riscv_i32ToF64 0#3 (a.extractLsb' 0 32)).2 (riscv_i32ToF64 0#3 (b.extractLsb' 0 32)).2).2
      then (1 : BitVec 64) else 0) = if Bc.lo32 a = Bc.lo32 b then 1 else 0 := by
  rw [hF.eq_i32]; simp [Bc.lo32, BitVec.setWidth_eq_extractLsb' (by decide : 32 ≤ 64)]

theorem eqI_cvt' (hF : Bc.FpExact) (a b : BitVec 64) :
    (if (riscv_f64Eq (riscv_i32ToF64 0#3 (b.extractLsb' 0 32)).2 (riscv_i32ToF64 0#3 (a.extractLsb' 0 32)).2).2
      then (1 : BitVec 64) else 0) = if Bc.lo32 a = Bc.lo32 b then 1 else 0 := by
  rw [eqI_cvt hF]; by_cases h : Bc.lo32 a = Bc.lo32 b
  · simp [h]
  · simp [h, Ne.symm h]

theorem nullish_ni {v c : BitVec 64}
    (hc : (if v + (3#64 <<< 49#6 + 18446744073709551614#64) < 2#64 then (1 : BitVec 64) else 0) = c)
    (hn : ¬ c = 0) : ¬ Bc.IsInt v := by
  subst hc; unfold Bc.IsInt; split at hn
  · bv_decide
  · exact absurd rfl hn

/-- `EqI` at the end of an equality: impossible unless both are int32s, then by `eqI_cvt`. -/
macro "eq_int" : tactic => `(tactic| (
  intro hF ha hb
  first
    | (exfalso; unfold Bc.IsInt at ha hb; bv_decide)
    | (try simp only [updX]
       rw [if_pos (by decide)]
       first | exact eqI_cvt hF _ _ | exact eqI_cvt' hF _ _)))

set_option hygiene false in
macro "eq_fin" : tactic => `(tactic| (
  iapply K $$ %_ %_ [] Hs HW; ipureintro
  refine ⟨by unfold callerSaved; clobbers, fun r h1 h2 h3 => by simp [updF, h2, h3], ?_, ?_⟩
  · simp only [updX]; simp
    try exact Classical.em _
    try exact (Classical.em _).symm
    try (split <;> simp_all)
  eq_int))
spec_theorem strict_eq_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hx0 : x 0 = 0)
    (hsp : (x 2).toNat % 16 = 0) (hsl : 16 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗ slots (x 2 - 16) 2 -∗ rtWorld -∗ eqK x f Φ -∗
      WP (AExpr.run ⟨&strict_eq#64, x, f⟩) {{ Φ }}

/-- The continuation of `loose_eq`. -/
abbrev leK (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧ (x' 10 = 0 ∨ x' 10 = 1) ∧ EqI (x 10) (x 11) (x' 10)⌝ -∗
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
  refine ⟨by unfold callerSaved; clobbers, fun _ _ _ _ => rfl, ?_, ?_⟩
  · simp only [updX]; simp
    try assumption
    try exact Classical.em _
    try exact (Classical.em _).symm
    try (split <;> simp_all)
  exact (fun _ ha hb => by
    first | exact absurd ha (nullish_ni hc1 n1) | exact absurd hb (nullish_ni hc2 n2))))
spec_theorem loose_eq_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {nj : Nat} (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * leW nj ≤ (x 2).toNat) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (leW nj) -∗ rtWorld -∗ joinSt nj -∗ leK x f nj Φ -∗
      WP (AExpr.run ⟨&loose_eq#64, x, f⟩) {{ Φ }}
