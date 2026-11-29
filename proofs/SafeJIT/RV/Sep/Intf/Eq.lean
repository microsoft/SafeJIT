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

/-- The equality's result `r` on the integer numbers `a` and `b` (`Bc.NumOf`) is whether they are
equal (given the floating-point facts, as the numbers are compared as doubles). -/
def EqI (a b r : BitVec 64) : Prop :=
  Bc.FpExact → ∀ m n, Bc.NumOf a m → Bc.NumOf b n → r = if m = n then 1 else 0

/-- The continuation of a comparison returning `0` or `1`. -/
abbrev eqK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧ (x' 10 = 0 ∨ x' 10 = 1) ∧ EqI (x 10) (x 11) (x' 10)⌝ -∗
    slots (x 2 - 16) 2 -∗ rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- `feq.d` of the doubles that `fcvt.d.w` (on an int32) or `fmv.d.x` (on a double) make of the
numbers `a` and `b` is whether they are equal. -/
theorem eqI_fv (hF : Bc.FpExact) {a b ga gb : BitVec 64} {m n : Int} (hm : Bc.NumOf a m) (hn : Bc.NumOf b n)
    (ha1 : Bc.IsInt a → ga = (riscv_i32ToF64 0#3 (Bc.lo32 a)).2) (ha2 : a < 0xFFF9000000000000#64 → ga = a)
    (hb1 : Bc.IsInt b → gb = (riscv_i32ToF64 0#3 (Bc.lo32 b)).2) (hb2 : b < 0xFFF9000000000000#64 → gb = b) :
    (if (riscv_f64Eq gb ga).2 then (1 : BitVec 64) else 0) = if m = n then 1 else 0 := by
  obtain ⟨ea, em⟩ := hm.fval hF ha1 ha2
  obtain ⟨eb, en⟩ := hn.fval hF hb1 hb2
  rw [ea, eb, hF.eq _ _ en em]
  by_cases h : m = n
  · simp [h]
  · simp [h, Ne.symm h]
theorem eqI_fv' (hF : Bc.FpExact) {a b ga gb : BitVec 64} {m n : Int} (hm : Bc.NumOf a m) (hn : Bc.NumOf b n)
    (ha1 : Bc.IsInt a → ga = (riscv_i32ToF64 0#3 (Bc.lo32 a)).2) (ha2 : a < 0xFFF9000000000000#64 → ga = a)
    (hb1 : Bc.IsInt b → gb = (riscv_i32ToF64 0#3 (Bc.lo32 b)).2) (hb2 : b < 0xFFF9000000000000#64 → gb = b) :
    (if (riscv_f64Eq ga gb).2 then (1 : BitVec 64) else 0) = if m = n then 1 else 0 := by
  rw [eqI_fv hF hn hm hb1 hb2 ha1 ha2]
  by_cases h : m = n
  · simp [h]
  · simp [h, Ne.symm h]
/-- An object is not a number. -/
theorem numOf_obj {v : BitVec 64} {m : Int} (h : v >>> 48 = 0xFFFC#64) (hm : Bc.NumOf v m) : False := by
  have := hm.lt; bv_decide

/-- `null` and `undefined` are not numbers. -/
theorem nullish_nn {v c : BitVec 64}
    (hc : (if v + (3#64 <<< 49#6 + 18446744073709551614#64) < 2#64 then (1 : BitVec 64) else 0) = c)
    (hn : ¬ c = 0) {m : Int} (hm : Bc.NumOf v m) : False := by
  have := hm.lt
  subst hc; split at hn
  · bv_decide
  · exact absurd rfl hn

/-- `EqI` at the end of an equality: impossible unless both are numbers. -/
macro "eq_int" : tactic => `(tactic| (
  intro hF m n hm hn
  have := hm.lt; have := hn.lt
  first
    | (exfalso; bv_decide)
    | (try simp only [updX]
       rw [if_pos (by decide)]
       first | refine eqI_fv hF hm hn ?_ ?_ ?_ ?_ | refine eqI_fv' hF hm hn ?_ ?_ ?_ ?_
       all_goals intro h
       all_goals first
         | rfl
         | (simp [Bc.lo32, BitVec.setWidth_eq_extractLsb' (by decide : 32 ≤ 64)]; done)
         | (exfalso; unfold Bc.IsInt at h; bv_decide)
         | (exfalso; bv_decide))))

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
  exact (fun _ _ _ ha hb => by
    first | exact (nullish_nn hc1 n1 ha).elim | exact (nullish_nn hc2 n2 hb).elim)))
spec_theorem loose_eq_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {nj : Nat} (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * leW nj ≤ (x 2).toNat) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ □ valOk (x 11) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * leW nj)) (leW nj) -∗ rtWorld -∗ joinSt nj -∗ leK x f nj Φ -∗
      WP (AExpr.run ⟨&loose_eq#64, x, f⟩) {{ Φ }}
