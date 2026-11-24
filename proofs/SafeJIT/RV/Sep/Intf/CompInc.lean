import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompLv
import SafeJIT.RV.Sep.Intf.CompPop
import SafeJIT.Sep.Model.CompInc

/-! The interface of `SafeJIT.Sep.CompInc`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

namespace Em
variable (e : Em)

end Em

variable [G : EngineGS] [HG : HeapGS]
open Em

macro "inc_inv" : tactic => `(tactic| (
  simp only [Em.emitIns_maxSp, Em.emitIns_sp, Em.eI_len, Em.emitIns_nl, Em.u16b, List.length_cons,
    List.length_nil] at *; omega))
macro "nop" : tactic => `(tactic| (intro h; first | exact absurd h (by decide) |
  (simp only [Op.CONST, Op.GET_LOCAL, Op.SET_LOCAL, Op.GET_GLOBAL, Op.SET_GLOBAL] at h; omega)))
/-- The registers `increment` keeps besides `ra`, `sp`, `s0`-`s3`. -/
def IncP (x v : Nat → BitVec 64) : Prop :=
  ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k
/-- The registers in the body of `increment`. -/
def IncR (x : Nat → BitVec 64) (b : Nat) (v : Nat → BitVec 64) : Prop :=
  IncP x v ∧ v 2 = x 2 - 64 ∧ v 8 = x 10 ∧ v 9 = x 13 ∧ v 18 = BitVec.ofNat 64 (32 - b) ∧
    v 19 = BitVec.ofNat 64 b
omit G HG in
theorem incP_upd {x v : Nat → BitVec 64} {j : Nat} {w : BitVec 64} (h : IncP x v)
    (hj : j ∈ [1, 2, 8, 9, 18, 19] ∨ j ∈ callerSaved) : IncP x (updX v j w) := by
  intro k hk a1 a2 a8 a9 a18 a19
  have : k ≠ j := by
    rintro rfl; rcases hj with hj | hj
    · simp at hj; omega
    · exact hk hj
  simp only [updX, this, _root_.false_and, if_false]
  exact h k hk a1 a2 a8 a9 a18 a19
omit G HG in
theorem incR_upd {x v : Nat → BitVec 64} {b j : Nat} {w : BitVec 64} (h : IncR x b v)
    (hj : j = 1 ∨ j ∈ callerSaved) : IncR x b (updX v j w) := by
  obtain ⟨hp, h2, h8, h9, h18, h19⟩ := h
  have n : j ≠ 2 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 18 ∧ j ≠ 19 := by
    rcases hj with rfl | hj
    · omega
    · simp [callerSaved] at hj; omega
  have hj' : j ∈ [1, 2, 8, 9, 18, 19] ∨ j ∈ callerSaved := by
    rcases hj with rfl | hj
    · exact Or.inl (by decide)
    · exact Or.inr hj
  refine ⟨incP_upd hp hj', ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [updX, Ne.symm n.1, Ne.symm n.2.1, Ne.symm n.2.2.1, Ne.symm n.2.2.2.1, Ne.symm n.2.2.2.2,
      _root_.false_and, if_false] <;> assumption
omit G HG in
theorem incR_clob {x v v' : Nat → BitVec 64} {b : Nat} (h : IncR x b v) (hc : Clobbers v v' callerSaved) :
    IncR x b v' := by
  obtain ⟨hp, h2, h8, h9, h18, h19⟩ := h
  refine ⟨fun k hk a1 a2 a8 a9 a18 a19 => (hc k hk).trans (hp k hk a1 a2 a8 a9 a18 a19), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc 2 (by decide)]; exact h2
  · rw [hc 8 (by decide)]; exact h8
  · rw [hc 9 (by decide)]; exact h9
  · rw [hc 18 (by decide)]; exact h18
  · rw [hc 19 (by decide)]; exact h19
macro "inc_tac" : tactic => `(tactic| ((repeat (refine incR_upd ?_ (by decide))); first | assumption |
  (apply incR_clob (by assumption) (by assumption))))
/-- The continuation of `increment`. -/
abbrev incK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 1648) 206 -∗ rtWorld -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `increment(c, lv, inc, prefix)` (`400015bc`), with `lv` of kind `kd` and index `i` in `a1`,
`inc = b` and `prefix = pre`. -/
spec_theorem increment_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {kd : BitVec 32} {i b : Nat}
    {pre : Bool}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1648 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hk : (x 11).extractLsb' 0 32 = kd) (hi : (x 11).extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16) (hk4 : kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32 ∨ kd = 4#32)
    (hb : b ≤ 1) (h12 : x 12 = BitVec.ofNat 64 b) (h13 : x 13 = if pre then 1#64 else 0#64)
    (hI : e.Inv opn) (hl : kd = 1#32 → i < e.nlocals) (hg : kd = 2#32 → i < 4096)
    (h3 : kd = 3#32 → 2 ≤ e.sp) (h4 : kd = 4#32 → 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗ slots (x 2 - 1648) 206 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗
      (⌜kd ≠ 0#32⌝ -∗ ⌜IncB e kd i b pre⌝ -∗ incK x f fa s (incr e kd i b pre) Φ) -∗
      WP (AExpr.run ⟨&increment#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
