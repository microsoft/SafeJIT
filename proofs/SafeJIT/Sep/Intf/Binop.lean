import SafeJIT.Holds
import SafeJIT.Sep.Intf.ToNum

/-! The interface of `SafeJIT.Sep.Binop`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- Float registers agree except the argument/scratch registers `fa0`, `fa1`, `fa4`, `fa5`. -/
def FAg4 (f g : Nat → BitVec 64) : Prop := ∀ r, r ≠ 10 → r ≠ 11 → r ≠ 14 → r ≠ 15 → g r = f r
omit G in
theorem math_sub : ∀ j, j ∈ mathRegs → j ∈ callerSaved := by
  intro j hj
  simp only [mathRegs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
/-- `FAg4 f g` for a float file `g` that only differs from `g₀` (with `FAgS f g₀`)
in scratch registers and in `fs0`, which holds `g₀ 8` again. -/
macro "fag4_tac" hf:ident : tactic => `(tactic| (
  intro r a b c d
  by_cases h8 : r = 8
  · subst h8; simp [updF]; exact $hf 8 (by decide) (by decide) (by decide)
  · simp [updF, a, b, c, d, h8]; try exact $hf r a c d))
/-! ## `to_int32.part.0` (`4000907c`) -/

/-- `to_int32`'s stack: its 4-word frame above `to_number`'s. -/
def t32W (nj : Nat) : Nat := tnW nj + 4
/-- The continuation of `to_int32`: some `int32` in `a0`. -/
abbrev t32K (x f : Nat → BitVec 64) (nj : Nat) (Φ : Byte → IP) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAg4 f f'⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (t32W nj) -∗ rtWorld -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
set_option hygiene false in
/-- Return from `to_int32`'s frame (after `ld ra`): close the frame and apply `K`. -/
macro "t32_fin" hxA:ident hf:term : tactic => `(tactic| (
  sl_regs w hw
  iapply K $$ %w %_ [] [H0 H1 H2 H3 Hl] HW HJ
  · ipureintro
    exact ⟨by subst hw; restore_clob $hxA, $hf⟩
  iapply (show slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (tnW nj) ∗ slots (x 2 - 32) 4 ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (t32W nj) from
    (slots_split (tnW nj) 4 (by unfold t32W tnW at hsl ⊢; bv_omega)).2)
  isplitl [Hl]; · iapply slots_mv (by unfold t32W; bv_omega) $$ Hl
  iapply slots_succ.2; isplitl [H0]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  simp only [slots]; iempintro))
spec_theorem to_int32_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {nj : Nat} (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * t32W nj ≤ (x 2).toNat) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗
      slots (x 2 - BitVec.ofNat 64 (8 * t32W nj)) (t32W nj) -∗ rtWorld -∗ joinSt nj -∗ t32K x f nj Φ -∗
      WP (AExpr.run ⟨&to_int32#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
