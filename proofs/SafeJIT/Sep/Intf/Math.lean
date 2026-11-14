import SafeJIT.Holds
import SafeJIT.Sep.Intf.LibcSys

/-! The interface of `SafeJIT.Sep.Math`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

abbrev mathRegs : List Nat := [6, 10, 11, 12, 13, 14, 15, 16, 17]
/-- The continuation of a pure `double` function. -/
def mathK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' r, ⌜Clobbers x x' mathRegs⌝ -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', updF f 10 r⟩) {{ Φ }})
open Lean Elab Tactic in
/-- Explore branchy pure code from a register file `y` with `hy : Clobbers x y mathRegs`:
step, split on branches, close returns with `K : mathK x f Φ`, and close the loop
heads `pc ↦ tac` (each `tac` applies a loop spec, leaving its `⌜Clobbers x _ mathRegs⌝`). -/
elab "math_step " hc:ident hy:ident k:ident " [" ps:(term:max " ↦ " tactic),* "]" : tactic => do
  if ← ((do evalTactic (← `(tactic| sl_cases)); Pure.pure true) <|> Pure.pure false : TacticM Bool) then return
  let pc? ← ((do let v ← slGoalPc (← getMainGoal); Pure.pure (some v)) <|> Pure.pure none : TacticM (Option Nat))
  for p in ps.getElems do
    let some n := (← liftMacroM <| expandMacros p.raw[0]).isNatLit?
      | throwErrorAt p.raw[0] "expected an address literal"
    let t : TSyntax `tactic := ⟨p.raw[2]⟩
    if pc? == some n then
      evalTactic t
      evalTactic (← `(tactic| (ipureintro; exact Clobbers.trans $hy (by clobbers))))
      return
  if pc?.isSome then evalTactic (← `(tactic| sl_step $hc))
  else evalTactic (← `(tactic| (
    rw [$hy:ident 1 (by decide)]
    unfold mathK; iapply $k:ident
    ipureintro; exact Clobbers.trans $hy (by clobbers))))
spec_theorem sqrt_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (_hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ WP (AExpr.run ⟨&sqrt#64, x, f⟩) {{ Φ }}

spec_theorem trunc_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ WP (AExpr.run ⟨&trunc#64, x, f⟩) {{ Φ }}

spec_theorem floor_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ WP (AExpr.run ⟨&floor#64, x, f⟩) {{ Φ }}

/-! ## `fmod`

Four bit-at-a-time loops: normalising the two mantissas, the long division and
renormalising the remainder. -/

/-- `fmod(x, y)`; the invalid cases load the NaN constant from `.sdata`. -/
spec_theorem fmod_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) :
    ⊢ textCode -∗ roWord &sdata+0x30#64 -∗ mathK x f Φ -∗
      WP (AExpr.run ⟨&fmod#64, x, f⟩) {{ Φ }}

/-! ## `__make_double`

`strtod`'s rounding helper: normalise a 64-bit mantissa (a loop of at most 64
shifts) and assemble the bits.  The join points of the rounding code are
separate lemmas, so each is explored once. -/

spec_theorem make_double_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ WP (AExpr.run ⟨&__make_double#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
