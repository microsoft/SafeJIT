/-
`src/libc/math.c` in separation logic: `sqrt`, `trunc`, `floor`, `fmod` and
`strtod`'s `__make_double` own no memory, so they return to `ra` with some
value in `fa0` and only scratch integer registers clobbered.  The loops of
`fmod` and `__make_double` are proved by Löb induction: no termination
argument is needed.
-/
import JuicySteak.Sep.LibcSys

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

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

theorem sqrt_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (_hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ WP (AExpr.run ⟨&sqrt#64, x, f⟩) {{ Φ }} := by
  iintro #Hc K
  have hy : Clobbers x x mathRegs := fun _ _ => rfl
  repeat' math_step Hc hy K []

theorem trunc_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ WP (AExpr.run ⟨&trunc#64, x, f⟩) {{ Φ }} := by
  iintro #Hc K
  have hy : Clobbers x x mathRegs := fun _ _ => rfl
  repeat' math_step Hc hy K []

theorem floor_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ WP (AExpr.run ⟨&floor#64, x, f⟩) {{ Φ }} := by
  iintro #Hc K
  have hy : Clobbers x x mathRegs := fun _ _ => rfl
  repeat' math_step Hc hy K []

/-! ## `fmod`

Four bit-at-a-time loops: normalising the two mantissas, the long division and
renormalising the remainder. -/

theorem fmod_l4 (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ ∀ y, ⌜Clobbers x y mathRegs⌝ -∗
      WP (AExpr.run ⟨&fmod+0xdc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %y %hy
  have hx0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  repeat' math_step Hc hy K [&fmod+0xdc ↦ iapply IH $$ K]

theorem fmod_l3 (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ ∀ y, ⌜Clobbers x y mathRegs⌝ -∗
      WP (AExpr.run ⟨&fmod+0xa8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %y %hy
  have hx0' : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  repeat' math_step Hc hy K [&fmod+0xa8 ↦ iapply IH $$ K,
    &fmod+0xdc ↦ iapply (fmod_l4 x f Φ hx0) $$ Hc K]

theorem fmod_l2 (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ ∀ y, ⌜Clobbers x y mathRegs⌝ -∗
      WP (AExpr.run ⟨&fmod+0x94#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %y %hy
  have hx0' : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  repeat' math_step Hc hy K [&fmod+0x94 ↦ iapply IH $$ K,
    &fmod+0xa8 ↦ iapply (fmod_l3 x f Φ hx0) $$ Hc K,
    &fmod+0xdc ↦ iapply (fmod_l4 x f Φ hx0) $$ Hc K]

theorem fmod_l1 (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ ∀ y, ⌜Clobbers x y mathRegs⌝ -∗
      WP (AExpr.run ⟨&fmod+0x68#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %y %hy
  have hx0' : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  repeat' math_step Hc hy K [&fmod+0x68 ↦ iapply IH $$ K,
    &fmod+0x94 ↦ iapply (fmod_l2 x f Φ hx0) $$ Hc K,
    &fmod+0xa8 ↦ iapply (fmod_l3 x f Φ hx0) $$ Hc K,
    &fmod+0xdc ↦ iapply (fmod_l4 x f Φ hx0) $$ Hc K]

/-- `fmod(x, y)`; the invalid cases load the NaN constant from `.sdata`. -/
theorem fmod_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) :
    ⊢ textCode -∗ roWord &sdata+0x30#64 -∗ mathK x f Φ -∗
      WP (AExpr.run ⟨&fmod#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #Hn K
  unfold roWord
  icases Hn with ⟨%w, #Hn⟩
  have hy : Clobbers x x mathRegs := fun _ _ => rfl
  repeat' math_step Hc hy K [&fmod+0x68 ↦ iapply (fmod_l1 x f Φ hx0) $$ Hc K,
    &fmod+0x94 ↦ iapply (fmod_l2 x f Φ hx0) $$ Hc K,
    &fmod+0xa8 ↦ iapply (fmod_l3 x f Φ hx0) $$ Hc K,
    &fmod+0xdc ↦ iapply (fmod_l4 x f Φ hx0) $$ Hc K]
  all_goals sl_step Hc with Hn
  all_goals repeat' math_step Hc hy K []

/-! ## `__make_double`

`strtod`'s rounding helper: normalise a 64-bit mantissa (a loop of at most 64
shifts) and assemble the bits.  The join points of the rounding code are
separate lemmas, so each is explored once. -/

theorem md_4000b1dc (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ ∀ y, ⌜Clobbers x y mathRegs⌝ -∗
      WP (AExpr.run ⟨&__make_double+0xe0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %hy
  have hx0' : y 0 = 0 := (hy 0 (by decide)).trans hx0
  repeat' math_step Hc hy K []

theorem md_4000b1cc (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ ∀ y, ⌜Clobbers x y mathRegs⌝ -∗
      WP (AExpr.run ⟨&__make_double+0xd0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %hy
  have hx0' : y 0 = 0 := (hy 0 (by decide)).trans hx0
  repeat' math_step Hc hy K [&__make_double+0xe0 ↦ iapply (md_4000b1dc x f Φ hx0) $$ Hc K]

theorem md_4000b180 (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ ∀ y, ⌜Clobbers x y mathRegs⌝ -∗
      WP (AExpr.run ⟨&__make_double+0x84#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %hy
  have hx0' : y 0 = 0 := (hy 0 (by decide)).trans hx0
  repeat' math_step Hc hy K [&__make_double+0xd0 ↦ iapply (md_4000b1cc x f Φ hx0) $$ Hc K]

theorem md_4000b14c (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ ∀ y, ⌜Clobbers x y mathRegs⌝ -∗
      WP (AExpr.run ⟨&__make_double+0x50#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %hy
  have hx0' : y 0 = 0 := (hy 0 (by decide)).trans hx0
  repeat' math_step Hc hy K [&__make_double+0xe0 ↦ iapply (md_4000b1dc x f Φ hx0) $$ Hc K,
    &__make_double+0x84 ↦ iapply (md_4000b180 x f Φ hx0) $$ Hc K,
    &__make_double+0xd0 ↦ iapply (md_4000b1cc x f Φ hx0) $$ Hc K]

theorem md_4000b12c (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ ∀ y, ⌜Clobbers x y mathRegs⌝ -∗
      WP (AExpr.run ⟨&__make_double+0x30#64, y, f⟩) {{ Φ }} := by
  iintro #Hc K %y %hy
  have hx0' : y 0 = 0 := (hy 0 (by decide)).trans hx0
  repeat' math_step Hc hy K [&__make_double+0x50 ↦ iapply (md_4000b14c x f Φ hx0) $$ Hc K,
    &__make_double+0xd0 ↦ iapply (md_4000b1cc x f Φ hx0) $$ Hc K,
    &__make_double+0xe0 ↦ iapply (md_4000b1dc x f Φ hx0) $$ Hc K]

theorem make_double_l1 (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ ∀ y, ⌜Clobbers x y mathRegs⌝ -∗
      WP (AExpr.run ⟨&__make_double+0x14#64, y, f⟩) {{ Φ }} := by
  iintro #Hc
  iloeb as IH
  iintro K %y %hy
  have hx0' : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  repeat' math_step Hc hy K [&__make_double+0x14 ↦ iapply IH $$ K,
    &__make_double+0x30 ↦ iapply (md_4000b12c x f Φ hx0) $$ Hc K]

theorem make_double_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) (hx0 : x 0 = 0) :
    ⊢ textCode -∗ mathK x f Φ -∗ WP (AExpr.run ⟨&__make_double#64, x, f⟩) {{ Φ }} := by
  iintro #Hc K
  have hy : Clobbers x x mathRegs := fun _ _ => rfl
  repeat' math_step Hc hy K [&__make_double+0x14 ↦ iapply (make_double_l1 x f Φ hx0) $$ Hc K]

end JuicySteak.Sep
