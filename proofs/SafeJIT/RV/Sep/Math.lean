/-
`src/libc/math.c` in separation logic: `sqrt`, `trunc`, `floor`, `fmod` and
`strtod`'s `__make_double` own no memory, so they return to `ra` with some
value in `fa0` and only scratch integer registers clobbered.  The loops of
`fmod` and `__make_double` are proved by Löb induction: no termination
argument is needed.
-/
import SafeJIT.RV.Sep.Intf.Math
import SafeJIT.RV.Sep.Intf.LibcSys

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

spec_holds sqrt_spec := by
  iintro #Hc K
  have hy : Clobbers x x mathRegs := fun _ _ => rfl
  repeat' math_step Hc hy K []

spec_holds trunc_spec := by
  iintro #Hc K
  have hy : Clobbers x x mathRegs := fun _ _ => rfl
  repeat' math_step Hc hy K []

spec_holds floor_spec := by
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

spec_holds fmod_spec := by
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

spec_holds make_double_spec := by
  iintro #Hc K
  have hy : Clobbers x x mathRegs := fun _ _ => rfl
  repeat' math_step Hc hy K [&__make_double+0x14 ↦ iapply (make_double_l1 x f Φ hx0) $$ Hc K]

end SafeJIT.Sep
