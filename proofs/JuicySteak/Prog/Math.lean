/-
Safety specs for `src/libc/math.c`: `sqrt`, `trunc`, `floor` and `fmod` touch no
memory, so they return to `ra` with some value in `fa0` and only the scratch
integer registers clobbered. `fmod`'s loops are handled by Löb induction on
the step index, so no termination argument is needed.
-/
import JuicySteak.Prog.Frame

namespace JuicySteak.Image
open JuicySteak.Proc Mem

/-- The continuation of a pure `double` function. -/
def MathK (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) : Prop :=
  ∀ x' r, Clobbers x x' [6, 10, 11, 12, 13, 14, 15, 16, 17] →
    Wp n ⟨x 1 &&& ~~~1#64, x', updF f 10 r, μ, os⟩

/-- Explore every path of branchy pure code, closing each return with `k`. -/
macro "math_run " k:term : tactic =>
  `(tactic| repeat' (first | pc_cases | wp_step | exact $k _ _ (by clobbers)))

def sqrtAddr : Addr := &sqrt#64

theorem sqrt_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (_hx0 : x 0 = 0)
    (k : MathK n x f μ os) : Wp n ⟨sqrtAddr, x, f, μ, os⟩ := by
  unfold sqrtAddr
  wp_step; wp_step
  exact k _ _ (by clobbers)

def truncAddr : Addr := &trunc#64

theorem trunc_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (k : MathK n x f μ os) : Wp n ⟨truncAddr, x, f, μ, os⟩ := by
  unfold truncAddr
  math_run k

def floorAddr : Addr := &floor#64

theorem floor_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (k : MathK n x f μ os) : Wp n ⟨floorAddr, x, f, μ, os⟩ := by
  unfold floorAddr
  math_run k

theorem MathK.mono {n m : Nat} {x f : Nat → BitVec 64} {μ : Mem} {os : OS} (h : m ≤ n)
    (k : MathK n x f μ os) : MathK m x f μ os := fun x' r hc => (k x' r hc).mono h

/-! ## `fmod`

Four bit-at-a-time loops (normalising the two mantissas, the long division and
renormalising the remainder). Each loop head is proved for every register file
reachable from the entry by Löb induction, stepping its first instruction with
`wp_step_later`. -/

def fmodAddr : Addr := &fmod#64

abbrev fmodRegs : List Nat := [6, 10, 11, 12, 13, 14, 15, 16, 17]

open Lean Elab Tactic in
/-- One step of `math_run` that also closes goals at the loop heads `pc ↦ h` reached with
clobbered registers (`h : ∀ y, Clobbers x y fmodRegs → Wp _ ⟨pc, y, …⟩`). -/
elab "fmod_step " hy:ident k:term:max " [" ps:(term:max " ↦ " term),* "]" : tactic => do
  if ← ((do evalTactic (← `(tactic| pc_cases)); pure true) <|> pure false : TacticM Bool) then return
  let pc? ← ((do let v ← wpGoalPc (← getMainGoal); pure (some v)) <|> pure none : TacticM (Option Nat))
  for p in ps.getElems do
    let some n := (← liftMacroM <| expandMacros p.raw[0]).isNatLit?
      | throwErrorAt p.raw[0] "expected an address literal"
    let h : Term := ⟨p.raw[2]⟩
    if pc? == some n then
      evalTactic (← `(tactic| exact $h _ (Clobbers.trans $hy (by clobbers))))
      return
  if pc?.isSome then evalTactic (← `(tactic| wp_step))
  else evalTactic (← `(tactic| (rw [$hy:ident 1 (by decide)]; exact $k _ _ (Clobbers.trans $hy (by clobbers)))))

theorem fmod_l4 (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0) :
    ∀ n, MathK n x f μ os → ∀ y, Clobbers x y fmodRegs → Wp n ⟨&fmod+0xdc#64, y, f, μ, os⟩
  | 0, _, _, _ => Wp.zero _
  | m + 1, k, y, hy => by
    have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
    wp_step_later
    repeat' fmod_step hy (k.mono (Nat.le_succ m))
      [&fmod+0xdc ↦ fmod_l4 x f μ os hx0 m (k.mono (Nat.le_succ m))]

theorem fmod_l3 (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0) :
    ∀ n, MathK n x f μ os → ∀ y, Clobbers x y fmodRegs → Wp n ⟨&fmod+0xa8#64, y, f, μ, os⟩
  | 0, _, _, _ => Wp.zero _
  | m + 1, k, y, hy => by
    have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
    have k' := k.mono (Nat.le_succ m)
    wp_step_later
    repeat' fmod_step hy k'
      [&fmod+0xa8 ↦ fmod_l3 x f μ os hx0 m k', &fmod+0xdc ↦ fmod_l4 x f μ os hx0 m k']

theorem fmod_l2 (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0) :
    ∀ n, MathK n x f μ os → ∀ y, Clobbers x y fmodRegs → Wp n ⟨&fmod+0x94#64, y, f, μ, os⟩
  | 0, _, _, _ => Wp.zero _
  | m + 1, k, y, hy => by
    have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
    have k' := k.mono (Nat.le_succ m)
    wp_step_later
    repeat' fmod_step hy k'
      [&fmod+0x94 ↦ fmod_l2 x f μ os hx0 m k', &fmod+0xa8 ↦ fmod_l3 x f μ os hx0 m k',
       &fmod+0xdc ↦ fmod_l4 x f μ os hx0 m k']

theorem fmod_l1 (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0) :
    ∀ n, MathK n x f μ os → ∀ y, Clobbers x y fmodRegs → Wp n ⟨&fmod+0x68#64, y, f, μ, os⟩
  | 0, _, _, _ => Wp.zero _
  | m + 1, k, y, hy => by
    have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
    have k' := k.mono (Nat.le_succ m)
    wp_step_later
    repeat' fmod_step hy k'
      [&fmod+0x68 ↦ fmod_l1 x f μ os hx0 m k', &fmod+0x94 ↦ fmod_l2 x f μ os hx0 m k',
       &fmod+0xa8 ↦ fmod_l3 x f μ os hx0 m k', &fmod+0xdc ↦ fmod_l4 x f μ os hx0 m k']

/-- `fmod(x, y)`; the invalid cases load the NaN constant through `gp`. -/
theorem fmod_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hD : RW μ dataLo dataLen)
    (k : MathK n x f μ os) : Wp n ⟨fmodAddr, x, f, μ, os⟩ := by
  unfold fmodAddr
  have hD' := hD
  unfold dataLo dataLen at hD'
  have hy : Clobbers x x fmodRegs := fun _ _ => rfl
  repeat' fmod_step hy k
    [&fmod+0x68 ↦ fmod_l1 x f μ os hx0 n k, &fmod+0x94 ↦ fmod_l2 x f μ os hx0 n k,
     &fmod+0xa8 ↦ fmod_l3 x f μ os hx0 n k, &fmod+0xdc ↦ fmod_l4 x f μ os hx0 n k]
  all_goals rw [hgp]; unfold gpAddr; rw_pre hD'

/-! ## `__make_double`

`strtod`'s rounding helper: normalise a 64-bit mantissa (a loop of at most 64
shifts) and assemble the bits. -/

def makeDoubleAddr : Addr := &__make_double#64

set_option maxHeartbeats 8000000 in
theorem make_double_l1 (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0) :
    ∀ n, MathK n x f μ os → ∀ y, Clobbers x y fmodRegs → Wp n ⟨&__make_double+0x14#64, y, f, μ, os⟩
  | 0, _, _, _ => Wp.zero _
  | m + 1, k, y, hy => by
    have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
    have k' := k.mono (Nat.le_succ m)
    wp_step_later
    repeat' fmod_step hy k' [&__make_double+0x14 ↦ make_double_l1 x f μ os hx0 m k']

theorem make_double_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (k : MathK n x f μ os) : Wp n ⟨makeDoubleAddr, x, f, μ, os⟩ := by
  unfold makeDoubleAddr
  have hy : Clobbers x x fmodRegs := fun _ _ => rfl
  repeat' fmod_step hy k [&__make_double+0x14 ↦ make_double_l1 x f μ os hx0 n k]

end JuicySteak.Image
