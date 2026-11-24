/-
Statements: the loop chain, the open jumps of `break`/`continue`, and the specification of
`statement_inner` (`40003520`).
-/
import SafeJIT.RV.Sep.Intf.CompVarDecl
import SafeJIT.RV.Sep.Intf.CompPatch
import SafeJIT.Sep.Model.CompStmtDef

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-! ## Pure facts about the open jumps -/

/-! ## The loop chain -/

/-- The continuation of `statement_inner`. -/
abbrev stK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (B : List (Nat × Nat)) (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(∀ x' f' e' ls' L', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ StE e e' B L L'⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb) -∗ rtWorld -∗ globalsInv -∗
    cpVarsF fa -∗ pSt (x 10) src bs s e' ls' -∗ nestAt (x 10) n -∗ tlAt s tb -∗ lpAt s L' -∗
    cxX (x 10) -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

/-- The specification of `statement_inner(c)` (`40003520`) at nesting `n ≤ 1000`. -/
def STI : IP := iprop(□ ∀ (x f : Nat → BitVec 64) (Φ : Byte → IP) (pm : Perm) (fa : Addr)
    (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat))
    (L : List Lp) (ls : List Loc) (n : Nat) (tb : BitVec 8),
  ⌜pEnv x src bs s (stW n tb) ∧ n ≤ 1000 ∧ e.Inv (B ++ chOpn L e.sp) ∧ ChCt e L⌝ -∗
  □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
  slots (x 2 - BitVec.ofNat 64 (8 * stW n tb)) (stW n tb) -∗ rtWorld -∗ globalsInv -∗
  cpVarsF fa -∗ pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ tlAt s tb -∗ lpAt s L -∗
  cxX (x 10) -∗ stK x f Φ fa src bs s e B L n tb -∗
  WP (AExpr.run ⟨&statement_inner#64, x, f⟩) {{ Φ }})

instance : Persistent (STI (G := G) (HG := HG)) := by unfold STI; infer_instance

end SafeJIT.Sep
