import SafeJIT.Holds
import SafeJIT.Sep.Intf.CompPPIEntry

/-! The interface of `SafeJIT.Sep.CompVarDecl`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-- What a statement leaves: `e'` extends `e`, keeps the invariant and the stack depth. -/
def StOk (e e' : Em) (opn : List (Nat × Nat)) : Prop := e.Ext e' ∧ e'.Inv opn ∧ e'.sp = e.sp
/-- `fs->toplevel` of the `FnState` at `s`. -/
abbrev tlAt (s : Addr) (b : BitVec 8) : IP := iprop(ptsN (s + 24668#64) (.own 1) rwPerm 1 b)
/-- The continuation of `var_declaration`. -/
abbrev vdK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(∀ x' f' e' ls', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ StOk e e' opn ∧ ls <+: ls'⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
    pSt (x 10) src bs s e' ls' -∗ nestAt (x 10) n -∗ tlAt s tb -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
section vd
set_option linter.unusedSectionVars false
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
  {src : Addr} {bs : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
  {tb : BitVec 8} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * ppW n ≤ (x 2).toNat) (hal : (x 10).toNat % 8 = 0) (hals : s.toNat % 8 = 0)
  (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) (hn : n ≤ 1000)
include hx0 hgp hsp hsl hal hals hbs hsrc hn

/-- The specification of `var_declaration(c, is_var)` (`40002bec`) at nesting `n ≤ 1000`: it
parses a comma-separated list of declarators, declaring each name (a local in a function, a
global at top level) and emitting code for the initializers. -/
spec_theorem vd_spec (hI : e.Inv opn) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots (x 2 - BitVec.ofNat 64 (8 * ppW n)) (ppW n) -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pSt (x 10) src bs s e ls -∗ nestAt (x 10) n -∗ tlAt s tb -∗ vdK x f Φ fa src bs s e opn ls n tb -∗
      WP (AExpr.run ⟨&var_declaration#64, x, f⟩) {{ Φ }}

end vd

end SafeJIT.Sep
