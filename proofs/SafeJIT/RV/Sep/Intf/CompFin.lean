import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompStmtF
import SafeJIT.Sep.Model.CompFin

/-! The interface of `SafeJIT.Sep.CompFin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! # `finish_function`: freezing a function's code into a heap object -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]
open Em

/-- The continuation of `finish_function`: `a0` is the function object `p`, now in the heap. -/
abbrev ffK (x f : Nat → BitVec 64) (Φ : Byte → IP) (fa s p : Addr) (ls : List Loc) (nl : Nat) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FKeep f f' ∧ x' 10 = p⌝ -∗ □ valOk (objTag ||| p) -∗
    slots (x 2 - BitVec.ofNat 64 (8 * ffW)) ffW -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
    ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ ptsN (s + 8#64) (.own 1) rwPerm 8 p -∗
    lcAt s ls nl -∗ fsShell s -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- `finish_function(c)` (`40003108`): emit `return undefined`, then publish the function (and
print its bytecode if `opt.dump_bytecode` is set). -/
spec_theorem finish_function_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s p nm : Addr} {e : Em} {cs : List (BitVec 64)} {ls : List Loc} {np : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * ffW ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0)
    (hI : e.Inv []) (hn : e.nconsts = cs.length) (hnp : np ≤ e.nlocals) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ slots (x 2 - BitVec.ofNat 64 (8 * ffW)) ffW -∗
      rtWorld -∗ globalsInv -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ ptsN (s + 8#64) (.own 1) rwPerm 8 p -∗
      emAt s e -∗ csAt s cs e.nics -∗ lcAt s ls e.nlocals -∗ fnFresh p nm np -∗
      ffK x f Φ fa s p ls e.nlocals -∗
      WP (AExpr.run ⟨&finish_function#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
