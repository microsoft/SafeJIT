import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompState
import SafeJIT.Sep.Model.CompLocals

/-! The interface of `SafeJIT.Sep.CompLocals`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- `declare_local(c, name)` (`40000a4c`, on `fs` and `name`): a new local in the next slot; a
syntax error if there are too many. -/
spec_theorem declare_local_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {ls : List Loc} {nl : Nat} {name : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1488 ≤ (x 2).toNat)
    (hal : s.toNat % 8 = 0) (h10 : x 10 = s) (hn : name.length < 2 ^ 31) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ (x 11) .discard rwPerm name -∗ cpVarsF fa -∗
      slots (x 2 - 1488) 186 -∗ rtWorld -∗ lcAt s ls nl -∗
      (∀ x' d, ⌜Clobbers x x' callerSaved ∧ x' 10 = BitVec.ofNat 64 nl⌝ -∗ slots (x 2 - 1488) 186 -∗
        rtWorld -∗ cpVarsF fa -∗ lcAt s (ls ++ [⟨x 11, name, nl, d⟩]) (nl + 1) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&declare_local#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
