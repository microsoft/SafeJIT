import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.CompPop
import SafeJIT.Sep.Model.CompConst

/-! The interface of `SafeJIT.Sep.CompConst`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- The continuation of `emit_const`. -/
abbrev ecK (x f : Nat → BitVec 64) (fa s : Addr) (e : Em) (cs : List (BitVec 64)) (val : BitVec 64)
    (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ ⌜e.sp + 1 ≤ 30000⌝ -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
    cpVarsF fa -∗ ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ csAt s (addC cs val) e.nics -∗
    emAt s ({ e with nconsts := (addC cs val).length }.emitIns Op.CONST 0 1 (Em.u16b (cs.idxOf val))) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `emit_const(c, val)` (`40000f68`), framing the inline caches. -/
spec_theorem emit_const_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {fa : Addr}
    {fn : List Byte} {s : Addr} {e : Em} {cs : List (BitVec 64)} {val : BitVec 64}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1568 ≤ (x 2).toNat)
    (hc : (x 10).toNat % 8 = 0) (hal : s.toNat % 8 = 0) (h11 : x 11 = val) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk val -∗ cpVarsF fa -∗ slots (x 2 - 1568) 196 -∗ rtWorld -∗
      ptsN (x 10 + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ csAt s cs e.nics -∗ ecK x f fa s e cs val Φ -∗
      WP (AExpr.run ⟨&emit_const#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
