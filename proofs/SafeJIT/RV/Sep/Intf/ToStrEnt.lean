import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.ToStrNum

/-! The interface of `SafeJIT.Sep.ToStrEnt`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ## `to_string`'s dispatch -/

macro "pcd" : tactic => `(tactic| (first | rw [if_pos (by decide)] | rw [if_neg (by decide)] | rw [if_pos trivial]))
section ent
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

/-- `to_string` (`400084c8`), given its array case (`40008550`). -/
spec_theorem ts_entry
    (harr : ∀ {y g : Nat → BitVec 64}, TS x y → FAgS f g → y 8 = x 10 &&& ptrMask →
      ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ objAt (y 8) .arr -∗ tsM x f nj Φ -∗
        WP (AExpr.run ⟨&to_string+0x220#64, y, g⟩) {{ Φ }}) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj) -∗
      rtWorld -∗ joinSt nj -∗ tsK x f nj Φ -∗ WP (AExpr.run ⟨&to_string#64, x, f⟩) {{ Φ }}

end ent
end SafeJIT.Sep
