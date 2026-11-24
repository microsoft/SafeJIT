import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.ToStrEnt
import SafeJIT.Sep.Model.ToStrArr

/-! The interface of `SafeJIT.Sep.ToStrArr`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ## `to_string`'s array join -/

/-- Open the heap at the array `a`, inside the runtime's world. -/
theorem rtWorld_arr {a : Addr} :
    ⊢ objAt a .arr -∗ rtWorld -∗ ∃ vs, arrRaw a vs ∗ ([∗list] v ∈ vs, valOk v) ∗ (arrBody a -∗ rtWorld) := by
  iintro #Ho HW
  unfold objAt
  icases Ho with ⟨-, #Hty, -⟩
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
  ihave ⟨%vs, Hr, Hvs⟩ := (show objBody a .arr ⊢ iprop(∃ vs, arrRaw a vs ∗ [∗list] v ∈ vs, valOk v)
    from .rfl) $$ Hb
  iexists vs; iframe Hr Hvs
  iintro Hb
  ihave HH := Hcl $$ [Hb]
  · unfold objBody; iexact Hb
  unfold rtWorld; iexists os; iframe
/-- `to_string`'s specification at join depth `nj`. -/
def tsSpec (nj : Nat) (pm : Perm) : Prop :=
  ∀ (x f : Nat → BitVec 64) (Φ : Byte → IP), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 →
    8 * tsW nj ≤ (x 2).toNat →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * tsW nj)) (tsW nj) -∗
      rtWorld -∗ joinSt nj -∗ tsK x f nj Φ -∗ WP (AExpr.run ⟨&to_string#64, x, f⟩) {{ Φ }}
section aj
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

end aj

section arr
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * tsW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

end arr

/-- `to_string` (`400084c8`) at every join depth. -/
spec_theorem to_string_spec {pm : Perm} (nj : Nat) (hnj : nj ≤ 1000) : tsSpec nj pm

end SafeJIT.Sep
