import SafeJIT.Holds
import SafeJIT.Sep.Intf.ToStrEnt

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
omit HG in
/-- Carve `n` bytes at offset `i` out of a range, to be replaced by any `n` bytes. -/
theorem bytesQ_mid {dq : DFrac} {p : Perm} (bs : List Byte) (i n : Nat) (a : Addr)
    (h : i + n ≤ bs.length) :
    bytesQ a dq p bs ⊢ bytesQ (a + BitVec.ofNat 64 i) dq p ((bs.drop i).take n) ∗
      ∀ ds, ⌜ds.length = n⌝ -∗ bytesQ (a + BitVec.ofNat 64 i) dq p ds -∗
        bytesQ a dq p (bs.take i ++ ds ++ bs.drop (i + n)) := by
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_split bs i a).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_split (bs.drop i) n _).1 $$ H2
  rw [show min i bs.length = i by omega]
  iframe H2
  iintro %ds %hds H
  iapply (bytesQ_append _ _ a).2
  isplitl [H1 H]
  · iapply (bytesQ_append _ _ a).2
    iframe H1
    rw [List.length_take, show min i bs.length = i by omega]
    iexact H
  · rw [List.drop_drop, List.length_append, List.length_take, hds, show min i bs.length = i by omega]
    simp only [List.length_drop, show min n (bs.length - i) = n by omega]
    rw [show a + BitVec.ofNat 64 i + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (i + n) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega]
    iexact H3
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
