import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.Heap
import SafeJIT.Sep.Model.Array

/-! The interface of `SafeJIT.Sep.Array`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! Arrays in separation logic: `array_new` (`400080dc`) and `rt_new_array` (`40009f48`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [HG : HeapGS]

/-- The continuation of `array_new`: the new array's raw parts, not yet in the heap. -/
abbrev arrNK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
    ⌜(x' 10).toNat % 16 = 0 ∧ 16 ≤ (x' 10).toNat ∧ (x' 10).toNat < 2 ^ 47⌝ -∗
    ptsN (x' 10) (.own 1) rwPerm 4 1#32 -∗
    arrRaw (x' 10) (List.replicate (x 10).toNat undefV) -∗ newBlk (x' 10) .arr -∗ slots (x 2 - 160) 20 -∗
    rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `array_new(len)` (`400080dc`): a fresh array of `len` `undefined`s. -/
spec_theorem array_new_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 160 ≤ (x 2).toNat)
    (hlen : (x 10).toNat ≤ 100000000) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 160) 20 -∗ rtWorld -∗ arrNK x f Φ -∗
      WP (AExpr.run ⟨&array_new#64, x, f⟩) {{ Φ }}

theorem rtCtx_text {pm : Perm} : rtCtx pm ⊢ textCode := by
  unfold rtCtx; iintro ⟨_, H, -⟩; iexact H
theorem rtCtx_pm {pm : Perm} : rtCtx pm ⊢ ⌜pm.r = true⌝ := by
  unfold rtCtx; iintro ⟨H, -⟩; iexact H
/-- The continuation of `rt_new_array`. -/
abbrev newArrK (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (vs : List (BitVec 64)) (Φ : Byte → IP) : IP :=
  iprop(∀ x' p, ⌜Clobbers x x' callerSaved⌝ -∗ ⌜x' 10 = objTag ||| p⌝ -∗ objAt p .arr -∗
    bytesQ (x 10) dq ps (wordsBytes vs) -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
/-- `rt_new_array(elems, n)` (`40009f48`): a new array holding the `n` valid values at `elems`. -/
spec_theorem rt_new_array_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm ps : Perm} {dq : DFrac}
    {vs : List (BitVec 64)}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 192 ≤ (x 2).toNat)
    (hps : ps.r = true) (hN : vs.length ≤ 100000000) (hn : x 11 = BitVec.ofNat 64 vs.length) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗
      bytesQ (x 10) dq ps (wordsBytes vs) -∗ newArrK x f dq ps vs Φ -∗
      WP (AExpr.run ⟨&rt_new_array#64, x, f⟩) {{ Φ }}

end heap

end SafeJIT.Sep
