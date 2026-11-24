import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.BinopE
import SafeJIT.Sep.Model.BinopS

/-! The interface of `SafeJIT.Sep.BinopS`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

omit HG in
theorem rtCtx_open {pm : Perm} : rtCtx pm ⊢ ⌜pm.r = true⌝ ∗ fmtRo pm ∗ rtRo pm ∗ roImg pm := by
  unfold rtCtx
  iintro ⟨%h, -, #HF, #HR, -, HI⟩
  isplitr; · ipureintro; exact h
  isplitl []; · iexact HF
  isplitl []; · iexact HR
  iexact HI
theorem rtWorld_open : rtWorld ⊣⊢ ∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗
    bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld := .rfl
section bo
variable {x f : Nat → BitVec 64} {nj : Nat} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 8 * boW nj ≤ (x 2).toNat)
include hx0 hgp hsp hsl

/-- String concatenation: `to_string` both sides, then a fresh string with both contents. -/
spec_theorem bo_cat {y g : Nat → BitVec 64} (hnj : nj ≤ 1000) (hy : BO x y) (hg : FKeep f g)
    (h9 : y 9 = x 12) (h10 : y 10 = x 11) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ valOk (x 11) -∗ □ valOk (x 12) -∗ boM x f nj Φ -∗
      WP (AExpr.run ⟨&rt_binop+0x454#64, y, g⟩) {{ Φ }}

end bo

end SafeJIT.Sep
