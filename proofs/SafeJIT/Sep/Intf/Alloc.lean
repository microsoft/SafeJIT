import SafeJIT.Holds
import SafeJIT.Sep.Intf.Malloc
import SafeJIT.Sep.Intf.Spec

/-! The interface of `SafeJIT.Sep.Alloc`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- Something `free` accepts at `p`. -/
abbrev freeable (p : Addr) : IP := iprop(∃ (n : Nat) (bs : List Byte), ⌜p = 0⌝ ∨ mblock p n bs)
theorem mblock_freeable {p : Addr} {n : Nat} {bs : List Byte} : mblock p n bs ⊢ freeable p := by
  iintro H; iexists n, bs; iright; iexact H
/-- `free(p)` for anything `freeable`. -/
spec_theorem free_any {x f : Nat → BitVec 64} {Φ : Byte → IP} (hx0 : x 0 = 0) :
    ⊢ textCode -∗ allocInv -∗ freeable (x 10) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ allocInv -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&free#64, x, f⟩) {{ Φ }}

/-- `realloc(p, n)` for a block `p` holding `bs` (or `p = 0`): returns `0` or `p` itself
if `n` fits (keeping the old block), or a fresh block holding `bs` padded with zeros (freeing
the old one). -/
spec_theorem realloc_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (bs : List Byte) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ allocInv -∗ slots (x 2 - 80) 10 -∗
      (⌜x 10 = 0 ∧ bs = []⌝ ∨ mblock (x 10) bs.length bs) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗
        ((⌜x' 10 = 0⌝ ∨ ⌜x' 10 = x 10 ∧ (x 11).toNat ≤ bs.length⌝) ∗
            (⌜x 10 = 0 ∧ bs = []⌝ ∨ mblock (x 10) bs.length bs) ∨
          mblock (x' 10) (x 11).toNat (bs ++ List.replicate ((x 11).toNat - bs.length) 0)) -∗
        allocInv -∗ slots (x 2 - 80) 10 -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&realloc#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
