import SafeJIT.Holds
import SafeJIT.Sep.GcEpoch

/-! The interface of `SafeJIT.Sep.GcSpec`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

omit G HG in
theorem cl_ext {v u w : Nat → BitVec 64} {L L' : List Nat} (h1 : Clobbers v u L) (h2 : Clobbers u w L')
    (h : ∀ j ∈ L', j ∈ L) : Clobbers v w L :=
  h1.trans (h2.mono h)
/-- The native stack `gc` may use. -/
def gcW : Nat := 1024
/-- **The collector** `gc(extra, top)`: the roots are `extra`, the values `R` on the VM stack
from `vm_stack` up to `top`, the globals and the constants of all functions. It ends the heap
epoch, keeping the objects of the roots. -/
spec_theorem gc_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {E : Addr} {ob : List Byte}
    {R : List (BitVec 64)} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * gcW ≤ (x 2).toNat) (hR : (E - 0x800000#64).toNat + 8 * R.length = (x 11).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo E ob -∗ □ valOk (x 10) -∗ vstk (E - 0x800000#64) R -∗
      slots (x 2 - BitVec.ofNat 64 (8 * gcW)) gcW -∗ rtWorld -∗ globalsInv -∗
      (∀ (HG' : HeapGS) (x' f' : Nat → BitVec 64), ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗
        epT HG HG' (x 10 :: R) -∗ vstk (HG := HG') (E - 0x800000#64) R -∗
        slots (x 2 - BitVec.ofNat 64 (8 * gcW)) gcW -∗ rtWorld (HG := HG') -∗
        globalsInv (HG := HG') -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gc#64, x, f⟩) {{ Φ }}

end SafeJIT.Sep
