import SafeJIT.Holds
import SafeJIT.Sep.Intf.Globals

/-! The interface of `SafeJIT.Sep.PropIndex`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- The continuation of `prop_index`: an interned property. -/
abbrev pixK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' (i : Nat), ⌜Clobbers x x' callerSaved ∧ x' 10 = BitVec.ofNat 64 i⌝ -∗ □ propName i -∗
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW -∗ propsInv -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})
section pi
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * giW ≤ (x 2).toNat)

include hx0 hgp hsp hsl in
/-- `prop_index(name)` (`4000a9ac`): the index of the property `name`, interned if new. -/
spec_theorem prop_index_spec :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW -∗ propsInv -∗
      rtWorld -∗ pixK x f Φ -∗ WP (AExpr.run ⟨&prop_index#64, x, f⟩) {{ Φ }}

end pi

/-- `vm_stack` and `vm_stack_end` before `vm_init`. -/
def vmVars : IP := iprop(∃ a b : BitVec 64, ptsN &vm_stack#64 (.own 1) rwPerm 8 a ∗
  ptsN &vm_stack_end#64 (.own 1) rwPerm 8 b)
/-- The interpreter's value stack: `vm_stack = p`, `vm_stack_end = p + 8 MiB`, and the block. -/
def vmStackIs (p : Addr) : IP := iprop(ptsN &vm_stack#64 (.own 1) rwPerm 8 p ∗
  ptsN &vm_stack_end#64 (.own 1) rwPerm 8 (p + 0x800000#64) ∗ mblock p 0x800000 (List.replicate 0x800000 0))
/-- `vm_init`'s stack: its own frame and `install_natives`'. -/
def viW : Nat := inW + 2
section vminit
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * viW ≤ (x 2).toNat)

include hx0 hgp hsp hsl in
/-- `vm_init()`: allocate the value stack, install the natives and intern `"length"`. -/
spec_theorem vm_init_spec :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * viW)) viW -∗ vmVars -∗ globalsInv -∗
      rtWorld -∗ (∀ x' p, ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * viW)) viW -∗
        vmStackIs p -∗ globalsInv -∗ rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&vm_init#64, x, f⟩) {{ Φ }}

end vminit

end SafeJIT.Sep
