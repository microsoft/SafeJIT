import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.GcDrain
import SafeJIT.Sep.Model.GcSweep

/-! The interface of `SafeJIT.Sep.GcSweep`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-! ## Turning a dead object back into `malloc` blocks -/

/-! ## The kept objects -/

/-! ## The sweep loop -/

omit HG in
theorem allocW_eq : allocW ⊣⊢ ∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv := .rfl
abbrev swR : List Nat := 1 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved
/-- The sweep at `0x40004b9c`: free the mark stack, free the dead objects and link up the live
ones. -/
spec_theorem gc_sweep {M : MemF Kind} {L FS S : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (hok : GcOk M L FS) (y : Nat → BitVec 64) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
    (hsp : (y 2).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ allocW -∗ mstkD (y 10) [] -∗ ptsN gcObjsA (.own 1) rwPerm 8 (gcHead L) -∗
      word8 (y 2 + 8#64) -∗ word8 (y 2) -∗ ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S [] none p k) -∗
      (∀ y', ⌜Clobbers y y' (10 :: swR)⌝ -∗ allocW -∗ word8 (y 2 + 8#64) -∗ word8 (y 2) -∗
        word8 gcCapA -∗ word8 gcNA -∗ word8 gcStkA -∗ swDone M L S -∗
        WP (AExpr.run ⟨0x40004c00#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004b9c#64, y, f⟩) {{ Φ }}

end SafeJIT.Sep
