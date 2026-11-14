import SafeJIT.Holds
import SafeJIT.Sep.Intf.GcRoots

/-! The interface of `SafeJIT.Sep.GcDrain`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

/-- The mark stack holding `T` in the block `d`. -/
def mstkD (d : Addr) (T : List Addr) : IP := iprop(∃ (cap : Nat) (rest : List Byte),
  ⌜T.length ≤ cap ∧ 0 < cap⌝ ∗ ptsN gcCapA (.own 1) rwPerm 8 (BitVec.ofNat 64 cap) ∗
  ptsN gcNA (.own 1) rwPerm 8 (BitVec.ofNat 64 T.length) ∗ ptsN gcStkA (.own 1) rwPerm 8 d ∗
  mblock d (8 * cap) (wordsBytes T ++ rest))
omit HG in
theorem mstk_d {T : List Addr} : mstk T ⊣⊢ ∃ d, mstkD d T := by
  unfold mstk mstkD
  constructor
  · iintro ⟨%cap, %d, %rest, H⟩; iexists d, cap, rest; iexact H
  · iintro ⟨%d, %cap, %rest, H⟩; iexists cap, d, rest; iexact H
/-- The continuation of the drain loop: everything marked is scanned. -/
abbrev drK (M : MemF Kind) (L S0 : List Addr) (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ y' S', ⌜Clobbers x y' (1 :: 8 :: 9 :: 20 :: callerSaved) ∧ (∀ p ∈ S0, p ∈ S')⌝ -∗
    slots (x 2 - 192) 24 -∗ allocW -∗ (HG.γh ↪●MAP M) -∗
    ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S') S' [] none p k) -∗ mstkD (y' 10) [] -∗
    WP (AExpr.run ⟨0x40004b9c#64, y', f⟩) {{ Φ }})
/-- The drain loop's invariant at `pc`, with `s4 = 1` if `one`. -/
abbrev drI (M : MemF Kind) (L S0 : List Addr) (x f : Nat → BitVec 64) (Φ : Byte → IP) (pc : Addr)
    (one ne : Bool) : IP :=
  iprop(∀ y S T, ⌜Clobbers x y (1 :: 8 :: 9 :: 20 :: callerSaved) ∧ (∀ p ∈ S0, p ∈ S) ∧
      y 15 = BitVec.ofNat 64 T.length ∧ (∀ p ∈ T, get? M p = some .arr ∨ get? M p = some .obj) ∧ (one → y 20 = 1#64) ∧
      (ne → T ≠ [])⌝ -∗
    slots (x 2 - 192) 24 -∗ allocW -∗ (HG.γh ↪●MAP M) -∗
    ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S T none p k) -∗ mstkD (y 10) T -∗
    WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }})
/-- The drain loop, entered at `0x40004b34`: pop arrays off the mark stack and scan them. -/
spec_theorem gc_drain_loop {M : MemF Kind} {L FS S0 : List Addr} {x f : Nat → BitVec 64}
    {Φ : Byte → IP} {pm : Perm} (hok : GcOk M L FS) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ drK M L S0 x f Φ -∗ drI M L S0 x f Φ 0x40004b34#64 false false

end SafeJIT.Sep
