import SafeJIT.Holds
import SafeJIT.Sep.Intf.GcDrain

/-! The interface of `SafeJIT.Sep.GcSweep`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]

omit G HG in
/-- Split the entries of the keys `L` off a map. -/
theorem bigSepM_list {Φ : Addr → Kind → IP} {M0 : MemF Kind} : ∀ (L : List Addr) (M : MemF Kind),
    L.Nodup → (∀ q ∈ L, get? M q = get? M0 q ∧ ∃ k, get? M0 q = some k) →
    (([∗map] p ↦ k ∈ M, Φ p k) ⊣⊢ ([∗list] q ∈ L, ∃ k, ⌜get? M0 q = some k⌝ ∗ Φ q k) ∗
      [∗map] p ↦ k ∈ PartialMap.filter (fun p _ => decide (p ∉ L)) M, Φ p k)
  | [], M, _, _ => by
    refine (BigSepM.bigSepM_eqv_of_perm ?_).trans emp_sep.symm
    intro q; simp [LawfulPartialMap.get?_filter]
  | p :: L, M, hn, hL => by
    obtain ⟨hp, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨hMp, k, hk⟩ := hL p List.mem_cons_self
    have ih := bigSepM_list (Φ := Φ) (M0 := M0) L (PartialMap.delete M p) hn (fun q hq => by
      have hqp : p ≠ q := fun h => hp (h ▸ hq)
      refine ⟨?_, (hL q (List.mem_cons_of_mem _ hq)).2⟩
      rw [LawfulPartialMap.get?_delete, if_neg hqp]; exact (hL q (List.mem_cons_of_mem _ hq)).1)
    refine (BigSepM.bigSepM_delete (hMp.trans hk)).trans ?_
    refine (sep_congr .rfl ih).trans ?_
    refine sep_assoc.symm.trans (sep_congr ?_ (BigSepM.bigSepM_eqv_of_perm ?_))
    · constructor
      · iintro ⟨H, Hs⟩; isplitl [H]
        · iexists k; iframe H; ipureintro; exact hk
        · iexact Hs
      · iintro ⟨⟨%k', %hk', H⟩, Hs⟩
        rw [hk] at hk'; cases hk'
        iframe H Hs
    · intro q
      simp only [LawfulPartialMap.get?_filter, LawfulPartialMap.get?_delete, List.mem_cons, not_or]
      by_cases h : p = q
      · subst h; simp
      · simp [h, Ne.symm h]
/-! ## Turning a dead object back into `malloc` blocks -/

/-! ## The kept objects -/

/-- A collectible entry of `M` with the GC header `H p`. -/
abbrev collE (M : MemF Kind) (H : Addr → BitVec 64) (S : List Addr) (p : Addr) : IP :=
  iprop(∃ k, ⌜get? M p = some k ∧ k.Coll⌝ ∗ mEnt M H S [] none p k)
/-! ## The sweep loop -/

/-- The kept objects of `L` after marking `S`. -/
abbrev keptL (L S : List Addr) : List Addr := L.filter (fun p => decide (p ∈ S))
omit HG in
theorem allocW_eq : allocW ⊣⊢ ∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv := .rfl
abbrev swR : List Nat := 1 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved
/-- The sweep's result: the kept objects, linked up. -/
abbrev swDone (M : MemF Kind) (L S : List Addr) : IP :=
  iprop(ptsN gcObjsA (.own 1) rwPerm 8 (gcHead (keptL L S)) ∗
    ([∗list] q ∈ keptL L S, collE M (gcNext (keptL L S)) S q) ∗
    [∗map] p ↦ k ∈ PartialMap.filter (fun p _ => decide (p ∉ L)) M, mEnt M (mhdr L S) S [] none p k)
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
