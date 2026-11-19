import SafeJIT.Holds
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.GcDrain
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Intf.GcSweep`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [HG : HeapGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
omit LY J in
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
/-- A collectible entry of `M` with the GC header `H p`. -/
abbrev collE (M : MemF Kind) (H : Addr → BitVec 64) (S : List Addr) (p : Addr) : IP :=
  iprop(∃ k, ⌜get? M p = some k ∧ k.Coll⌝ ∗ mEnt M H S [] none p k)
omit LY J in
/-- The kept objects of `L` after marking `S`. -/
abbrev keptL (L S : List Addr) : List Addr := L.filter (fun p => decide (p ∈ S))
/-- The sweep's result: the kept objects, linked up. -/
abbrev swDone (M : MemF Kind) (L S : List Addr) : IP :=
  iprop(ptsN gcObjsA (.own 1) rwPerm 8 (gcHead (keptL L S)) ∗
    ([∗list] q ∈ keptL L S, collE M (gcNext (keptL L S)) S q) ∗
    [∗map] p ↦ k ∈ PartialMap.filter (fun p _ => decide (p ∉ L)) M, mEnt M (mhdr L S) S [] none p k)

end SafeJIT.Sep
