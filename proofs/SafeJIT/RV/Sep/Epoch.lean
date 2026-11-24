/-
Heap epochs.  A garbage collection ends an *epoch*: it frees unreachable objects, so the
persistent facts of the old epoch (`objAt`, `valOk` under the old `HeapGS`) no longer describe the
heap.  The new epoch has its own `HeapGS`, and `epT` transfers to it what the collector kept: the
objects of the roots, the immortal functions and natives, and the functions' constants.
-/
import SafeJIT.RV.Sep.Intf.PropIndex
import SafeJIT.Sep.Model.Epoch

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}

end

/-! ## The no-op collector

For now no object is ever freed: an epoch ends by moving the whole heap to a fresh ghost map,
retiring the old one. -/

section
variable {HG HG' : HeapGS}

/-- The no-op collector: the heap and the globals move to a fresh epoch, keeping every object. -/
theorem heap_epoch : ⊢ heapInv (HG := HG) -∗ globalsInv (HG := HG) ==∗
    ∃ HG' : HeapGS, heapInv (HG := HG') ∗ globalsInv (HG := HG') ∗ epAll HG HG' := by
  unfold heapInv heapL gcSt
  iintro ⟨%M, %L, %FS, Hauth, Hm, %hok, HgS⟩ Hg
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := Kind) (H := MemF)) with ⟨%γ, Ha⟩
  imod ghost_map_insert_persist_big M ((Iris.Std.LawfulPartialMap.disjoint_empty_right M)) $$ Ha with ⟨Ha, #Hf⟩
  imod ghost_map_auth_persist $$ Hauth with #Hold
  rw [Iris.Std.LawfulPartialMap.union_empty_right]
  let HG' : HeapGS := ⟨γ⟩
  ihave #T : epAll HG HG' $$ []
  · iintro !> %p %k Ht
    simp only [tyIs]
    ihave %h := ghost_map_lookup $$ Hold Ht
    iapply (BigSepM.bigSepM_lookup (Φ := fun p k => iprop(γ ↪◯MAP[p]{.discard} k)) h) $$ Hf
  imodintro
  iexists HG'
  isplitl [Ha Hm HgS]
  · iexists M, L, FS; iframe Ha HgS; isplitl [Hm]; rotate_left; · ipureintro; exact hok
    iapply (BigSepM.bigSepM_impl (Φ := fun p k => heapEnt (HG := HG) [] (gcNext L) p k)
      (Ψ := fun p k => heapEnt (HG := HG') [] (gcNext L) p k)) $$ Hm
    iintro !> %p %k - H
    iapply heapEnt_epoch $$ T H
  isplitl [Hg]
  · unfold globalsInv globalsAt
    icases Hg with ⟨%ns, %rest, %vals, %h, H1, H2, H3, #Hn, #Hv, HPo⟩
    iexists ns, rest, vals; iframe
    isplitr; · ipureintro; exact h
    ihave #Hv' := epAll_vals $$ T Hv
    isplitr; · imodintro; iexact Hn
    imodintro; iexact Hv'
  iexact T

end

end SafeJIT.Sep
