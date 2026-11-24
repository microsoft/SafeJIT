/-
The end of a collection: the swept heap moves to a fresh ghost map that only holds the marked
collectible objects and the immortal ones.
-/
import SafeJIT.RV.Sep.Intf.GcSweep
import SafeJIT.Sep.Model.GcEpoch

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS]

end

section
variable {HG HG' : HeapGS} {M : MemF Kind} {L FS S : List Addr}

/-- **The new epoch**: the swept heap forms the heap of a fresh epoch, which keeps the marked and
the immortal objects. -/
theorem gc_epoch (hok : GcOk M L FS)
    (hfs : ∀ g ∈ FS, ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S v) :
    ⊢ hAuth (HG := HG) M -∗ swDone (HG := HG) M L S -∗ gcRest FS ==∗ ∃ HG' : HeapGS,
      heapInv (HG := HG') ∗ epK M S HG HG' ∗ □ hAuthD (HG := HG) M := by
  iintro Hauth ⟨Hg, Hl, Hrest⟩ HR
  imod (ghost_map_alloc_empty (GF := EngineS) (K := Addr) (V := Kind) (H := MemF)) with ⟨%γ, Ha⟩
  imod ghost_map_insert_persist_big (keepM M L S)
    ((Iris.Std.LawfulPartialMap.disjoint_empty_right _)) $$ Ha with ⟨Ha, #Hf⟩
  imod ghost_map_auth_persist $$ Hauth with #Hold
  rw [Iris.Std.LawfulPartialMap.union_empty_right]
  let HG' : HeapGS := ⟨γ⟩
  ihave #T : epK M S HG HG' $$ []
  · iintro !> %p %k Ht %hc
    ihave %h := tyIs_lookup (HG := HG) $$ Hold Ht
    have h' : get? (keepM M L S) p = some k := by
      refine keepM_get.2 ⟨h, ?_⟩
      by_cases hL : p ∈ L
      · obtain ⟨k', hk', hcl⟩ := (hok.2.1 p).1 hL
        rw [h] at hk'; cases hk'
        exact .inr (hc h hcl)
      · exact .inl hL
    simp only [tyIs]
    iapply (BigSepM.bigSepM_lookup (Φ := fun p k => iprop(γ ↪◯MAP[p]{.discard} k)) h') $$ Hf
  imodintro
  iexists HG'
  iframe T Hold
  have hok' := keepM_ok (S := S) hok
  unfold heapInv heapL gcSt
  iexists keepM M L S, keptL L S, FS
  iframe Ha HR Hg
  isplitl [Hl Hrest]; rotate_left; · ipureintro; exact hok'
  have hK : ∀ q ∈ keptL L S, get? (keepM M L S) q = get? (keepM M L S) q ∧
      ∃ k, get? (keepM M L S) q = some k := fun q hq => by
    obtain ⟨k, hk, -⟩ := (hok'.2.1 q).1 hq; exact ⟨rfl, k, hk⟩
  iapply (bigSepM_list (M0 := keepM M L S) (keptL L S) (keepM M L S) hok'.1 hK).2
  isplitl [Hl]
  · iapply BigSepL.bigSepL_impl $$ Hl
    iintro !> %i %q %hi ⟨%k, %⟨hk, hc⟩, H⟩
    have hq := List.mem_of_getElem? hi
    have hqS := (List.mem_filter.1 hq).2
    simp only [decide_eq_true_eq] at hqS
    iexists k
    isplitr; · ipureintro; exact keepM_get.2 ⟨hk, .inr hqS⟩
    iapply mEnt_epoch (fun _ => hqS) (fun _ => rfl) (fun fi h => by subst h; exact hc.elim) $$ T H
  have hperm : PartialMap.equiv (PartialMap.filter (fun p _ => decide (p ∉ keptL L S)) (keepM M L S))
      (PartialMap.filter (fun p _ => decide (p ∉ L)) M) := by
    intro p
    simp only [LawfulPartialMap.get?_filter]
    cases h : get? M p with
    | none => simp
    | some k =>
      simp only [Option.bind_some]
      by_cases hL : p ∈ L
      · by_cases hS : p ∈ S
        · have : p ∈ keptL L S := List.mem_filter.2 ⟨hL, by simpa using hS⟩
          simp [hL, this]
        · simp [hL, hS]
      · have : p ∉ keptL L S := fun h' => hL (List.mem_filter.1 h').1
        simp [hL, this]
  iapply (BigSepM.bigSepM_eqv_of_perm hperm).2
  iapply BigSepM.bigSepM_impl $$ Hrest
  iintro !> %p %k %hp H
  rw [LawfulPartialMap.get?_filter] at hp
  cases hM : get? M p with
  | none => rw [hM] at hp; cases hp
  | some k' =>
    rw [hM] at hp
    simp only [Option.bind_some] at hp
    split at hp
    · next hL =>
      cases hp
      simp only [decide_eq_true_eq] at hL
      have hnc : ¬k.Coll := fun hc => hL ((hok.2.1 p).2 ⟨k, hM, hc⟩)
      iapply mEnt_epoch (fun hc => (hnc hc).elim) (fun hc => (hnc hc).elim)
        (fun fi h => hfs p (hok.2.2.1 p fi (h ▸ hM)) fi (h ▸ hM)) $$ T H
    · cases hp

end

end SafeJIT.Sep
