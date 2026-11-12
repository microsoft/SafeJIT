/-
The end of a collection: the swept heap moves to a fresh ghost map that only holds the marked
collectible objects and the immortal ones.
-/
import JuicySteak.Sep.GcSweep

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

section
variable [HG : HeapGS]

/-- The heap's ghost map (pinned to `HG`, as several `HeapGS` are in scope below). -/
abbrev hAuth (M : MemF Kind) : IP := iprop(HG.γh ↪●MAP M)
/-- A retired heap ghost map. -/
abbrev hAuthD (M : MemF Kind) : IP := iprop(HG.γh ↪●MAP{.discard} M)

omit G in
theorem tyIs_lookup {M : MemF Kind} {p : Addr} {k : Kind} :
    hAuthD M ⊢ tyIs p k -∗ ⌜get? M p = some k⌝ := by
  iintro H1 H2; unfold tyIs; iapply ghost_map_lookup $$ H1 H2
end

section
variable {HG HG' : HeapGS} {M : MemF Kind} {L FS S : List Addr}

/-- The objects of `HG` that survive into `HG'`: the marked ones and the non-collectible ones. -/
abbrev epK (M : MemF Kind) (S : List Addr) (HG HG' : HeapGS) : IP :=
  iprop(□ ∀ (p : Addr) (k : Kind), tyIs (HG := HG) p k -∗ ⌜get? M p = some k → k.Coll → p ∈ S⌝ -∗
    tyIs (HG := HG') p k)

theorem epK_valOk {v : BitVec 64} (hv : MarkedV M S v) :
    epK M S HG HG' ⊢ valOk (HG := HG) v -∗ valOk (HG := HG') v := by
  iintro #T Hv
  unfold valOk objAt
  icases Hv with (%h | %h | ⟨%k, %ht, %hp, Ht, Hr⟩)
  · ileft; ipureintro; exact h
  · iright; ileft; ipureintro; exact h
  · iright; iright; iexists k; isplitr; · ipureintro; exact ht
    isplitr; · ipureintro; exact hp
    isplitl [Ht]
    · iapply T $$ %_ %k Ht; ipureintro; exact fun hk hc => hv ht k hk hc
    iexact Hr

theorem epK_vals {vs : List (BitVec 64)} (hv : ∀ v ∈ vs, MarkedV M S v) :
    epK M S HG HG' ⊢ ([∗list] v ∈ vs, valOk (HG := HG) v) -∗ [∗list] v ∈ vs, valOk (HG := HG') v := by
  iintro #T H
  iapply BigSepL.bigSepL_impl $$ H
  iintro !> %i %x %h Hx
  iapply epK_valOk (hv x (List.mem_of_getElem? h)) $$ T Hx

theorem vstk_epK : ∀ (vs : List (BitVec 64)) (a : Addr), (∀ v ∈ vs, MarkedV M S v) →
    epK M S HG HG' ⊢ vstk (HG := HG) a vs -∗ vstk (HG := HG') a vs
  | [], _, _ => by simp only [vstk]; iintro - H; iexact H
  | v :: vs, a, hv => by
    simp only [vstk]
    iintro #T ⟨H, #Hv, Hs⟩
    iframe H
    isplitr
    · ihave #Hv' := epK_valOk (hv v List.mem_cons_self) $$ T Hv
      iexact Hv'
    iapply vstk_epK vs (a + 8) (fun w h => hv w (List.mem_cons_of_mem _ h)) $$ T Hs

/-- A heap entry after marking `S`, in the new epoch. -/
theorem mEnt_epoch {H N : Addr → BitVec 64} {p : Addr} {k : Kind}
    (hS : k.Coll → p ∈ S) (hH : k.Coll → H p = N p)
    (hfn : ∀ fi, k = .fn fi → ∀ v ∈ fi.consts, MarkedV M S v) :
    epK M S HG HG' ⊢ mEnt (HG := HG) M H S [] none p k -∗ heapEnt (HG := HG') [] N p k := by
  iintro #T H
  unfold mEnt heapEnt
  icases H with ⟨Hr, Hm, Hb, Hk⟩
  simp only [List.count_nil, hpow]
  iframe Hr Hm
  cases k with
  | arr =>
    rw [← hH trivial]; iframe Hk
    unfold mBody objBody arrBody
    icases Hb with (%h | ⟨%vs, Hraw, Hv, %hm⟩)
    · cases h
    iexists vs; iframe Hraw
    iapply epK_vals (hm (hS trivial) List.not_mem_nil) $$ T Hv
  | obj =>
    rw [← hH trivial]; iframe Hk
    unfold mBody objBody objBodyO
    icases Hb with (%h | ⟨%sh, %ns, %vs, Hraw, Hs, Hv, %hm⟩)
    · cases h
    iexists sh, ns, vs; iframe Hraw Hs
    iapply epK_vals (hm (hS trivial) List.not_mem_nil) $$ T Hv
  | str cs => rw [← hH trivial]; iframe Hk; unfold mBody objBody; iexact Hb
  | nat =>
    simp only [mBody, objBody]
    isplitl [Hb]; · iexact Hb
    simp only [gcBlk]; iempintro
  | fn fi =>
    simp only [mBody, objBody, fnBody]
    isplitl [Hb]; rotate_left; · simp only [gcBlk]; iempintro
    icases Hb with ⟨⟨%fb, %calls, %loops, %deopts, %j, %nj, %h, Hfb, Hc, Hl, Hd, Hj, Hjo, Hn, #Hcs⟩, Hi⟩
    isplitr [Hi]; rotate_left; · iexact Hi
    iexists fb, calls, loops, deopts, j, nj; iframe
    isplitr; · ipureintro; exact h
    imodintro; iapply epK_vals (hfn fi rfl) $$ T Hcs

omit G in
/-- The epoch transfer of a collection that marked the roots `R`, the constants of all
functions and everything reachable from them. -/
theorem epK_epT {R : List (BitVec 64)} (hok : GcOk M L FS)
    (hfs : ∀ g ∈ FS, ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S v)
    (hR : ∀ v ∈ R, MarkedV M S v) :
    ⊢ □ hAuthD (HG := HG) M -∗ epK M S HG HG' -∗ epT HG HG' R := by
  iintro #Hold #T
  unfold epT
  iintro !> %p %k #Ht Hc
  ihave %h := tyIs_lookup (HG := HG) $$ Hold Ht
  iapply T $$ %p %k Ht
  icases Hc with (%hc | ⟨%q, %fi, %hq, #Hq⟩)
  · ipureintro
    intro _ hcl
    rcases hc with hi | ⟨v, hv, ht, rfl⟩
    · exact (Kind.not_coll_imm hcl hi).elim
    · exact hR v hv ht k h hcl
  · ihave %hq' := tyIs_lookup (HG := HG) $$ Hold Hq
    ipureintro
    intro _ hcl
    obtain ⟨v, hv, ht, rfl⟩ := hq
    exact hfs q (hok.2.2.1 q fi hq') fi hq' v hv ht k h hcl

/-- The objects a collection keeps. -/
abbrev keepM (M : MemF Kind) (L S : List Addr) : MemF Kind :=
  PartialMap.filter (fun p _ => decide (p ∉ L ∨ p ∈ S)) M

omit G in
theorem keepM_get {p : Addr} {k : Kind} :
    get? (keepM M L S) p = some k ↔ get? M p = some k ∧ (p ∉ L ∨ p ∈ S) := by
  rw [LawfulPartialMap.get?_filter]
  cases get? M p <;> simp [and_comm]

omit G in
theorem keepM_ok (hok : GcOk M L FS) : GcOk (keepM M L S) (keptL L S) FS := by
  refine ⟨hok.1.filter _, fun p => ?_, fun p fi h => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simp only [keptL, List.mem_filter, decide_eq_true_eq, keepM_get]
    constructor
    · rintro ⟨hL, hS⟩
      obtain ⟨k, hk, hc⟩ := (hok.2.1 p).1 hL
      exact ⟨k, ⟨hk, .inr hS⟩, hc⟩
    · rintro ⟨k, ⟨hk, hkp⟩, hc⟩
      have hL := (hok.2.1 p).2 ⟨k, hk, hc⟩
      exact ⟨hL, hkp.resolve_left (· hL)⟩
  · exact hok.2.2.1 p fi (keepM_get.1 h).1
  · obtain ⟨fi, h⟩ := hok.2.2.2.1 p hp
    refine ⟨fi, keepM_get.2 ⟨h, .inl fun hL => ?_⟩⟩
    obtain ⟨k, hk, hc⟩ := (hok.2.1 p).1 hL
    rw [h] at hk; cases hk; exact hc
  · exact hok.2.2.2.2 p (List.mem_filter.1 hp).1

/-- The collector's globals other than `gc_objs`. -/
abbrev gcRest (FS : List Addr) : IP := iprop((∃ c, ptsN gcFnsA (.own 1) rwPerm 8 c ∗ fnReg c FS) ∗
  word8 gcCountA ∗ word8 gcLimitA ∗ word8 gcStkA ∗ word8 gcNA ∗ word8 gcCapA)

/-- **The new epoch**: the swept heap forms the heap of a fresh epoch, which keeps the marked and
the immortal objects. -/
theorem gc_epoch (hok : GcOk M L FS)
    (hfs : ∀ g ∈ FS, ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S v) :
    ⊢ hAuth (HG := HG) M -∗ swDone (HG := HG) M L S -∗ gcRest FS ==∗ ∃ HG' : HeapGS,
      heapInv (HG := HG') ∗ epK M S HG HG' ∗ □ hAuthD (HG := HG) M := by
  iintro Hauth ⟨Hg, Hl, Hrest⟩ HR
  imod (ghost_map_alloc_empty (GF := JuicyS) (K := Addr) (V := Kind) (H := MemF)) with ⟨%γ, Ha⟩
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

end JuicySteak.Sep
