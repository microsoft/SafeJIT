/-
Heap epochs.  A garbage collection ends an *epoch*: it frees unreachable objects, so the
persistent facts of the old epoch (`objAt`, `valOk` under the old `HeapGS`) no longer describe the
heap.  The new epoch has its own `HeapGS`, and `epT` transfers to it what the collector kept: the
objects of the roots, the immortal functions and natives, and the functions' constants.
-/
import JuicySteak.Sep.PropIndex

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

/-- `p` is the object of one of the values `R`. -/
def RootP (R : List (BitVec 64)) (p : Addr) : Prop :=
  ∃ v ∈ R, v >>> 48 = 0xFFFC#64 ∧ v &&& ptrMask = p

/-- Functions and natives are immortal. -/
def Kind.Imm : Kind → Prop
  | .fn _ => True
  | .nat => True
  | _ => False

/-- The epoch `HG'` follows `HG` with the roots `R`: it kept the objects of `R`, all functions and
natives, and the constants of functions. -/
def epT (HG HG' : HeapGS) (R : List (BitVec 64)) : IP := iprop(□ ∀ (p : Addr) (k : Kind),
  tyIs (HG := HG) p k -∗
    (⌜k.Imm ∨ RootP R p⌝ ∨ ∃ (q : Addr) (fi : FnInfo), ⌜RootP fi.consts p⌝ ∗ tyIs (HG := HG) q (.fn fi)) -∗
    tyIs (HG := HG') p k)

instance {HG HG' R} : Persistent (epT HG HG' R) := by unfold epT; infer_instance

section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}

omit G in
theorem epT_refl : ⊢ epT HG HG R := by
  unfold epT; iintro !> %p %k Ht -; iexact Ht

omit G in
theorem epT_mono (h : ∀ v ∈ R, v ∈ R') : epT HG HG' R' ⊢ epT HG HG' R := by
  unfold epT
  iintro #T !> %p %k Ht Hc
  iapply T $$ %p %k Ht
  icases Hc with (%hc | Hc)
  · ileft; ipureintro
    rcases hc with hc | ⟨v, hv, hc⟩
    · exact .inl hc
    · exact .inr ⟨v, h v hv, hc⟩
  · iright; iexact Hc

omit G in
theorem epT_trans : epT HG HG' R ⊢ epT HG' HG'' R -∗ epT HG HG'' R := by
  unfold epT
  iintro #T1 #T2 !> %p %k #Ht Hc
  icases Hc with (%hc | ⟨%q, %fi, %hq, #Hq⟩)
  · ihave Hc : ⌜k.Imm ∨ RootP R p⌝ ∨ ∃ (q : Addr) (fi : FnInfo), ⌜RootP fi.consts p⌝ ∗
        tyIs (HG := HG) q (.fn fi) $$ []
    · ileft; ipureintro; exact hc
    ihave #Ht' := T1 $$ %p %k Ht Hc
    iapply T2 $$ %p %k Ht'; ileft; ipureintro; exact hc
  · ihave Hc : ⌜k.Imm ∨ RootP R p⌝ ∨ ∃ (q : Addr) (fi : FnInfo), ⌜RootP fi.consts p⌝ ∗
        tyIs (HG := HG) q (.fn fi) $$ []
    · iright; iexists q, fi; isplitr; · ipureintro; exact hq
      iexact Hq
    ihave #Ht' := T1 $$ %p %k Ht Hc
    iapply T2 $$ %p %k Ht'
    iright; iexists q, fi; isplitr; · ipureintro; exact hq
    iapply T1 $$ %q %(.fn fi) Hq; ileft; ipureintro; exact .inl trivial

theorem epT_fn {p : Addr} {fi : FnInfo} :
    epT HG HG' R ⊢ objAt (HG := HG) p (.fn fi) -∗ objAt (HG := HG') p (.fn fi) := by
  unfold epT objAt
  iintro #T ⟨%hp, #Ht, #Hr⟩
  isplitr; · ipureintro; exact hp
  isplitl []
  · iapply T $$ %p %(.fn fi) Ht; ileft; ipureintro; exact .inl trivial
  · iexact Hr

theorem epT_objAt {p : Addr} {k : Kind} (hR : RootP R p) :
    epT HG HG' R ⊢ objAt (HG := HG) p k -∗ objAt (HG := HG') p k := by
  unfold epT objAt
  iintro #T ⟨%hp, #Ht, #Hr⟩
  isplitr; · ipureintro; exact hp
  isplitl []
  · iapply T $$ %p %k Ht; ileft; ipureintro; exact .inr hR
  · iexact Hr

theorem epT_valOk {v : BitVec 64} (hv : v ∈ R) :
    epT HG HG' R ⊢ valOk (HG := HG) v -∗ valOk (HG := HG') v := by
  iintro #T Hv
  unfold valOk
  icases Hv with (%h | %h | ⟨%k, %ht, Ho⟩)
  · ileft; ipureintro; exact h
  · iright; ileft; ipureintro; exact h
  · iright; iright; iexists k; isplitr; · ipureintro; exact ht
    iapply epT_objAt ⟨v, hv, ht, rfl⟩ $$ T Ho

theorem epT_vals {vs : List (BitVec 64)} (hv : ∀ v ∈ vs, v ∈ R) :
    epT HG HG' R ⊢ (□ [∗list] v ∈ vs, valOk (HG := HG) v) -∗ □ [∗list] v ∈ vs, valOk (HG := HG') v := by
  iintro #T #H
  imodintro
  iapply BigSepL.bigSepL_impl $$ H
  iintro !> %i %x %h Hx
  iapply epT_valOk (hv x (List.mem_of_getElem? h)) $$ T Hx

theorem epT_const {q : Addr} {fi : FnInfo} {w : BitVec 64} (hw : w ∈ fi.consts) :
    epT HG HG' R ⊢ objAt (HG := HG) q (.fn fi) -∗ valOk (HG := HG) w -∗ valOk (HG := HG') w := by
  iintro #T #Ho Hw
  unfold valOk
  icases Hw with (%h | %h | ⟨%k, %ht, Hw⟩)
  · ileft; ipureintro; exact h
  · iright; ileft; ipureintro; exact h
  · unfold objAt
    icases Hw with ⟨%hp, #Ht, #Hr⟩
    icases Ho with ⟨-, #Hq, -⟩
    unfold epT
    ihave Hc : ⌜k.Imm ∨ RootP R (w &&& ptrMask)⌝ ∨ ∃ (q : Addr) (fi : FnInfo),
        ⌜RootP fi.consts (w &&& ptrMask)⌝ ∗ tyIs (HG := HG) q (.fn fi) $$ []
    · iright; iexists q, fi; isplitr
      · ipureintro; exact ⟨w, hw, ht, rfl⟩
      iexact Hq
    ihave #Ht' := T $$ %(w &&& ptrMask) %k Ht Hc
    iright; iright; iexists k; isplitr; · ipureintro; exact ht
    isplitr; · ipureintro; exact hp
    isplitl []; · iexact Ht'
    iexact Hr

/-- The constants of a function survive. -/
theorem epT_consts {q : Addr} {fi : FnInfo} :
    epT HG HG' R ⊢ objAt (HG := HG) q (.fn fi) -∗ (□ [∗list] v ∈ fi.consts, valOk (HG := HG) v) -∗
      □ [∗list] v ∈ fi.consts, valOk (HG := HG') v := by
  iintro #T #Ho #H
  imodintro
  iapply BigSepL.bigSepL_impl $$ H
  iintro !> %i %x %h Hx
  iapply epT_const (List.mem_of_getElem? h) $$ T Ho Hx

end

/-! ## The no-op collector

For now no object is ever freed: an epoch ends by moving the whole heap to a fresh ghost map,
retiring the old one. -/

section
variable {HG HG' : HeapGS}

/-- All objects survive into `HG'`. -/
abbrev epAll (HG HG' : HeapGS) : IP :=
  iprop(□ ∀ (p : Addr) (k : Kind), tyIs (HG := HG) p k -∗ tyIs (HG := HG') p k)

theorem epAll_valOk {v : BitVec 64} : epAll HG HG' ⊢ valOk (HG := HG) v -∗ valOk (HG := HG') v := by
  iintro #T Hv
  unfold valOk objAt
  icases Hv with (%h | %h | ⟨%k, %ht, %hp, Ht, Hr⟩)
  · ileft; ipureintro; exact h
  · iright; ileft; ipureintro; exact h
  · iright; iright; iexists k; isplitr; · ipureintro; exact ht
    isplitr; · ipureintro; exact hp
    isplitl [Ht]; · iapply T $$ %_ %k Ht
    iexact Hr

theorem epAll_vals {vs : List (BitVec 64)} :
    epAll HG HG' ⊢ ([∗list] v ∈ vs, valOk (HG := HG) v) -∗ [∗list] v ∈ vs, valOk (HG := HG') v := by
  iintro #T H
  iapply BigSepL.bigSepL_impl $$ H
  iintro !> %i %x - Hx
  iapply epAll_valOk $$ T Hx

theorem epAll_epT {R : List (BitVec 64)} : epAll HG HG' ⊢ epT HG HG' R := by
  unfold epT; iintro #T !> %p %k Ht -; iapply T $$ %p %k Ht

theorem heapEnt_epoch {N : Addr → BitVec 64} {p : Addr} {k : Kind} :
    epAll HG HG' ⊢ heapEnt (HG := HG) [] N p k -∗ heapEnt (HG := HG') [] N p k := by
  iintro #T H
  unfold heapEnt
  icases H with ⟨Hr, Hm, Hb, Hk⟩
  iframe Hr Hm Hk
  cases k with
  | arr =>
    unfold objBody arrBody
    icases Hb with ⟨%vs, Hraw, Hv⟩
    iexists vs; iframe Hraw
    iapply epAll_vals $$ T Hv
  | fn fi =>
    unfold objBody fnBody
    icases Hb with ⟨⟨%fb, %calls, %loops, %deopts, %j, %nj, %h, Hfb, Hc, Hl, Hd, Hj, Hjo, Hn, #Hcs⟩, Hi⟩
    isplitr [Hi]; rotate_left; · iexact Hi
    iexists fb, calls, loops, deopts, j, nj; iframe
    isplitr; · ipureintro; exact h
    imodintro; iapply epAll_vals $$ T Hcs
  | str cs => unfold objBody; iexact Hb
  | nat => unfold objBody; iexact Hb
  | obj =>
    unfold objBody objBodyO
    icases Hb with ⟨%sh, %ns, %vs, Hraw, Hs, Hv⟩
    iexists sh, ns, vs; iframe Hraw Hs
    iapply epAll_vals $$ T Hv

instance {γ : GName} {m : MemF Kind} :
    Persistent (PROP := IProp JuicyS) (γ ↪●MAP{.discard} m) := by
  unfold ghost_map_auth
  have : CMRA.CoreId (HeapView.Auth (K := Addr) (V := Agree (DiscreteO Kind)) (H := MemF) .discard
      (Std.PartialMap.map (fun x => toAgree ⟨x⟩) m)) := by
    unfold HeapView.Auth; infer_instance
  infer_instance

/-- The no-op collector: the heap and the globals move to a fresh epoch, keeping every object. -/
theorem heap_epoch : ⊢ heapInv (HG := HG) -∗ globalsInv (HG := HG) ==∗
    ∃ HG' : HeapGS, heapInv (HG := HG') ∗ globalsInv (HG := HG') ∗ epAll HG HG' := by
  unfold heapInv heapL gcSt
  iintro ⟨%M, %L, %FS, Hauth, Hm, %hok, HgS⟩ Hg
  imod (ghost_map_alloc_empty (GF := JuicyS) (K := Addr) (V := Kind) (H := MemF)) with ⟨%γ, Ha⟩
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

end JuicySteak.Sep
