import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.PropIndex
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.Epoch`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

omit LY J in
/-- `p` is the object of one of the values `R`. -/
def RootP (R : List (BitVec 64)) (p : Addr) : Prop :=
  ∃ v ∈ R, v >>> 48 = 0xFFFC#64 ∧ v &&& ptrMask = p
omit LY J in
/-- Functions and natives are immortal. -/
def Kind.Imm : Kind → Prop
  | .fn _ => True
  | .nat => True
  | _ => False
omit LY J in
/-- The epoch `HG'` follows `HG` with the roots `R`: it kept the objects of `R`, all functions and
natives, and the constants of functions. -/
def epT (HG HG' : HeapGS) (R : List (BitVec 64)) : IP := iprop(□ ∀ (p : Addr) (k : Kind),
  tyIs (HG := HG) p k -∗
    (⌜k.Imm ∨ RootP R p⌝ ∨ ∃ (q : Addr) (fi : FnInfo), ⌜RootP fi.consts p⌝ ∗ tyIs (HG := HG) q (.fn fi)) -∗
    tyIs (HG := HG') p k)
omit LY J in
instance {HG HG' R} : Persistent (epT HG HG' R) := by unfold epT; infer_instance
section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}
omit LY J in
omit G in
theorem epT_refl : ⊢ epT HG HG R := by
  unfold epT; iintro !> %p %k Ht -; iexact Ht
end

section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}
omit LY J in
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
end

section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}
omit LY J in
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
end

section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}
omit J in
theorem epT_fn {p : Addr} {fi : FnInfo} :
    epT HG HG' R ⊢ objAt (HG := HG) p (.fn fi) -∗ objAt (HG := HG') p (.fn fi) := by
  unfold epT objAt
  iintro #T ⟨%hp, #Ht, #Hr⟩
  isplitr; · ipureintro; exact hp
  isplitl []
  · iapply T $$ %p %(.fn fi) Ht; ileft; ipureintro; exact .inl trivial
  · iexact Hr
end

section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}
omit J in
theorem epT_objAt {p : Addr} {k : Kind} (hR : RootP R p) :
    epT HG HG' R ⊢ objAt (HG := HG) p k -∗ objAt (HG := HG') p k := by
  unfold epT objAt
  iintro #T ⟨%hp, #Ht, #Hr⟩
  isplitr; · ipureintro; exact hp
  isplitl []
  · iapply T $$ %p %k Ht; ileft; ipureintro; exact .inr hR
  · iexact Hr
end

section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}
omit J in
theorem epT_valOk {v : BitVec 64} (hv : v ∈ R) :
    epT HG HG' R ⊢ valOk (HG := HG) v -∗ valOk (HG := HG') v := by
  iintro #T Hv
  unfold valOk
  icases Hv with (%h | %h | ⟨%k, %ht, Ho⟩)
  · ileft; ipureintro; exact h
  · iright; ileft; ipureintro; exact h
  · iright; iright; iexists k; isplitr; · ipureintro; exact ht
    iapply epT_objAt ⟨v, hv, ht, rfl⟩ $$ T Ho
end

section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}
omit J in
theorem epT_vals {vs : List (BitVec 64)} (hv : ∀ v ∈ vs, v ∈ R) :
    epT HG HG' R ⊢ (□ [∗list] v ∈ vs, valOk (HG := HG) v) -∗ □ [∗list] v ∈ vs, valOk (HG := HG') v := by
  iintro #T #H
  imodintro
  iapply BigSepL.bigSepL_impl $$ H
  iintro !> %i %x %h Hx
  iapply epT_valOk (hv x (List.mem_of_getElem? h)) $$ T Hx
end

section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}
omit J in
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
end

section
variable {HG HG' HG'' : HeapGS} {R R' : List (BitVec 64)}
omit J in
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

section
variable {HG HG' : HeapGS}
omit LY J in
/-- All objects survive into `HG'`. -/
abbrev epAll (HG HG' : HeapGS) : IP :=
  iprop(□ ∀ (p : Addr) (k : Kind), tyIs (HG := HG) p k -∗ tyIs (HG := HG') p k)
end

section
variable {HG HG' : HeapGS}
omit J in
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
end

section
variable {HG HG' : HeapGS}
omit J in
theorem epAll_vals {vs : List (BitVec 64)} :
    epAll HG HG' ⊢ ([∗list] v ∈ vs, valOk (HG := HG) v) -∗ [∗list] v ∈ vs, valOk (HG := HG') v := by
  iintro #T H
  iapply BigSepL.bigSepL_impl $$ H
  iintro !> %i %x - Hx
  iapply epAll_valOk $$ T Hx
end

section
variable {HG HG' : HeapGS}
omit LY J in
theorem epAll_epT {R : List (BitVec 64)} : epAll HG HG' ⊢ epT HG HG' R := by
  unfold epT; iintro #T !> %p %k Ht -; iapply T $$ %p %k Ht
end

section
variable {HG HG' : HeapGS}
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
end

section
variable {HG HG' : HeapGS}
omit LY J in
instance {γ : GName} {m : MemF Kind} :
    Persistent (PROP := IProp EngineS) (γ ↪●MAP{.discard} m) := by
  unfold ghost_map_auth
  have : CMRA.CoreId (HeapView.Auth (K := Addr) (V := Agree (DiscreteO Kind)) (H := MemF) .discard
      (Std.PartialMap.map (fun x => toAgree ⟨x⟩) m)) := by
    unfold HeapView.Auth; infer_instance
  infer_instance
end


end SafeJIT.Sep
