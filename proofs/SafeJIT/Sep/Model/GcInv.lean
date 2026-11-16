import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Interp
import SafeJIT.Sep.Slots

/-! Architecture-neutral definitions and lemmas of `SafeJIT.Sep.GcInv`, shared
with the x86 development. -/

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [LY : Layout] [J : JitModel]

set_option linter.unusedSectionVars false

omit LY J in
/-- The value `v` is not a pointer to an unmarked collectible object of `M`. -/
def MarkedV (M : MemF Kind) (S : List Addr) (v : BitVec 64) : Prop :=
  v >>> 48 = 0xFFFC#64 → ∀ k, get? M (v &&& ptrMask) = some k → k.Coll → v &&& ptrMask ∈ S
omit LY J in
theorem MarkedV.mono {M : MemF Kind} {S S' : List Addr} {v : BitVec 64} (h : MarkedV M S v)
    (hS : ∀ p ∈ S, p ∈ S') : MarkedV M S' v :=
  fun t k hk hc => hS _ (h t k hk hc)
omit LY J in
/-- The GC header of `p` while marking `S`: the next object of `L`, and the mark bit. -/
def mhdr (L S : List Addr) (p : Addr) : BitVec 64 := gcNext L p ||| (if p ∈ S then 1#64 else 0#64)
omit LY J in
theorem Kind.coll_or_imm (k : Kind) : k.Coll ∨ k.Imm := by
  cases k <;> simp [Kind.Coll, Kind.Imm]
omit LY J in
theorem Kind.not_coll_imm {k : Kind} (h : k.Coll) (h' : k.Imm) : False := by
  cases k <;> simp_all [Kind.Coll, Kind.Imm]
omit LY J in
theorem gcNext_mem : ∀ (L : List Addr) (p : Addr), gcNext L p = 0 ∨ gcNext L p ∈ L
  | [], _ => .inl rfl
  | q :: r, p => by
    simp only [gcNext]
    split
    · cases r with
      | nil => exact .inl rfl
      | cons a r => exact .inr (by simp [gcHead])
    · rcases gcNext_mem r p with h | h
      · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)
omit LY J in
/-- The next object is aligned, so the mark bit is free. -/
theorem gcNext_bit0 {L : List Addr} (hL : ∀ p ∈ L, p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47)
    (p : Addr) : gcNext L p &&& 1#64 = 0#64 := by
  rcases gcNext_mem L p with h | h
  · rw [h]; rfl
  · have := (hL _ h).1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]; simp; omega
omit LY J in
theorem mhdr_bit0 {L S : List Addr} (hL : ∀ p ∈ L, p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47)
    (p : Addr) : mhdr L S p &&& 1#64 = if p ∈ S then 1#64 else 0#64 := by
  have h := gcNext_bit0 hL p
  unfold mhdr
  generalize gcNext L p = g at *
  split <;> bv_decide
omit LY J in
theorem mhdr_clear {L S : List Addr} (hL : ∀ p ∈ L, p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47)
    (p : Addr) : mhdr L S p &&& 18446744073709551614#64 = gcNext L p := by
  have h := gcNext_bit0 hL p
  unfold mhdr
  generalize gcNext L p = g at *
  split <;> bv_decide
omit LY J in
theorem mhdr_mark {L S : List Addr} {p : Addr} (hp : p ∉ S) :
    mhdr L S p ||| 1#64 = mhdr L (p :: S) p := by
  simp [mhdr, hp]
omit LY J in
theorem mhdr_ne {L S : List Addr} {p q : Addr} (h : q ≠ p) : mhdr L (p :: S) q = mhdr L S q := by
  simp [mhdr, h]
omit LY J in
theorem mhdr_nil {L : List Addr} {p : Addr} : mhdr L [] p = gcNext L p := by
  simp [mhdr]
omit LY J in
theorem gcNext_append {Ld Lr : List Addr} {p : Addr} (hn : (Ld ++ Lr).Nodup) (hp : p ∈ Lr) :
    gcNext (Ld ++ Lr) p = gcNext Lr p := by
  induction Ld with
  | nil => rfl
  | cons q Ld ih =>
    have hq := (List.nodup_cons.1 hn).1
    have hne : p ≠ q := by rintro rfl; exact hq (List.mem_append_right _ hp)
    simp only [List.cons_append, gcNext, hne, if_false]
    exact ih (List.nodup_cons.1 hn).2
omit LY J in
theorem gcNext_snoc {K : List Addr} {o p : Addr} (hn : K.Nodup) (hp : p ∈ K) :
    gcNext (K ++ [o]) p = if K.getLast? = some p then o else gcNext K p := by
  induction K with
  | nil => cases hp
  | cons q r ih =>
    obtain ⟨hq, hr⟩ := List.nodup_cons.1 hn
    by_cases e : p = q
    · subst e
      simp only [List.cons_append, gcNext, if_true]
      cases r with
      | nil => simp [gcHead]
      | cons a r =>
        have : (a :: r).getLast (by simp) ≠ p := fun h => hq (h ▸ List.getLast_mem _)
        simp [gcHead, List.getLast?_eq_some_getLast, this]
    · have hp' : p ∈ r := by simpa [e] using hp
      have hr0 : r ≠ [] := by rintro rfl; cases hp'
      simp only [List.cons_append, gcNext, e, if_false]
      rw [ih hr hp']
      cases r with
      | nil => exact absurd rfl hr0
      | cons a r => simp [List.getLast?_cons_cons]
omit LY J in
theorem gcNext_snoc_self {K : List Addr} {o : Addr} (ho : o ∉ K) : gcNext (K ++ [o]) o = 0 := by
  induction K with
  | nil => simp [gcNext, gcHead]
  | cons q r ih =>
    have hne : o ≠ q := fun h => ho (h ▸ List.mem_cons_self)
    simp only [List.cons_append, gcNext, hne, if_false]
    exact ih (fun h => ho (List.mem_cons_of_mem _ h))
omit LY J in
theorem gcNext_not_mem : ∀ {K : List Addr} {p : Addr}, p ∉ K → gcNext K p = 0
  | [], _, _ => rfl
  | q :: r, p, h => by
    have hne : p ≠ q := fun e => h (e ▸ List.mem_cons_self)
    simp only [gcNext, hne, if_false]
    exact gcNext_not_mem (fun h' => h (List.mem_cons_of_mem _ h'))
omit LY J in
theorem gcHead_snoc {K : List Addr} {o : Addr} (hK : K ≠ []) : gcHead (K ++ [o]) = gcHead K := by
  cases K with
  | nil => exact absurd rfl hK
  | cons a r => rfl
omit LY J in
/-- The mark stack after marking `p` of kind `k`: arrays are pushed. -/
def markT (T : List Addr) (p : Addr) : Kind → List Addr
  | .arr => T ++ [p]
  | .obj => T ++ [p]
  | _ => T
section
variable [G : EngineGS]
variable [HG : HeapGS]
/-- The mutable part of the object `p` while marking: an array's elements are marked once it is
marked and off the mark stack `T`; the array `C` being scanned lent its body out. -/
def mBody (M : MemF Kind) (S T : List Addr) (C : Option Addr) (p : Addr) : Kind → IP
  | .arr => iprop(⌜C = some p⌝ ∨ ∃ vs, arrRaw p vs ∗ ([∗list] v ∈ vs, valOk v) ∗
      ⌜p ∈ S → p ∉ T → ∀ v ∈ vs, MarkedV M S v⌝)
  | .str cs => objBody p (.str cs)
  | .fn fi => objBody p (.fn fi)
  | .nat => objBody p .nat
  | .obj => iprop(⌜C = some p⌝ ∨ ∃ sh ns vs, objRaw p sh ns vs ∗ shapeAt sh ns ∗
      ([∗list] v ∈ vs, valOk v) ∗ ⌜p ∈ S → p ∉ T → ∀ v ∈ vs, MarkedV M S v⌝)
end

section
variable [G : EngineGS]
variable [HG : HeapGS]
/-- A heap entry while collecting, with the GC header `H p`. -/
def mEnt (M : MemF Kind) (H : Addr → BitVec 64) (S T : List Addr) (C : Option Addr) (p : Addr)
    (k : Kind) : IP :=
  iprop(objRo p k ∗ objMem p 1 k ∗ mBody M S T C p k ∗ gcBlk p (H p) k)
end

section
variable [G : EngineGS]
variable [HG : HeapGS]
omit J in
/-- The mark stack `gc_stk[0 .. gc_n)` holds `T`. -/
def mstk (T : List Addr) : IP := iprop(∃ (cap : Nat) (d : Addr) (rest : List Byte),
  ⌜T.length ≤ cap ∧ 0 < cap⌝ ∗ ptsN gcCapA (.own 1) rwPerm 8 (BitVec.ofNat 64 cap) ∗
  ptsN gcNA (.own 1) rwPerm 8 (BitVec.ofNat 64 T.length) ∗ ptsN gcStkA (.own 1) rwPerm 8 d ∗
  mblock d (8 * cap) (wordsBytes T ++ rest))
end

section
variable [G : EngineGS]
variable [HG : HeapGS]
/-- The heap while marking: `S` is marked, `T` the mark stack, `C` the array being scanned. -/
def markSt (M : MemF Kind) (L S T : List Addr) (C : Option Addr) : IP :=
  iprop((HG.γh ↪●MAP M) ∗ ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S T C p k) ∗
    ⌜∀ p ∈ T, get? M p = some .arr ∨ get? M p = some .obj⌝ ∗ mstk T)
end

section
variable [G : EngineGS]
variable [HG : HeapGS]
omit J in
theorem objAt_ty_imm {p : Addr} {k : Kind} (h : k.Imm) :
    objAt p k ⊢ ptsN p .discard rwPerm 4 k.code := by
  unfold objAt
  cases k with
  | fn fi => simp only [objRo]; iintro ⟨-, -, H, -⟩; iexact H
  | nat => simp only [objRo]; iintro ⟨-, -, H, -⟩; iexact H
  | str => exact absurd h id
  | arr => exact absurd h id
  | obj => exact absurd h id
end

section
variable [G : EngineGS]
variable [HG : HeapGS]
/-- Change an entry's marks, stack and header. -/
theorem mBody_mono {M : MemF Kind} {S S' T T' : List Addr} {C : Option Addr} {p : Addr}
    {k : Kind} (hS : ∀ q ∈ S, q ∈ S') (hp : p ∈ S' → p ∉ T' → p ∈ S ∧ p ∉ T) :
    mBody M S T C p k ⊢ mBody M S' T' C p k := by
  cases k with
  | arr =>
    simp only [mBody]
    iintro (%h | ⟨%vs, Hraw, Hv, %hv⟩)
    · ileft; ipureintro; exact h
    · iright; iexists vs; iframe Hraw Hv; ipureintro
      intro h1 h2
      obtain ⟨h1, h2⟩ := hp h1 h2
      exact fun v hv' => (hv h1 h2 v hv').mono hS
  | str => simp only [mBody]; iintro H; iexact H
  | fn => simp only [mBody]; iintro H; iexact H
  | nat => simp only [mBody]; iintro H; iexact H
  | obj =>
    simp only [mBody]
    iintro (%h | ⟨%sh, %ns, %vs, Hraw, Hs, Hv, %hv⟩)
    · ileft; ipureintro; exact h
    · iright; iexists sh, ns, vs; iframe Hraw Hs Hv; ipureintro
      intro h1 h2
      obtain ⟨h1, h2⟩ := hp h1 h2
      exact fun v hv' => (hv h1 h2 v hv').mono hS
end

section
variable [G : EngineGS]
variable [HG : HeapGS]
theorem mEnt_eq {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {C : Option Addr}
    {p : Addr} {k : Kind} : mEnt M H S T C p k =
      iprop(objRo p k ∗ objMem p 1 k ∗ mBody M S T C p k ∗ gcBlk p (H p) k) := rfl
end

section
variable [G : EngineGS]
variable [HG : HeapGS]
theorem mEnt_mono {M : MemF Kind} {H H' : Addr → BitVec 64} {S S' T T' : List Addr}
    {C : Option Addr} {p : Addr} {k : Kind} (hS : ∀ q ∈ S, q ∈ S')
    (hp : p ∈ S' → p ∉ T' → p ∈ S ∧ p ∉ T) (hH : H' p = H p) :
    mEnt M H S T C p k ⊢ mEnt M H' S' T' C p k := by
  unfold mEnt
  rw [hH]
  iintro ⟨Hr, Hm, Hb, Hk⟩
  iframe Hr Hm Hk
  cases k with
  | arr =>
    simp only [mBody]
    icases Hb with (%h | ⟨%vs, Hraw, Hv, %hv⟩)
    · ileft; ipureintro; exact h
    · iright; iexists vs; iframe Hraw Hv; ipureintro
      intro h1 h2
      obtain ⟨h1, h2⟩ := hp h1 h2
      exact fun v hv' => (hv h1 h2 v hv').mono hS
  | str => simp only [mBody]; iexact Hb
  | fn => simp only [mBody]; iexact Hb
  | nat => simp only [mBody]; iexact Hb
  | obj =>
    simp only [mBody]
    icases Hb with (%h | ⟨%sh, %ns, %vs, Hraw, Hs, Hv, %hv⟩)
    · ileft; ipureintro; exact h
    · iright; iexists sh, ns, vs; iframe Hraw Hs Hv; ipureintro
      intro h1 h2
      obtain ⟨h1, h2⟩ := hp h1 h2
      exact fun v hv' => (hv h1 h2 v hv').mono hS
end

section
variable [G : EngineGS]
variable [HG : HeapGS]
/-- Change the array being scanned of an entry that is not it. -/
theorem mEnt_scan {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr}
    {C C' : Option Addr} {p : Addr} {k : Kind} (hC : C ≠ some p) :
    mEnt M H S T C p k ⊢ mEnt M H S T C' p k := by
  unfold mEnt
  iintro ⟨Hr, Hm, Hb, Hk⟩
  iframe Hr Hm Hk
  cases k with
  | arr =>
    simp only [mBody]
    icases Hb with (%h | Hb)
    · exact absurd h hC
    · iright; iexact Hb
  | str => simp only [mBody]; iexact Hb
  | fn => simp only [mBody]; iexact Hb
  | nat => simp only [mBody]; iexact Hb
  | obj =>
    simp only [mBody]
    icases Hb with (%h | Hb)
    · exact absurd h hC
    · iright; iexact Hb
end

section
variable [G : EngineGS]
variable [HG : HeapGS]
/-- Open the entry of the collectible `p` for `gc_mark`: its type word and GC header, and
either put them back unchanged, or put back a set mark bit and mark `p`. -/
theorem mark_open {M : MemF Kind} {L S T : List Addr} {C : Option Addr} {p : Addr} {k : Kind}
    (hk : get? M p = some k) (hc : k.Coll) :
    ([∗map] q ↦ k' ∈ M, mEnt M (mhdr L S) S T C q k') ⊢
      ptsN p (.own 1) rwPerm 4 k.code ∗ ptsN (p - 8#64) (.own 1) rwPerm 8 (mhdr L S p) ∗
      ((ptsN p (.own 1) rwPerm 4 k.code -∗ ptsN (p - 8#64) (.own 1) rwPerm 8 (mhdr L S p) -∗
          [∗map] q ↦ k' ∈ M, mEnt M (mhdr L S) S T C q k') ∧
        (⌜p ∉ S⌝ -∗ ptsN p (.own 1) rwPerm 4 k.code -∗
          ptsN (p - 8#64) (.own 1) rwPerm 8 (mhdr L S p ||| 1#64) -∗
          [∗map] q ↦ k' ∈ M, mEnt M (mhdr L (p :: S)) (p :: S) (markT T p k) C q k')) := by
  iintro Hm
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  cases k with
  | fn => exact absurd hc id
  | nat => exact absurd hc id
  | str cs =>
    simp only [objMem, gcBlk, blkHdr, Kind.code]
    icases Hmem with ⟨H0, H4, H8⟩
    icases Hk with ⟨%hb, Hn, Hh, Ht⟩
    iframe H0 Hh
    isplit
    · iintro H0 Hh
      iapply Hcl $$ [] [H0 H4 H8 Hb Hn Hh Ht]
      · imodintro; iintro %q %v %_ %_ Hq; iexact Hq
      · simp only [mEnt, objMem, gcBlk, blkHdr]; iframe Hro; iframe; ipureintro; exact hb
    · iintro %hp H0 Hh
      iapply Hcl $$ [] [H0 H4 H8 Hb Hn Hh Ht]
      · imodintro; iintro %q %v %_ %hne Hq
        iapply mEnt_mono (fun _ h => List.mem_cons_of_mem _ h) ?_ (mhdr_ne hne) $$ Hq
        intro h1 h2
        exact ⟨(List.mem_cons.1 h1).resolve_left hne, h2⟩
      · simp only [markT]
        rw [mhdr_mark hp]
        simp only [mEnt, objMem, gcBlk, blkHdr, mBody]; iframe Hro; iframe; ipureintro; exact hb
  | arr =>
    simp only [objMem, gcBlk, blkHdr, Kind.code]
    icases Hk with ⟨%hb, Hn, Hh, Ht⟩
    iframe Hmem Hh
    isplit
    · iintro H0 Hh
      iapply Hcl $$ [] [H0 Hb Hn Hh Ht]
      · imodintro; iintro %q %v %_ %_ Hq; iexact Hq
      · simp only [mEnt, objMem, gcBlk, blkHdr]; iframe Hro; iframe; ipureintro; exact hb
    · iintro %hp H0 Hh
      iapply Hcl $$ [] [H0 Hb Hn Hh Ht]
      · imodintro; iintro %q %v %_ %hne Hq
        iapply mEnt_mono (fun _ h => List.mem_cons_of_mem _ h) ?_ (mhdr_ne hne) $$ Hq
        intro h1 h2
        exact ⟨(List.mem_cons.1 h1).resolve_left hne, fun h => h2 (List.mem_append_left _ h)⟩
      · simp only [markT]
        rw [mhdr_mark hp]
        simp only [mEnt, objMem, gcBlk, blkHdr]; iframe Hro H0 Hn Hh Ht
        isplitl [Hb]
        · iapply mBody_mono (fun _ h => List.mem_cons_of_mem _ h) ?_ $$ Hb
          intro _ h2; exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) h2
        · ipureintro; exact hb

  | obj =>
    simp only [objMem, gcBlk, blkHdr, Kind.code]
    icases Hk with ⟨%hb, Hn, Hh, Ht⟩
    iframe Hmem Hh
    isplit
    · iintro H0 Hh
      iapply Hcl $$ [] [H0 Hb Hn Hh Ht]
      · imodintro; iintro %q %v %_ %_ Hq; iexact Hq
      · simp only [mEnt, objMem, gcBlk, blkHdr]; iframe Hro; iframe; ipureintro; exact hb
    · iintro %hp H0 Hh
      iapply Hcl $$ [] [H0 Hb Hn Hh Ht]
      · imodintro; iintro %q %v %_ %hne Hq
        iapply mEnt_mono (fun _ h => List.mem_cons_of_mem _ h) ?_ (mhdr_ne hne) $$ Hq
        intro h1 h2
        exact ⟨(List.mem_cons.1 h1).resolve_left hne, fun h => h2 (List.mem_append_left _ h)⟩
      · simp only [markT]
        rw [mhdr_mark hp]
        simp only [mEnt, objMem, gcBlk, blkHdr]; iframe Hro H0 Hn Hh Ht
        isplitl [Hb]
        · iapply mBody_mono (fun _ h => List.mem_cons_of_mem _ h) ?_ $$ Hb
          intro _ h2; exact absurd (List.mem_append_right _ (List.mem_singleton_self _)) h2
        · ipureintro; exact hb
end


end SafeJIT.Sep
