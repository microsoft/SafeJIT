import SafeJIT.X86.Sep.Intf.Heap

set_option linter.unusedSectionVars false
/-! Helper lemmas about the shared heap model for the x86 runtime proofs (ported from the
RV64 `SafeJIT.Sep.Heap`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem gcObjsA_x86 : (gcObjsA : Addr) = 0x42d2f8#64 := rfl
theorem gcFnsA_x86 : (gcFnsA : Addr) = 0x42d2f0#64 := rfl
theorem gcCountA_x86 : (gcCountA : Addr) = 0x42d2d0#64 := rfl

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

theorem tyIs_agree {p : Addr} {k k' : Kind} : ⊢ tyIs p k -∗ tyIs p k' -∗ ⌜k = k'⌝ := by
  unfold tyIs; iintro H1 H2
  iapply ghost_map_elem_agree HG.γh p _ _ k k'; iframe

theorem objAt_agree {p : Addr} {k k' : Kind} : ⊢ objAt p k -∗ objAt p k' -∗ ⌜k = k'⌝ := by
  unfold objAt; iintro ⟨-, H1, -⟩ ⟨-, H2, -⟩
  iapply tyIs_agree $$ H1 H2

theorem gcNext_ne {L : List Addr} {p q : Addr} (h : q ≠ p) : gcNext (p :: L) q = gcNext L q := by
  simp [gcNext, h]

theorem gcNext_self {L : List Addr} {p : Addr} : gcNext (p :: L) p = gcHead L := by
  simp [gcNext]

/-- The entries of a heap stay well-formed when an object is added to the front of `L`. -/
theorem heapEnts_cons {LS L : List Addr} {M : MemF Kind} {p : Addr} (hf : get? M p = none) :
    ([∗map] q ↦ k ∈ M, heapEnt LS (gcNext L) q k) ⊢ [∗map] q ↦ k ∈ M, heapEnt LS (gcNext (p :: L)) q k := by
  iintro Hm
  iapply BigSepM.bigSepM_impl $$ Hm
  iintro !> %q %k %hq H
  have hne : q ≠ p := by rintro rfl; rw [hf] at hq; cases hq
  unfold heapEnt; rw [gcNext_ne hne]; iexact H

/-- A new collectible object, added to the front of `L`. -/
theorem gcOk_coll {M : MemF Kind} {L FS : List Addr} {p : Addr} {k : Kind} (h : GcOk M L FS)
    (hf : get? M p = none) (hk : k.Coll) (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat ∧ p.toNat < 2 ^ 47) :
    GcOk (insert M p k) (p :: L) FS := by
  have hpL := (h.fresh hf).1
  refine ⟨List.nodup_cons.2 ⟨hpL, h.1⟩, fun q => ?_, fun q fi hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · by_cases e : p = q
    · subst e; simp [get?_insert_eq rfl, hk]
    · simp only [List.mem_cons, get?_insert_ne e, h.2.1 q]
      constructor
      · rintro (rfl | h); · exact absurd rfl e
        exact h
      · intro h; exact .inr h
  · by_cases e : p = q
    · subst e; rw [get?_insert_eq rfl] at hq; cases hq; exact absurd hk id
    · rw [get?_insert_ne e] at hq; exact h.2.2.1 q fi hq
  · obtain ⟨fi, hfi⟩ := h.2.2.2.1 q hq
    have e : p ≠ q := by rintro rfl; rw [hf] at hfi; cases hfi
    exact ⟨fi, by rw [get?_insert_ne e]; exact hfi⟩
  · rcases List.mem_cons.1 hq with rfl | hq
    · exact hp
    · exact h.2.2.2.2 q hq

theorem anyBytes_word8 {a : Addr} : anyBytes a 8 ⊢ word8 a := by
  unfold anyBytes
  iintro ⟨%bs, %hl, Hb⟩
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) hl
  iexists w; rw [ptsN_eq_bytes, hw]; iexact Hb

theorem word8_anyBytes {a : Addr} {w : BitVec (8 * 8)} : ptsN a (.own 1) rwPerm 8 w ⊢ anyBytes a 8 := by
  iintro H; unfold anyBytes; iexists bytesOf 8 w
  isplitr; · ipureintro; simp [bytesOf_length]
  rw [bytesAt, ← ptsN_eq_bytes]; iexact H

/-- A fresh block's header, with the GC header `h` written. -/
theorem newBlk_gcBlk {p : Addr} {k : Kind} {h : BitVec 64} (hk : k.Coll) :
    ⊢ ptsN (p - 16) (.own 1) rwPerm 8 (BitVec.ofNat _ k.bsz) -∗ ⌜k.bsz ≤ 2 ^ 40 ∧ p.toNat + mcap k.bsz < 2 ^ 64⌝ -∗
      anyBytes (p + BitVec.ofNat 64 k.bsz) (mcap k.bsz - k.bsz) -∗ ptsN (p - 8) (.own 1) rwPerm 8 h -∗
      gcBlk p h k := by
  iintro Hs %hb Ht Hh
  cases k with
  | str cs => simp only [gcBlk, blkHdr, Kind.bsz] at hb ⊢; iframe; ipureintro; exact hb
  | arr => simp only [gcBlk, blkHdr, Kind.bsz] at hb ⊢; iframe; ipureintro; exact hb
  | obj => simp only [gcBlk, blkHdr, Kind.bsz] at hb ⊢; iframe; ipureintro; exact hb
  | fn => exact absurd hk id
  | nat => exact absurd hk id

/-- Read access to the type word of a live object. -/
theorem heap_ty {LS : List Addr} {p : Addr} {k : Kind} :
    ⊢ heapL LS -∗ objAt p k -∗ ∃ dq, ptsN p dq rwPerm 4 k.code ∗ (ptsN p dq rwPerm 4 k.code -∗ heapL LS) := by
  iintro HH #Ho
  icases heap_view $$ HH Ho with ⟨%dq, Hv, Hcl⟩
  icases objView_ty $$ Hv with ⟨Ht, Hv⟩
  iexists dq; iframe Ht
  iintro Ht
  iapply Hcl; iapply Hv $$ Ht

end heap

end SafeJIT.X86.Sep
