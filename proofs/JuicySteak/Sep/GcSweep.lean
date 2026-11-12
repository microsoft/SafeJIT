/-
`gc`'s sweep: walk the list of collectible objects, free the unmarked ones and relink the
marked ones.
-/
import JuicySteak.Sep.GcDrain

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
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

omit HG in
theorem sw_pany {a : Addr} {n : Nat} {w : BitVec (8 * n)} :
    ptsN a (.own 1) rwPerm n w ⊢ anyBytes a n := by
  rw [ptsN_eq_bytes]; exact anyBytes_of (bytesOf_length _ _)

omit HG in
theorem sw_aapp {a b : Addr} (n m : Nat) (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ anyBytes b m ⊢ anyBytes a (n + m) := by
  iintro ⟨H1, H2⟩; rw [hb]; iapply anyB_app; iframe H1 H2

omit HG in
theorem sw_papp {a b : Addr} (n m : Nat) {w : BitVec (8 * m)} (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ ptsN b (.own 1) rwPerm m w ⊢ anyBytes a (n + m) := by
  iintro ⟨H1, H2⟩
  ihave H2 := sw_pany $$ H2
  iapply sw_aapp n m hb $$ [H1 H2]; iframe H1 H2

omit HG in
/-- A block's header and contents make a `malloc` block `free` accepts. -/
theorem blk_freeable {p : Addr} {n : Nat} {h : BitVec 64} (hp : p.toNat % 16 = 0 ∧ 16 ≤ p.toNat) :
    blkHdr p n h ∗ anyBytes p n ⊢ freeable p := by
  unfold blkHdr freeable
  iintro ⟨⟨%hn, Hh, H8, Hr⟩, Hb⟩
  ihave ⟨%bs, %hl, Hb⟩ := (show anyBytes p n ⊢
    iprop(∃ bs : List Byte, ⌜bs.length = n⌝ ∗ bytesAt p rwPerm bs) from .rfl) $$ Hb
  have := (mclass_spec hn.1).2.1
  ihave H8 := sw_pany $$ H8
  iexists n, bs; iright; unfold mblock mpad
  iframe Hh H8 Hr Hb
  ipureintro; refine ⟨⟨hp.1, hp.2, by omega, hl⟩, hn⟩

omit HG in
/-- A dead string's memory. -/
theorem str_any {p : Addr} {cs : List Byte} :
    objMem p 1 (.str cs) ⊢ anyBytes p (cs.length + 9) := by
  unfold objMem
  iintro ⟨H0, H4, Hb⟩
  ihave H0 := sw_pany $$ H0
  ihave H := sw_papp 4 4 rfl $$ [H0 H4]; · iframe H0 H4
  ihave Hb := anyBytes_of (n := cs.length + 1) (by simp) $$ Hb
  iapply anyB_cast (n := 8 + (cs.length + 1)) rfl (by omega) $$ [H Hb]
  iapply sw_aapp 8 (cs.length + 1) rfl; iframe H Hb

omit HG in
/-- A dead array: its data block, and its own memory once the data pointer was read. -/
theorem arr_any {p : Addr} {vs : List (BitVec 64)} :
    arrRaw p vs ⊢ ∃ d : Addr, ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗ freeable d ∗
      (ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ objMem p 1 .arr -∗ anyBytes p 24) := by
  unfold objMem arrRaw
  iintro ⟨%cap, %d, %rest, %-, H4, H8, H12, H16, Hd⟩
  iexists d; iframe H16
  isplitl [Hd]; · iapply mblock_freeable $$ Hd
  iintro H16 H0
  ihave H0 := sw_pany $$ H0
  ihave H := sw_papp 4 4 rfl $$ [H0 H4]; · iframe H0 H4
  ihave H := sw_papp 8 4 rfl $$ [H H8]; · iframe H H8
  ihave H := sw_aapp 12 4 rfl $$ [H H12]; · iframe H H12
  iapply sw_papp 16 8 rfl $$ [H H16]; iframe H H16

omit HG in
/-- A dead object: its slots block, and its own memory once the slots pointer was read. -/
theorem obj_any {p sh : Addr} {ns : List Nat} {vs : List (BitVec 64)} :
    objRaw p sh ns vs ⊢ ∃ d : Addr, ptsN (p + 16#64) (.own 1) rwPerm 8 d ∗ freeable d ∗
      (ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ objMem p 1 .obj -∗ anyBytes p 24) := by
  unfold objMem objRaw
  iintro ⟨%cap, %d, %rest, %-, H4, H8, H16, Hd⟩
  iexists d; iframe H16
  isplitl [Hd]; · iapply mblock_freeable $$ Hd
  iintro H16 H0
  ihave H0 := sw_pany $$ H0
  ihave H := sw_papp 4 4 rfl $$ [H0 H4]; · iframe H0 H4
  ihave H := sw_papp 8 8 rfl $$ [H H8]; · iframe H H8
  iapply sw_papp 16 8 rfl $$ [H H16]; iframe H H16

/-! ## The kept objects -/

omit HG in
/-- The GC header word of a collectible block. -/
theorem gcBlk_hdr {p : Addr} {h : BitVec 64} {k : Kind} (hk : k.Coll) :
    gcBlk p h k ⊢ ptsN (p - 8) (.own 1) rwPerm 8 h ∗
      ∀ h', ptsN (p - 8) (.own 1) rwPerm 8 h' -∗ gcBlk p h' k := by
  cases k with
  | str cs =>
    unfold gcBlk blkHdr
    iintro ⟨%hn, Hh, H8, Hr⟩; iframe H8; iintro %h' H8
    isplitr; · ipureintro; exact hn
    iframe Hh H8 Hr
  | arr =>
    unfold gcBlk blkHdr
    iintro ⟨%hn, Hh, H8, Hr⟩; iframe H8; iintro %h' H8
    isplitr; · ipureintro; exact hn
    iframe Hh H8 Hr
  | obj =>
    unfold gcBlk blkHdr
    iintro ⟨%hn, Hh, H8, Hr⟩; iframe H8; iintro %h' H8
    isplitr; · ipureintro; exact hn
    iframe Hh H8 Hr
  | _ => cases hk

theorem mEnt_hdr {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {C : Option Addr}
    {p : Addr} {k : Kind} (hk : k.Coll) :
    mEnt M H S T C p k ⊢ ptsN (p - 8) (.own 1) rwPerm 8 (H p) ∗
      ∀ H' : Addr → BitVec 64, ptsN (p - 8) (.own 1) rwPerm 8 (H' p) -∗ mEnt M H' S T C p k := by
  unfold mEnt
  iintro ⟨Hr, Hm, Hb, Hk⟩
  ihave ⟨H8, Hk⟩ := gcBlk_hdr hk $$ Hk
  iframe H8; iintro %H' H8
  iframe Hr Hm Hb; iapply Hk $$ H8

/-- A collectible entry of `M` with the GC header `H p`. -/
abbrev collE (M : MemF Kind) (H : Addr → BitVec 64) (S : List Addr) (p : Addr) : IP :=
  iprop(∃ k, ⌜get? M p = some k ∧ k.Coll⌝ ∗ mEnt M H S [] none p k)

/-- The GC headers of the kept list `K`: the last one is still `v`. -/
def kh (K : List Addr) (v : BitVec 64) (r : Addr) : BitVec 64 :=
  if K.getLast? = some r then v else gcNext K r

/-- Where the sweep links the next kept object: `gc_objs`, or the last kept object's header. -/
def linkA (K : List Addr) : Addr :=
  match K.getLast? with
  | none => gcObjsA
  | some l => l - 8

omit G HG in
theorem linkA_al {K : List Addr} (h : ∀ q ∈ K, q.toNat % 16 = 0 ∧ 16 ≤ q.toNat) :
    (linkA K).toNat % 8 = 0 := by
  unfold linkA
  split
  · decide
  · rename_i l hl
    have := h l (List.mem_of_getLast? hl)
    rw [BitVec.toNat_sub_of_le (by bv_omega)]; simp; omega

/-- The kept objects `K`, linked up but for the last header (or `gc_objs`). -/
def keptSeg (M : MemF Kind) (S K : List Addr) : IP := iprop(∃ v : BitVec 64,
  ptsN gcObjsA (.own 1) rwPerm 8 (if K = [] then v else gcHead K) ∗
  [∗list] q ∈ K, collE M (kh K v) S q)

theorem collL_mono {M : MemF Kind} {S : List Addr} {H H' : Addr → BitVec 64} {K : List Addr}
    (h : ∀ q ∈ K, H' q = H q) :
    ([∗list] q ∈ K, collE M H S q) ⊢ [∗list] q ∈ K, collE M H' S q := by
  apply BigSepL.bigSepL_mono
  intro i q hq
  have hq := h q (List.mem_of_getElem? hq)
  iintro ⟨%k, %hk, H⟩; iexists k; isplitr; · ipureintro; exact hk
  iapply mEnt_mono (fun _ h => h) (fun h h' => ⟨h, h'⟩) hq $$ H

omit G HG in
theorem getLast?_ne_of_nodup {K0 : List Addr} {l q : Addr} (hn : (K0 ++ [l]).Nodup) (hq : q ∈ K0) :
    q ≠ l := by
  rintro rfl
  have := List.nodup_append.1 hn
  exact this.2.2 q hq q (by simp) rfl

/-- Linking the marked object `o` after the kept objects `K`. -/
theorem kept_snoc {M : MemF Kind} {L S K : List Addr} {o : Addr} {k : Kind}
    (hn : (K ++ [o]).Nodup) (hk : get? M o = some k) (hc : k.Coll) :
    keptSeg M S K ∗ mEnt M (mhdr L S) S [] none o k ⊢ ∃ v : BitVec 64,
      ptsN (linkA K) (.own 1) rwPerm 8 v ∗
      (ptsN (linkA K) (.own 1) rwPerm 8 o -∗ keptSeg M S (K ++ [o])) := by
  have hnK : K.Nodup := (List.nodup_append.1 hn).1
  have hoK : o ∉ K := fun h => (List.nodup_append.1 hn).2.2 o h o (by simp) rfl
  unfold keptSeg
  iintro ⟨⟨%v, Hg, Hl⟩, Ho⟩
  have hlo : ∀ q ∈ K, q ≠ o := fun q hq e => hoK (e ▸ hq)
  -- the new list's headers
  have hkh : ∀ q ∈ K, kh (K ++ [o]) (mhdr L S o) q =
      (if K.getLast? = some q then o else kh K v q) := by
    intro q hq
    simp only [kh, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    rw [if_neg (fun h => hlo q hq (Option.some.inj h).symm), gcNext_snoc hnK hq]
    split <;> rfl
  rcases List.eq_nil_or_concat K with rfl | ⟨K0, l, rfl⟩
  · simp only [linkA, List.getLast?_nil, if_true]
    iexists v; iframe Hg; iintro Hg
    iexists mhdr L S o
    simp only [List.nil_append, if_neg (List.cons_ne_nil o []), gcHead, List.head?_cons,
      Option.getD_some]
    iframe Hg
    iapply (BigSepL.bigSepL_singleton).2
    iexists k; isplitr; · ipureintro; exact ⟨hk, hc⟩
    iapply mEnt_mono (fun _ h => h) (fun h h' => ⟨h, h'⟩) (by simp [kh]) $$ Ho
  · have hl : (K0.concat l).getLast? = some l := by simp
    simp only [linkA, hl]
    rw [List.concat_eq_append] at hn hnK hkh hlo ⊢
    have hl' : (K0 ++ [l]).getLast? = some l := by simp
    ihave ⟨HK0, Hlast⟩ := (BigSepL.bigSepL_snoc).1 $$ Hl
    icases Hlast with ⟨%kl, %⟨hkl, hcl⟩, Hlast⟩
    ihave ⟨H8, Hlast⟩ := mEnt_hdr hcl $$ Hlast
    iexists kh (K0 ++ [l]) v l; iframe H8
    iintro H8
    iexists mhdr L S o
    rw [if_neg (by simp), if_neg (by simp), gcHead_snoc (K := K0 ++ [l]) (by simp)]
    iframe Hg
    iapply (BigSepL.bigSepL_snoc).2
    isplitl [HK0 H8 Hlast]
    · iapply (BigSepL.bigSepL_snoc).2
      isplitl [HK0]
      · iapply collL_mono ?_ $$ HK0
        intro q hq
        have hne := getLast?_ne_of_nodup hnK hq
        rw [hkh q (by simp [hq]), hl', if_neg (fun h => hne (Option.some.inj h).symm)]
      · iexists kl; isplitr; · ipureintro; exact ⟨hkl, hcl⟩
        iapply Hlast; rw [hkh l (by simp), if_pos hl']; iexact H8
    · iexists k; isplitr; · ipureintro; exact ⟨hk, hc⟩
      iapply mEnt_mono (fun _ h => h) (fun h h' => ⟨h, h'⟩) (by simp [kh]) $$ Ho


/-- Ending the list of kept objects `K`. -/
theorem kept_final {M : MemF Kind} {S K : List Addr} (hnK : K.Nodup) :
    keptSeg M S K ⊢ ∃ v : BitVec 64, ptsN (linkA K) (.own 1) rwPerm 8 v ∗
      (ptsN (linkA K) (.own 1) rwPerm 8 0 -∗ ptsN gcObjsA (.own 1) rwPerm 8 (gcHead K) ∗
        [∗list] q ∈ K, collE M (gcNext K) S q) := by
  unfold keptSeg
  iintro ⟨%v, Hg, Hl⟩
  rcases List.eq_nil_or_concat K with rfl | ⟨K0, l, rfl⟩
  · simp only [linkA, List.getLast?_nil, if_true]
    iexists v; iframe Hg; iintro Hg
    simp only [gcHead, List.head?_nil, Option.getD_none]
    iframe Hg; iempintro
  · have hl : (K0.concat l).getLast? = some l := by simp
    simp only [linkA, hl]
    rw [List.concat_eq_append] at hnK ⊢
    have hl' : (K0 ++ [l]).getLast? = some l := by simp
    ihave ⟨HK0, Hlast⟩ := BigSepL.bigSepL_snoc.1 $$ Hl
    icases Hlast with ⟨%kl, %⟨hkl, hcl⟩, Hlast⟩
    ihave ⟨H8, Hlast⟩ := mEnt_hdr hcl $$ Hlast
    iexists kh (K0 ++ [l]) v l; iframe H8
    iintro H8
    rw [if_neg (by simp)]
    iframe Hg
    iapply BigSepL.bigSepL_snoc.2
    isplitl [HK0]
    · iapply collL_mono ?_ $$ HK0
      intro q hq
      have hne := getLast?_ne_of_nodup hnK hq
      rw [kh, hl', if_neg (fun h => hne (Option.some.inj h).symm)]
    · iexists kl; isplitr; · ipureintro; exact ⟨hkl, hcl⟩
      iapply Hlast
      rw [gcNext_snoc_self (fun h => (List.nodup_append.1 hnK).2.2 l h l (by simp) rfl)]
      iexact H8


/-! ## The sweep loop -/

omit G HG in
theorem gcNext_mid {Ld Lr : List Addr} {o : Addr} (hn : (Ld ++ o :: Lr).Nodup) :
    gcNext (Ld ++ o :: Lr) o = gcHead Lr := by
  rw [gcNext_append hn List.mem_cons_self]; simp [gcNext]

omit G HG in
theorem hdr_lt (g b : BitVec 64) (hg : g &&& 15#64 = 0#64) (hg' : g = 0#64 ∨ 16#64 ≤ g)
    (hb : b = 0#64 ∨ b = 1#64) : (1#64 < (g ||| b)) ↔ g ≠ 0#64 := by
  bv_decide

/-- The kept objects of `L` after marking `S`. -/
abbrev keptL (L S : List Addr) : List Addr := L.filter (fun p => decide (p ∈ S))

omit HG in
theorem allocW_eq : allocW ⊣⊢ ∃ os, osIs os ∗ stdStreams os ∗ errno ∗ allocInv := .rfl

abbrev swR : List Nat := 1 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved

set_option maxHeartbeats 4000000 in
/-- `0x40004c34`: free the dead object `o` and go on. -/
theorem gc_sweep_free {M : MemF Kind} {S Lr Kp : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (o : Addr) (y x : Nat → BitVec 64) (h : BitVec 64) (hlt : 1#64 < h ↔ Lr ≠ [])
    (hx : Clobbers y x swR) (hx0 : x 0 = 0) (hx9 : x 9 = o) (hx8 : x 8 = h)
    (hx18 : x 18 = gcHead Lr) (hx20 : x 20 = linkA Kp) (hx21 : x 21 = 1#64) :
    ⊢ □ rtCtx pm -∗ allocW -∗ keptSeg M S Kp -∗ freeable o -∗
      (∀ y', ⌜Clobbers y y' swR ∧ y' 18 = gcHead Lr ∧ y' 20 = linkA Kp⌝ -∗ allocW -∗
          keptSeg M S Kp -∗
        WP (AExpr.run ⟨if Lr = [] then 0x40004be4#64 else 0x40004bc0#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004c34#64, x, f⟩) {{ Φ }} := by
  iintro #HC HA HK Ho K
  ihave #Hc := rtCtx_text $$ HC
  unfold allocW
  icases HA with ⟨%os, Hos, HS, He, HA⟩
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by rw [← hw]; sl_simp; try exact hx0
  have hw10 : w 10 = o := by rw [← hw]; sl_simp; try exact hx9
  iapply free_any hw0 $$ Hc HA [Ho]
  · rw [hw10]; iexact Ho
  iintro %z %hcz HA
  sl_ret hw
  have hz : Clobbers y z swR := by
    intro j hj
    have hx' := hx j hj
    simp only [swR, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    rw [hcz j (by simp [callerSaved]; omega), ← hw]
    simp [updX, hj, hx']
  have hzs : ∀ j, j ∉ callerSaved → j ≠ 1 → z j = x j := fun j hj h1 => by
    rw [hcz j hj, ← hw]
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    simp [updX, hj, h1]
  sl_step Hc
  rw [hzs 21 (by decide) (by decide), hzs 8 (by decide) (by decide), hx21, hx8]
  by_cases hLr : Lr = []
  · rw [if_neg (show ¬ (1#64 < h) by rw [hlt]; simpa using hLr)]
    sl_step Hc
    rw [if_pos hLr]
    iapply K $$ %z [] [Hos HS He HA] HK
    · ipureintro
      exact ⟨hz, by rw [hzs 18 (by decide) (by decide), hx18], by rw [hzs 20 (by decide) (by decide), hx20]⟩
    · iexists os; iframe
  · rw [if_pos (show 1#64 < h by rw [hlt]; exact hLr)]
    rw [if_neg hLr]
    iapply K $$ %z [] [Hos HS He HA] HK
    · ipureintro
      exact ⟨hz, by rw [hzs 18 (by decide) (by decide), hx18], by rw [hzs 20 (by decide) (by decide), hx20]⟩
    · iexists os; iframe

set_option maxHeartbeats 8000000 in
/-- One step of the sweep loop at `0x40004bc0`, at the object `o` of `L = Ld ++ o :: Lr`: on to
the next object, or out of the loop. -/
theorem gc_sweep_step {M : MemF Kind} {L FS S : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (hok : GcOk M L FS) (Lr Ld : List Addr) (o : Addr) (y : Nat → BitVec 64)
    (hL : L = Ld ++ o :: Lr) (hy0 : y 0 = 0) (hy18 : y 18 = o) (hy20 : y 20 = linkA (keptL Ld S))
    (hy21 : y 21 = 1#64) (hy22 : y 22 = 4#64) :
    ⊢ □ rtCtx pm -∗ allocW -∗ keptSeg M S (keptL Ld S) -∗ collE M (mhdr L S) S o -∗
      (∀ y', ⌜Clobbers y y' swR ∧ y' 18 = gcHead Lr ∧
          y' 20 = linkA (keptL (Ld ++ [o]) S)⌝ -∗ allocW -∗ keptSeg M S (keptL (Ld ++ [o]) S) -∗
        WP (AExpr.run ⟨if Lr = [] then 0x40004be4#64 else 0x40004bc0#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004bc0#64, y, f⟩) {{ Φ }} := by
  iintro #HC HA HK ⟨%k, %⟨hk, hc⟩, Ho⟩ K
  ihave #Hc := rtCtx_text $$ HC
  have hn := hok.1
  rw [hL] at hn
  have hoL : o ∈ L := by rw [hL]; simp
  have hal := hok.2.2.2.2 o hoL
  ihave ⟨H8, Ho⟩ := mEnt_hdr hc $$ Ho
  rw [← hy18]
  sl_step Hc with H8
  sl_step Hc; sl_step Hc; sl_step Hc
  rw [mhdr_bit0 hok.2.2.2.2, mhdr_clear hok.2.2.2.2, hy18]
  have hg : gcNext L o = gcHead Lr := by rw [hL]; exact gcNext_mid hn
  rw [hg]
  have hLr : gcHead Lr = 0#64 ↔ Lr = [] := by
    cases Lr with
    | nil => simp [gcHead]
    | cons q r =>
      have := (hok.2.2.2.2 q (by rw [hL]; simp)).2.1
      simp only [gcHead, List.head?_cons, Option.getD_some, reduceCtorEq, iff_false]
      intro h; rw [h] at this; simp at this
  have hlt : 1#64 < mhdr L S o ↔ Lr ≠ [] := by
    rw [ne_eq, ← hLr, mhdr, hg]
    apply hdr_lt
    · rcases gcNext_mem L o with h | h
      · rw [← hg, h]; rfl
      · rw [← hg]; have := (hok.2.2.2.2 _ h).1
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and]
        rw [show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; simpa using this
    · rcases gcNext_mem L o with h | h
      · left; rw [← hg, h]; rfl
      · right; rw [← hg]; have := (hok.2.2.2.2 _ h).2.1; bv_omega
    · split <;> simp
  by_cases hs : o ∈ S
  · rw [if_pos hs]
    sl_step Hc
    rw [if_neg (show ¬((1#64 : BitVec 64) = 0) by decide)]
    ihave Ho := Ho $$ %(mhdr L S) H8
    have hkk : keptL (Ld ++ [o]) S = keptL Ld S ++ [o] := by simp [keptL, List.filter_append, hs]
    have hnk : (keptL Ld S ++ [o]).Nodup := by
      rw [← hkk]; exact (List.Nodup.sublist (by simp) hn).filter _
    ihave ⟨%v, Hlk, Hks⟩ := kept_snoc hnk hk hc $$ [HK Ho]
    · iframe HK Ho
    ihave Hlk := ptsN_at hy20.symm $$ Hlk
    have hKL : ∀ q ∈ keptL Ld S, q.toNat % 16 = 0 ∧ 16 ≤ q.toNat := fun q hq => by
      have := hok.2.2.2.2 q (by rw [hL]; simp [keptL] at hq ⊢; exact .inl hq.1)
      exact ⟨this.1, this.2.1⟩
    have h20 : (y 20).toNat % 8 = 0 := by rw [hy20]; exact linkA_al hKL
    sl_step Hc with Hlk
    ihave Hlk := ptsN_at hy20 $$ Hlk
    ihave HK := Hks $$ Hlk
    sl_step Hc; sl_step Hc
    sl_step Hc
    have hpc : (if 1#64 < mhdr L S o then 1073761216#64 else 1073761252#64 : BitVec 64) =
        if Lr = [] then 1073761252#64 else 1073761216#64 := by
      by_cases h : Lr = [] <;> simp [h, hlt]
    rw [hy21, hpc]
    sl_regs w hw
    iapply K $$ %w [] HA [HK]
    · ipureintro
      refine ⟨?_, by rw [← hw]; simp [updX], ?_⟩
      · intro j hj
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
        rw [← hw]; simp [updX, hj]
      · have : linkA (keptL Ld S ++ [o]) = o - 8 := by simp [linkA]
        rw [← hw, hkk, this]; simp only [updX]; simp; bv_omega
    · rw [hkk]; iexact HK
  · rw [if_neg hs]
    sl_step Hc
    rw [if_pos (show (0#64 : BitVec 64) = 0 by decide)]
    ihave Ho := Ho $$ %(mhdr L S) H8
    have hkk : keptL (Ld ++ [o]) S = keptL Ld S := by simp [keptL, List.filter_append, hs]
    rw [hkk]
    unfold mEnt
    icases Ho with ⟨-, Hm, Hb, Hk⟩
    have hal' : o.toNat % 16 = 0 ∧ 16 ≤ o.toNat := ⟨hal.1, hal.2.1⟩
    cases k with
    | arr =>
      simp only [objMem, mBody, gcBlk]
      sl_step Hc with Hm
      sl_step Hc
      icases Hb with (%h | ⟨%vs, Hraw, -, -⟩)
      · cases h
      ihave ⟨%d, H16, Hd, Hrest⟩ := arr_any (p := o) (vs := vs) $$ Hraw
      rw [hy21, if_pos rfl]
      sl_step Hc with H16
      sl_step Hc
      sl_regs x hx
      have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
      have hx10 : x 10 = d := by rw [← hx]; sl_simp
      ihave ⟨%os, Hos, HS, He, HA⟩ := allocW_eq.1 $$ HA
      iapply free_any hx0 $$ Hc HA [Hd]
      · rw [hx10]; iexact Hd
      iintro %z0 %hcz HA
      sl_ret hx
      have hz0s : ∀ j, j ∉ callerSaved → z0 j = x j := fun j hj => hcz j hj
      sl_step Hc with Hm
      case haa => rw [hz0s 9 (by decide), ← hx]; simp [updX]
      sl_step Hc
      rw [hz0s 22 (by decide), show x 22 = 4#64 by rw [← hx]; simp [updX, hy22],
        if_pos (show ¬((1#64 : BitVec 64) = 4#64) by decide)]
      sl_regs z hz'
      ihave Hany := Hrest $$ H16 [Hm]
      · unfold objMem; iexact Hm
      ihave Ho := blk_freeable hal' $$ [Hk Hany]
      · iframe Hk Hany
      have hzs : ∀ j, j ∉ callerSaved → j ≠ 1 → z j = x j := fun j hj h1 => by
        rw [← hz']; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false,
          not_or] at hj; simp [updX, hj]; exact hcz j (by simp [callerSaved]; omega)
      have hz : Clobbers y z swR := by
        intro j hj
        have hy' : True := trivial
        simp only [swR, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
        rw [hzs j (by simp [callerSaved]; omega) hj.1, ← hx]
        simp [updX, hj]
      iapply gc_sweep_free o y z (mhdr L S o) hlt hz
        (by rw [hzs 0 (by decide) (by decide), hx0])
        (by rw [hzs 9 (by decide) (by decide), ← hx]; simp [updX])
        (by rw [hzs 8 (by decide) (by decide), ← hx]; simp [updX])
        (by rw [hzs 18 (by decide) (by decide), ← hx]; simp [updX])
        (by rw [hzs 20 (by decide) (by decide), ← hx]; simp [updX, hy20])
        (by rw [hzs 21 (by decide) (by decide), ← hx]; simp [updX, hy21])
        $$ HC [Hos HS He HA] HK Ho
      · iapply allocW_eq.2; iexists os; iframe
      iexact K
    | str cs =>
      simp only [objMem, gcBlk]
      icases Hm with ⟨H0, H4, Hbs⟩
      sl_step Hc with H0
      sl_step Hc
      rw [hy21, if_neg (show ¬ ((0#64 : BitVec 64) = 1#64) by decide)]
      sl_step Hc
      rw [hy22, if_neg (show ¬ ((0#64 : BitVec 64) = 4#64) by decide)]
      ihave Hany := str_any (p := o) (cs := cs) $$ [H0 H4 Hbs]
      · simp only [objMem]; iframe H4 Hbs H0
      ihave Ho := blk_freeable hal' $$ [Hk Hany]
      · iframe Hk Hany
      sl_regs z hz'
      have hz : Clobbers y z swR := by
        intro j hj
        simp only [swR, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
        rw [← hz']; simp [updX, hj]
      iapply gc_sweep_free o y z (mhdr L S o) hlt hz
        (by rw [← hz']; simp [updX, hy0])
        (by rw [← hz']; simp [updX])
        (by rw [← hz']; simp [updX])
        (by rw [← hz']; simp [updX])
        (by rw [← hz']; simp [updX, hy20])
        (by rw [← hz']; simp [updX, hy21])
        $$ HC HA HK Ho K
    | obj =>
      simp only [objMem, mBody, gcBlk]
      sl_step Hc with Hm
      sl_step Hc
      rw [hy21, if_neg (show ¬ ((4#64 : BitVec 64) = 1#64) by decide)]
      sl_step Hc
      rw [hy22, if_pos rfl]
      icases Hb with (%h | ⟨%sh, %ns, %vs, Hraw, -, -, -⟩)
      · cases h
      ihave ⟨%d, H16, Hd, Hrest⟩ := obj_any (p := o) (vs := vs) $$ Hraw
      sl_step Hc with H16
      sl_step Hc
      sl_regs x hx
      have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
      have hx10 : x 10 = d := by rw [← hx]; sl_simp
      ihave ⟨%os, Hos, HS, He, HA⟩ := allocW_eq.1 $$ HA
      iapply free_any hx0 $$ Hc HA [Hd]
      · rw [hx10]; iexact Hd
      iintro %z0 %hcz HA
      sl_ret hx
      have hz0s : ∀ j, j ∉ callerSaved → z0 j = x j := fun j hj => hcz j hj
      sl_step Hc
      ihave Hany := Hrest $$ H16 [Hm]
      · unfold objMem; iexact Hm
      ihave Ho := blk_freeable hal' $$ [Hk Hany]
      · iframe Hk Hany
      have hz : Clobbers y z0 swR := by
        intro j hj
        simp only [swR, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
        rw [hz0s j (by simp [callerSaved]; omega), ← hx]
        simp [updX, hj]
      iapply gc_sweep_free o y z0 (mhdr L S o) hlt hz
        (by rw [hz0s 0 (by decide), hx0])
        (by rw [hz0s 9 (by decide), ← hx]; simp [updX])
        (by rw [hz0s 8 (by decide), ← hx]; simp [updX])
        (by rw [hz0s 18 (by decide), ← hx]; simp [updX])
        (by rw [hz0s 20 (by decide), ← hx]; simp [updX, hy20])
        (by rw [hz0s 21 (by decide), ← hx]; simp [updX, hy21])
        $$ HC [Hos HS He HA] HK Ho
      · iapply allocW_eq.2; iexists os; iframe
      iexact K
    | _ => cases hc

/-- The sweep loop at `0x40004bc0`, at the object `o` of `L = Ld ++ o :: Lr`. -/
theorem gc_sweep_loop {M : MemF Kind} {L FS S : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (hok : GcOk M L FS) : ∀ (Lr Ld : List Addr) (o : Addr) (y : Nat → BitVec 64),
    L = Ld ++ o :: Lr → y 0 = 0 → y 18 = o → y 20 = linkA (keptL Ld S) → y 21 = 1#64 → y 22 = 4#64 →
    ⊢ □ rtCtx pm -∗ allocW -∗ keptSeg M S (keptL Ld S) -∗
      ([∗list] q ∈ o :: Lr, collE M (mhdr L S) S q) -∗
      (∀ y', ⌜Clobbers y y' swR ∧ y' 20 = linkA (keptL L S)⌝ -∗ allocW -∗
        keptSeg M S (keptL L S) -∗ WP (AExpr.run ⟨0x40004be4#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004bc0#64, y, f⟩) {{ Φ }} := by
  intro Lr
  induction Lr with
  | nil =>
    intro Ld o y hL hy0 hy18 hy20 hy21 hy22
    iintro #HC HA HK Hl K
    ihave ⟨Ho, -⟩ := BigSepL.bigSepL_cons.1 $$ Hl
    iapply gc_sweep_step hok [] Ld o y hL hy0 hy18 hy20 hy21 hy22 $$ HC HA HK Ho
    iintro %y' %⟨hc, -, h20⟩ HA HK
    rw [if_pos rfl]
    have e : keptL L S = keptL (Ld ++ [o]) S := by rw [hL]
    rw [e]
    iapply K $$ %y' [] HA HK
    ipureintro; exact ⟨hc, h20⟩
  | cons o' Lr ih =>
    intro Ld o y hL hy0 hy18 hy20 hy21 hy22
    iintro #HC HA HK Hl K
    ihave ⟨Ho, Hl⟩ := BigSepL.bigSepL_cons.1 $$ Hl
    iapply gc_sweep_step hok (o' :: Lr) Ld o y hL hy0 hy18 hy20 hy21 hy22 $$ HC HA HK Ho
    iintro %y' %⟨hc, h9, h20⟩ HA HK
    rw [if_neg (List.cons_ne_nil _ _)]
    iapply ih (Ld ++ [o]) o' y' (by rw [hL]; simp) (by rw [hc 0 (by decide), hy0])
      (by rw [h9]; rfl) h20 (by rw [hc 21 (by decide), hy21]) (by rw [hc 22 (by decide), hy22])
      $$ HC HA HK Hl
    iintro %y'' %⟨hc', h20'⟩ HA HK
    iapply K $$ %y'' [] HA HK
    ipureintro; exact ⟨hc.trans hc', h20'⟩

/-- The heap's collectible entries, as a list. -/
theorem heap_split {M : MemF Kind} {L FS S : List Addr} (hok : GcOk M L FS) :
    ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S [] none p k) ⊢
      ([∗list] q ∈ L, collE M (mhdr L S) S q) ∗
      [∗map] p ↦ k ∈ PartialMap.filter (fun p _ => decide (p ∉ L)) M, mEnt M (mhdr L S) S [] none p k := by
  refine (bigSepM_list (M0 := M) L M hok.1 (fun q hq => ⟨rfl, ?_⟩)).1.trans (sep_mono ?_ .rfl)
  · obtain ⟨k, hk, -⟩ := (hok.2.1 q).1 hq; exact ⟨k, hk⟩
  · apply BigSepL.bigSepL_mono
    intro i q hq
    have hq := List.mem_of_getElem? hq
    iintro ⟨%k, %hk, H⟩; iexists k; iframe H; ipureintro
    obtain ⟨k', hk', hc⟩ := (hok.2.1 q).1 hq
    rw [hk] at hk'; cases hk'; exact ⟨hk, hc⟩

theorem keptSeg_nil {M : MemF Kind} {S : List Addr} {v : BitVec 64} :
    ptsN gcObjsA (.own 1) rwPerm 8 v ⊢ keptSeg M S (keptL [] S) := by
  unfold keptSeg; simp only [keptL, List.filter_nil, if_pos]
  iintro H; iexists v; iframe H
  iapply BigSepL.bigSepL_nil.2; iempintro

/-- The sweep's result: the kept objects, linked up. -/
abbrev swDone (M : MemF Kind) (L S : List Addr) : IP :=
  iprop(ptsN gcObjsA (.own 1) rwPerm 8 (gcHead (keptL L S)) ∗
    ([∗list] q ∈ keptL L S, collE M (gcNext (keptL L S)) S q) ∗
    [∗map] p ↦ k ∈ PartialMap.filter (fun p _ => decide (p ∉ L)) M, mEnt M (mhdr L S) S [] none p k)

theorem swDone_nil {M : MemF Kind} {S : List Addr} :
    iprop(ptsN gcObjsA (.own 1) rwPerm 8 0 ∗
      [∗map] p ↦ k ∈ PartialMap.filter (fun p _ => decide (p ∉ ([] : List Addr))) M,
        mEnt M (mhdr [] S) S [] none p k) ⊢ swDone M [] S := by
  unfold swDone; simp only [keptL, List.filter_nil, gcHead, List.head?_nil, Option.getD_none]
  iintro ⟨H, H'⟩; iframe H H'
  iapply BigSepL.bigSepL_nil.2; iempintro

set_option maxHeartbeats 8000000 in
/-- The sweep at `0x40004b9c`: free the mark stack, free the dead objects and link up the live
ones. -/
theorem gc_sweep {M : MemF Kind} {L FS S : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} (hok : GcOk M L FS) (y : Nat → BitVec 64) (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr)
    (hsp : (y 2).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ allocW -∗ mstkD (y 10) [] -∗ ptsN gcObjsA (.own 1) rwPerm 8 (gcHead L) -∗
      word8 (y 2 + 8#64) -∗ word8 (y 2) -∗ ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S [] none p k) -∗
      (∀ y', ⌜Clobbers y y' (10 :: swR)⌝ -∗ allocW -∗ word8 (y 2 + 8#64) -∗ word8 (y 2) -∗
        word8 gcCapA -∗ word8 gcNA -∗ word8 gcStkA -∗ swDone M L S -∗
        WP (AExpr.run ⟨0x40004c00#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004b9c#64, y, f⟩) {{ Φ }} := by
  iintro #HC HA Hstk Hg ⟨%w5, H5⟩ ⟨%w6, H6⟩ Hm K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hl, Hrest⟩ := heap_split hok $$ Hm
  unfold mstkD
  icases Hstk with ⟨%cap, %rest, %-, Hcap, Hn, Hsk, Hb⟩
  ihave Hb := mblock_freeable $$ Hb
  sl_step Hc
  sl_regs x hx
  have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
  ihave ⟨%os, Hos, HS, He, HA⟩ := allocW_eq.1 $$ HA
  iapply free_any hx0 $$ Hc HA [Hb]
  · rw [← hx]; sl_simp; iexact Hb
  iintro %z %hcz HA
  sl_ret hx
  have hzs : ∀ j, j ∉ callerSaved → j ≠ 1 → z j = y j := fun j hj h1 => by
    rw [hcz j hj, ← hx]
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    simp [updX, h1]
  have hz3 : z 3 = gpAddr := by rw [hzs 3 (by decide) (by decide), hy3]
  ihave HA := allocW_eq.2 $$ [Hos HS He HA]
  · iexists os; iframe
  sl_step Hc with Hg
  sl_step Hc
  have hz0 : z 0 = 0 := by rw [hcz 0 (by decide), hx0]
  have hz2 : z 2 = y 2 := hzs 2 (by decide) (by decide)
  have hyz : Clobbers y z swR := fun j hj => hzs j (fun h => hj (by simp [swR, h]))
    (fun h => hj (by subst h; simp [swR]))
  rw [hz0]
  rcases L with _ | ⟨o, Lr⟩
  · rw [if_pos (show gcHead [] = 0 from rfl)]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hg
    iapply K $$ %_ [] HA [H5] [H6] [Hcap] [Hn] [Hsk] [Hg Hrest]
    · ipureintro
      refine (hyz.mono fun j h => List.mem_cons_of_mem _ h).trans ?_
      intro j hj
      simp only [swR, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      simp [updX, hj]
    · iexists _; iexact H5
    · iexists _; iexact H6
    · iexists _; iexact Hcap
    · iexists _; iexact Hn
    · iexists _; iexact Hsk
    · iapply swDone_nil; iframe Hg Hrest
  · have ho0 : gcHead (o :: Lr) ≠ 0 := by
      have := (hok.2.2.2.2 o (by simp)).2.1
      show o ≠ 0; intro h; rw [h] at this; simp at this
    rw [if_neg ho0]
    ihave H5 := ptsN_at (show y 2 + 8#64 = z 2 + 8#64 by rw [hz2]) $$ H5
    ihave H6 := ptsN_at (show y 2 = z 2 + 0#64 by rw [hz2]; bv_omega) $$ H6
    sl_step Hc with H5
    sl_step Hc with H6
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    have hga : z 3 + 18446744073709549752#64 = gcObjsA := by rw [hz3]; rfl
    iapply gc_sweep_loop (S := S) hok Lr [] o _ rfl (by simp [updX, hz0]) (by simp [updX]; rfl)
      (by simp [updX, hga]; rfl) (by simp [updX]) (by simp [updX]) $$ HC HA [Hg] Hl
    · iapply keptSeg_nil; iexact Hg
    iintro %y' %⟨hc, h20⟩ HA HK
    ihave ⟨%v, Hlk, Hk⟩ := kept_final (hok.1.filter _) $$ HK
    ihave Hlk := ptsN_at h20.symm $$ Hlk
    have h2 : y' 2 = y 2 := by rw [hc 2 (by decide)]; simp [updX, hz2]
    ihave H5 := ptsN_at (show z 2 + 8#64 = y' 2 + 8#64 by rw [h2, hz2]) $$ H5
    ihave H6 := ptsN_at (show z 2 = y' 2 by rw [h2, hz2]) $$ H6
    sl_step Hc
    sl_step Hc
    sl_step Hc with H5
    sl_step Hc with H6
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hlk
    case hal => rw [h20]; exact linkA_al fun q hq =>
        let h := hok.2.2.2.2 q (List.mem_filter.1 hq).1; ⟨h.1, h.2.1⟩
    have hy0' : y' 0 = 0 := by rw [hc 0 (by decide)]; simp [updX, hz0]
    rw [hy0']
    ihave Hlk := ptsN_at h20 $$ Hlk
    ihave ⟨Hg, Hk⟩ := Hk $$ Hlk
    iapply K $$ %_ [] HA [H5] [H6] [Hcap] [Hn] [Hsk] [Hg Hk Hrest]
    · ipureintro
      intro j hj
      simp only [swR, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      by_cases h21 : j = 21
      · subst h21; simp [updX]; exact hzs 21 (by decide) (by decide)
      by_cases h22 : j = 22
      · subst h22; simp [updX]; exact hzs 22 (by decide) (by decide)
      · simp only [updX, hj, h21, h22, false_and, if_false]
        rw [hc j (by simp [swR, callerSaved, hj])]
        simp only [updX, hj, h21, h22, false_and, if_false]
        exact hyz j (by simp [swR, callerSaved, hj])
    · iexists _; iapply ptsN_at (by rw [h2]) $$ H5
    · iexists _; iapply ptsN_at (by rw [h2]) $$ H6
    · iexists _; iexact Hcap
    · iexists _; iexact Hn
    · iexists _; iexact Hsk
    · unfold swDone keptL; iframe Hg Hk Hrest

end JuicySteak.Sep
