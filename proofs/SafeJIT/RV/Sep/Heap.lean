import SafeJIT.RV.Sep.Intf.Heap
import SafeJIT.RV.Sep.Intf.Runtime
import SafeJIT.RV.Jit.Code
import SafeJIT.RV.Sep.Intf.StrtodTail

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [Holds SafeJIT.Sep.free_any.Stmt]
variable [Holds SafeJIT.Sep.js_error_lit.Stmt]
variable [Holds SafeJIT.Sep.malloc_spec.Stmt]
variable [Holds SafeJIT.Sep.memcpy_spec.Stmt]
variable [Holds SafeJIT.Sep.oom_exit.Stmt]
variable [Holds SafeJIT.Sep.xmalloc_spec.Stmt]

/-! ## The heap -/

/-! ## Property names and shapes

Both are immortal, so they live outside the heap's epochs: the ghost map `G.γs` of the shapes
is allocated once, at boot. -/

section heap
variable [HG : HeapGS]

omit G in
theorem tyIs_agree {p : Addr} {k k' : Kind} : ⊢ tyIs p k -∗ tyIs p k' -∗ ⌜k = k'⌝ := by
  unfold tyIs; iintro H1 H2
  iapply ghost_map_elem_agree HG.γh p _ _ k k'; iframe

theorem objAt_agree {p : Addr} {k k' : Kind} : ⊢ objAt p k -∗ objAt p k' -∗ ⌜k = k'⌝ := by
  unfold objAt; iintro ⟨-, H1, -⟩ ⟨-, H2, -⟩
  iapply tyIs_agree $$ H1 H2

/-! ### Fractions -/

/-! ### Opening the heap -/

omit G HG in
theorem gcNext_ne {L : List Addr} {p q : Addr} (h : q ≠ p) : gcNext (p :: L) q = gcNext L q := by
  simp [gcNext, h]

omit G HG in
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

omit G HG in
/-- A new collectible object, added to the front of `L`. -/
theorem GcOk.coll {M : MemF Kind} {L FS : List Addr} {p : Addr} {k : Kind} (h : GcOk M L FS)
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

omit HG in
theorem anyBytes_word8 {a : Addr} : anyBytes a 8 ⊢ word8 a := by
  unfold anyBytes
  iintro ⟨%bs, %hl, Hb⟩
  obtain ⟨w, hw⟩ := bytesOf_surj (n := 8) hl
  iexists w; rw [ptsN_eq_bytes, hw]; iexact Hb

omit HG in
theorem word8_anyBytes {a : Addr} {w : BitVec (8 * 8)} : ptsN a (.own 1) rwPerm 8 w ⊢ anyBytes a 8 := by
  iintro H; unfold anyBytes; iexists bytesOf 8 w
  isplitr; · ipureintro; simp [bytesOf_length]
  rw [bytesAt, ← ptsN_eq_bytes]; iexact H

omit HG in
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

set_option maxHeartbeats 4000000 in

spec_holds gc_add_spec := by
  unfold heapL gcSt
  iintro #Hc ⟨%M, %L, %FS, Hauth, Hm, %hok, Ho, Hfn, ⟨%cnt, Hcnt⟩, Hlim, Hstk, Hn, Hcap⟩ Ht Hr Hb
    ⟨Hsz, Hpad⟩ K
  unfold mpad
  icases Hpad with ⟨%hpad, Hh, Htl⟩
  ihave ⟨%hw0, Hh⟩ := anyBytes_word8 $$ Hh
  sl_step Hc with Ho
  sl_step Hc with Hh
  sl_step Hc with Hcnt
  sl_step Hc with Ho
  sl_step Hc
  sl_step Hc with Hcnt
  sl_step Hc
  sl_regs z hz
  icases heap_fresh (n := 3) $$ Hm Ht with ⟨%hf, Hm, Ht⟩
  imod heap_ins hf $$ Hauth Ht Hr with ⟨Hauth, #Hty, #Hro, Hmem⟩
  have hcz : Clobbers x z callerSaved := by
    intro j hj; subst hz
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    simp [updX, hj.2.2.2.2.2.2.2.2.1]
  iapply K $$ %z %hcz [Hauth Hm Hmem Hb Hsz Htl Hh Ho Hfn Hcnt Hlim Hstk Hn Hcap]
  · iexists _, (x 10 :: L), FS
    iframe Hauth Hfn Hlim Hstk Hn Hcap
    isplitl [Hm Hmem Hb Hsz Htl Hh]
    · iapply (BigSepM.bigSepM_insert hf).2
      isplitl [Hmem Hb Hsz Htl Hh]
      · unfold heapEnt; iframe Hro Hb
        isplitl [Hmem]; · iapply objMem_hpow; iexact Hmem
        rw [gcNext_self]
        iapply newBlk_gcBlk hk $$ Hsz [] Htl [Hh]
        · ipureintro; exact ⟨hpad.1, hpad.2⟩
        · sl_simp; iexact Hh
      · iapply heapEnts_cons hf $$ Hm
    isplitr; · ipureintro; exact hok.coll hf hk hp
    isplitl [Ho]; · simp only [gcHead, List.head?_cons, Option.getD_some]; sl_simp; iexact Ho
    iexists _; iexact Hcnt
  · unfold objAt
    isplitl []; · ipureintro; exact hp
    iframe Hty Hro

set_option maxHeartbeats 8000000 in

spec_holds gc_add_fn_spec := by
  subst h10
  iintro #Hc #HR #HΦ Hs Hos HS He HA HH Ht Hr Hb K
  ihave ⟨Hs, H2⟩ := (slots_split (a := x 2 - 160) (b := x 2 - 16) 18 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, H2⟩ := slots_succ.1 $$ H2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  iapply xmalloc_spec (x := y) (f := f) (os := os) (Φ := Φ) (pm := pm) (by subst hy; sl_simp; try exact hx0)
    (by subst hy; sl_simp; try exact hgp) (by subst hy; sl_simp; bv_omega) hpm $$ Hc HR HΦ [Hs] Hos HS He HA
  · subst hy; sl_simp; iapply slots_mv (by bv_omega) $$ Hs
  iintro %x1 %hc1 Hm HA Hs Hos HS He
  have hxs : xmSize (y 10) = 16 := by subst hy; sl_simp; rfl
  rw [show y 1 &&& 18446744073709551614#64 = &gc_add_fn+0x18#64 by subst hy; sl_simp]
  ihave Hm := (show mblock (x1 10) (xmSize (y 10)) (List.replicate (xmSize (y 10)) 0) ⊢
    mblock (x1 10) 16 (List.replicate 16 0) by rw [hxs]) $$ Hm
  unfold mblock
  icases Hm with ⟨%hmb, -, -, HB⟩
  ihave ⟨B0, B1⟩ := bytesAt_zeros_split (x1 10) (m := 8) (by omega) $$ HB
  ihave B0 := word_zero _ $$ B0
  ihave B1 := word_zero _ $$ B1
  unfold heapInv heapL gcSt
  icases HH with ⟨%M, %L, %FS, Hauth, Hm, %hok, Ho, ⟨%c, Hfn, #Hreg⟩, Hcnt, Hlim, Hstk, Hn, Hcap⟩
  have hy3 : x1 3 = gpAddr := by rw [hc1 3 (by decide)]; subst hy; sl_simp; try exact hgp
  have hy2 : x1 2 = x 2 - 16 := by rw [hc1 2 (by decide)]; subst hy; sl_simp; bv_omega
  have hy8 : x1 8 = x 10 := by rw [hc1 8 (by decide)]; subst hy; sl_simp
  sl_step Hc with Hfn
  sl_step Hc with H1
  sl_step Hc with B0
  sl_step Hc with H0
  sl_step Hc with B1
  sl_step Hc with Hfn
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  icases heap_fresh (n := 3) $$ Hm Ht with ⟨%hf, Hm, Ht⟩
  imod heap_ins hf $$ Hauth Ht Hr with ⟨Hauth, #Hty, #Hro, Hmem⟩
  imod ptsN_persist 8 _ _ _ $$ B0 with #B0
  imod ptsN_persist 8 _ _ _ $$ B1 with #B1
  have hcz : Clobbers x z callerSaved := by
    intro j hj
    have h1 := hc1 j hj
    subst hz hy
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    simp only [updX] at h1 ⊢
    by_cases a1 : j = 1 <;> by_cases a2 : j = 2 <;> by_cases a8 : j = 8 <;>
      by_cases a10 : j = 10 <;> by_cases a14 : j = 14 <;> simp [*] at h1 ⊢ <;> bv_omega
  iapply K $$ %z %hcz [Hs H0 H1] Hos HS He HA [Hauth Hm Hmem Hb Ho Hfn Hcnt Hlim Hstk Hn Hcap]
  · iapply (slots_split (a := x 2 - 160) (b := x 2 - 16) 18 2 (by bv_omega)).2
    isplitl [Hs]; · iapply slots_mv (by subst hy; sl_simp; bv_omega) $$ Hs
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
    simp only [slots]; iempintro
  · iexists _, L, (x 10 :: FS)
    iframe Hauth Ho Hcnt Hlim Hstk Hn Hcap
    isplitl [Hm Hmem Hb]
    · iapply (BigSepM.bigSepM_insert hf).2
      iframe Hm
      unfold heapEnt; iframe Hro Hb
      isplitl [Hmem]; · iapply objMem_hpow; iexact Hmem
      simp only [gcBlk]; iempintro
    isplitr; · ipureintro; exact hok.fn hf
    iexists _; iframe Hfn
    rw [fnReg]; iexists c
    isplitr
    · ipureintro
      refine ⟨fun h => by rw [h] at hmb; simp at hmb, by omega, by omega⟩
    rw [← hy8]; iframe B0 B1 Hreg
  · unfold objAt
    isplitl []; · ipureintro; exact hp
    iframe Hty Hro

/-- Read access to the type word of a live object. -/
theorem heap_ty {LS : List Addr} {p : Addr} {k : Kind} :
    ⊢ heapL LS -∗ objAt p k -∗ ∃ dq, ptsN p dq rwPerm 4 k.code ∗ (ptsN p dq rwPerm 4 k.code -∗ heapL LS) := by
  iintro HH #Ho
  icases heap_view $$ HH Ho with ⟨%dq, Hv, Hcl⟩
  icases objView_ty $$ Hv with ⟨Ht, Hv⟩
  iexists dq; iframe Ht
  iintro Ht
  iapply Hcl; iapply Hv $$ Ht

/-! ## The runtime's context and world -/

spec_holds free_rt := by
  iintro #Hc HW Hb K
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HW⟩
  iapply free_any hx0 $$ Hc HA Hb
  iintro %x' %hc HA
  iapply K $$ %x' %hc
  iexists os; iframe Hos HS He HA HW

/-! ## Strings -/

set_option maxHeartbeats 4000000 in

spec_holds str_new_specL := by
  unfold rtCtx rtWorldL
  iintro #⟨%hpm, Hc, HF, HR, -, HI⟩ #HΦ Hs ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ Hb K
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hf
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hbig
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave HM := roImg_str (pm := pm) 2728 strLenMsg (by decide +kernel) (by decide) $$ HI
    iapply js_error_lit (fs := strLenMsg) (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
      (by sl_simp; bv_omega) (by sl_simp; bv_omega) hpm hpm (by decide) (by decide) (by decide)
      $$ Hc HF HR [Hs] Hos HS [HM] Hbn Hd HΦ
    · sl_simp; iapply slots_mv (by bv_omega) $$ Hs
    · sl_simp; iexact HM
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 80) 164 6 (by bv_omega)).1 $$ Hs
    iapply malloc_spec _ f os (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
      (by sl_simp; bv_omega) $$ Hc Hos He HA [H6]
    · sl_simp; iapply slots_mv (by bv_omega) $$ H6
    iintro %x' %hc Hm HA H6 Hos He
    have h2 : x' 2 = x 2 - 32 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
    have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
    have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; try exact hgp
    sl_simp
    sl_step Hc
    sl_step Hc
    sl_cases hz
    · ihave Hs := (slots_split (a := x 2 - 1392) (b := x 2 - 80) 164 6 (by bv_omega)).2 $$ [Hs H6]
      · iframe Hs; iapply slots_mv (by bv_omega) $$ H6
      ihave ⟨-, Hs⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 160) 154 16 (by bv_omega)).1 $$ Hs
      iapply oom_exit (Φ := Φ) _ (by sl_simp; try exact h0) (by sl_simp; try exact h3)
        (by sl_simp; rw [h2]; bv_omega) hpm (.inr (.inl rfl)) $$ Hc HR [Hs] Hos HS HΦ
      sl_simp; iapply slots_mv (by bv_omega) $$ Hs
    icases Hm with (%hm | Hm)
    · exact absurd hm hz
    have hL : (x 11 + 9#64).toNat = (x 11).toNat + 9 := by bv_omega
    rw [hL]
    unfold mblock
    icases Hm with ⟨%hmb, Hsz, Hpad, Hm⟩
    ihave ⟨Ht, Hl, Hm, Hn⟩ := str_blk $$ Hm
    have h10 : (updX x' 8 (x' 10)) 10 = x' 10 := by sl_simp
    have h8 : (updX x' 8 (x' 10)) 8 = x' 10 := by sl_simp
    sl_step Hc
    sl_step Hc
    sl_step Hc
    have h9 : x' 9 = x 11 := by rw [hc 9 (by decide)]; sl_simp
    have h18 : x' 18 = x 10 := by rw [hc 18 (by decide)]; sl_simp
    have h8' : x' 8 = x 8 := by rw [hc 8 (by decide)]; sl_simp
    ihave Hn := ptsN_mv (b := x' 10 + x' 9 + 8#64) (by rw [h9]; bv_omega) $$ Hn
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have M := memcpy_spec y f dq ps rwPerm hps rfl rfl bs (List.replicate (x 11).toNat 0)
      (by simp [hlen]) (by rw [hlen]; exact (x 11).isLt)
      (by subst hy; sl_simp; rw [h9, hlen]; simp) (by subst hy; sl_simp <;> exact h0) Φ
    subst hy
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
    ihave Hb := (show bytesQ (x 10) dq ps bs ⊢ bytesQ (x' 18) dq ps bs from h18 ▸ .rfl) $$ Hb
    iapply M $$ Hc Hb Hm
    iintro Hb Hm %x'' %hcl'
    rw [clobbers_eq hcl' (by decide)]
    simp only [callerSaved, List.foldl]
    sl_simp
    ihave Hn := (show ptsN (x' 10 + x' 9 + 8#64) (.own 1) rwPerm 1 0#8 ⊢
        bytesQ (x' 10 + 8#64 + BitVec.ofNat 64 bs.length) (.own 1) rwPerm [0] from by
      rw [ptsN_eq_bytes, h9, hlen, show x' 10 + x 11 + 8#64 = x' 10 + 8#64 + BitVec.ofNat 64 (x 11).toNat by
        simp; bv_omega]; exact .rfl) $$ Hn
    ihave Hm := (bytesQ_append bs [0] _).2 $$ [Hm Hn]
    · iframe
    iapply wp_ptsN_user (n := 3) $$ Ht
    iintro %hu Ht
    have hp : (x' 10).toNat % 16 = 0 ∧ 16 ≤ (x' 10).toNat ∧ (x' 10).toNat < 2 ^ 47 := by
      refine ⟨hmb.1, hmb.2.1, ?_⟩
      simpa [UserAddr, Sys.userTop] using hu.1
    ihave Ht := (show ptsN (x' 10) (.own 1) rwPerm (3+1) 0#32 ⊢
      ptsN (x' 10) (.own 1) rwPerm 4 (Kind.str bs).code from .rfl) $$ Ht
    sl_step Hc; sl_step Hc
    sl_regs w hw
    have GA := gc_add_spec (LS := LS) (x := w) (f := f) (Φ := Φ) (k := .str bs) trivial
      (by subst hw; sl_simp <;> exact h0) (by subst hw; sl_simp <;> exact h3) (by subst hw; sl_simp <;> exact hp)
    subst hw
    try simp (disch := decide) only [updX_same, updX_ne] at GA
    iapply GA $$ Hc HH Ht [Hl Hm] [] [Hsz Hpad]
    · simp only [objRest]
      isplitr
      · ipureintro; simp only [maxStrLen]; bv_omega
      isplitl [Hl]
      · rw [h9, show BitVec.extractLsb' 0 32 (x 11) = BitVec.ofNat 32 bs.length by
          rw [hlen]; apply BitVec.eq_of_toNat_eq; simp]
        iexact Hl
      · iexact Hm
    · simp only [objBody]; iempintro
    · simp only [newBlk, Kind.bsz]; rw [hlen]; iframe
    iintro %y %hcy HH #Ho
    rw [clobbers_eq hcy (by decide)]
    simp only [callerSaved, List.foldl]
    sl_simp
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_step Hc; sl_step Hc; sl_step Hc
    sl_regs z hz
    have hcz : Clobbers x z callerSaved := by
      intro j hj
      by_cases h2j : j = 2
      · subst h2j hz; simp [updX, h2]; try bv_omega
      have hj' := hc j hj
      subst hz
      unfold callerSaved at hj
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      simp only [updX] at hj' ⊢
      by_cases a1 : j = 18 <;> by_cases a2 : j = 9 <;> by_cases a3 : j = 8 <;>
        by_cases a4 : j = 1 <;> simp [*] at hj' ⊢ <;> omega
    have hz10 : z 10 = x' 10 := by subst hz; sl_simp
    have hz2 : z 2 = x 2 := by subst hz; sl_simp; rw [h2]; bv_omega
    ihave Hb := (show bytesQ (x' 18) dq ps bs ⊢ bytesQ (x 10) dq ps bs from h18 ▸ .rfl) $$ Hb
    ihave Hs := (slots_split (a := x 2 - 1392) (b := x 2 + 18446744073709551584#64 - 48) 164 6
      (by bv_omega)).2 $$ [Hs H6]
    · iframe
    ihave Ho2 := (show objAt (x' 10) (.str bs) ⊢ objAt (z 10) (.str bs) from hz10 ▸ .rfl) $$ Ho
    iapply K $$ %z %hcz Ho2 Hb [Hs H0 H1 H2 H3] [Hos HS He HA HH Hbn Hd Hsd]
    · iapply (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).2
      isplitl [Hs]; · iexact Hs
      iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
      iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
      iapply slots_succ.2; isplitl [H2]; · iexists _; iexact H2
      iapply slots_succ.2; isplitl [H3]; · iexists _; iexact H3
      simp only [slots]; iempintro
    · unfold rtWorldL; iexists os; iframe

spec_holds str_new_spec := by
  iintro #HC #HΦ Hs HW Hb K
  iapply str_new_specL (LS := []) hx0 hgp hsp hsl hps hlen $$ HC HΦ Hs [HW] Hb
  · iapply (show rtWorld ⊢ rtWorldL [] from .rfl) $$ HW
  iintro %x' %hc Ho Hb Hs HW
  iapply K $$ %x' %hc Ho Hb Hs [HW]
  iapply (show rtWorldL [] ⊢ rtWorld from .rfl) $$ HW

set_option maxHeartbeats 4000000 in

spec_holds str_value_spec := by
  unfold rtCtx rtWorld
  iintro #⟨%hpm, Hc, HF, HR, -, HI⟩ #HΦ Hs ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ Hb K
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hf
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hbig
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave HM := roImg_str (pm := pm) 2728 strLenMsg (by decide +kernel) (by decide) $$ HI
    iapply js_error_lit (fs := strLenMsg) (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
      (by sl_simp; bv_omega) (by sl_simp; bv_omega) hpm hpm (by decide) (by decide) (by decide)
      $$ Hc HF HR [Hs] Hos HS [HM] Hbn Hd HΦ
    · sl_simp; iapply slots_mv (by bv_omega) $$ Hs
    · sl_simp; iexact HM
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 80) 164 6 (by bv_omega)).1 $$ Hs
    iapply malloc_spec _ f os (by sl_simp; try exact hx0) (by sl_simp; try exact hgp)
      (by sl_simp; bv_omega) $$ Hc Hos He HA [H6]
    · sl_simp; iapply slots_mv (by bv_omega) $$ H6
    iintro %x' %hc Hm HA H6 Hos He
    have h2 : x' 2 = x 2 - 32 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
    have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
    have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; try exact hgp
    sl_simp
    sl_step Hc
    sl_step Hc
    sl_cases hz
    · ihave Hs := (slots_split (a := x 2 - 1392) (b := x 2 - 80) 164 6 (by bv_omega)).2 $$ [Hs H6]
      · iframe Hs; iapply slots_mv (by bv_omega) $$ H6
      ihave ⟨-, Hs⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 160) 154 16 (by bv_omega)).1 $$ Hs
      iapply oom_exit (Φ := Φ) _ (by sl_simp; try exact h0) (by sl_simp; try exact h3)
        (by sl_simp; rw [h2]; bv_omega) hpm (.inr (.inr (.inl rfl))) $$ Hc HR [Hs] Hos HS HΦ
      sl_simp; iapply slots_mv (by bv_omega) $$ Hs
    icases Hm with (%hm | Hm)
    · exact absurd hm hz
    have hL : (x 11 + 9#64).toNat = (x 11).toNat + 9 := by bv_omega
    rw [hL]
    unfold mblock
    icases Hm with ⟨%hmb, Hsz, Hpad, Hm⟩
    ihave ⟨Ht, Hl, Hm, Hn⟩ := str_blk $$ Hm
    have h10 : (updX x' 8 (x' 10)) 10 = x' 10 := by sl_simp
    have h8 : (updX x' 8 (x' 10)) 8 = x' 10 := by sl_simp
    sl_step Hc
    sl_step Hc
    sl_step Hc
    have h9 : x' 9 = x 11 := by rw [hc 9 (by decide)]; sl_simp
    have h18 : x' 18 = x 10 := by rw [hc 18 (by decide)]; sl_simp
    have h8' : x' 8 = x 8 := by rw [hc 8 (by decide)]; sl_simp
    ihave Hn := ptsN_mv (b := x' 10 + x' 9 + 8#64) (by rw [h9]; bv_omega) $$ Hn
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    have M := memcpy_spec y f dq ps rwPerm hps rfl rfl bs (List.replicate (x 11).toNat 0)
      (by simp [hlen]) (by rw [hlen]; exact (x 11).isLt)
      (by subst hy; sl_simp; rw [h9, hlen]; simp) (by subst hy; sl_simp <;> exact h0) Φ
    subst hy
    simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot] at M
    ihave Hb := (show bytesQ (x 10) dq ps bs ⊢ bytesQ (x' 18) dq ps bs from h18 ▸ .rfl) $$ Hb
    iapply M $$ Hc Hb Hm
    iintro Hb Hm %x'' %hcl'
    rw [clobbers_eq hcl' (by decide)]
    simp only [callerSaved, List.foldl]
    sl_simp
    ihave Hn := (show ptsN (x' 10 + x' 9 + 8#64) (.own 1) rwPerm 1 0#8 ⊢
        bytesQ (x' 10 + 8#64 + BitVec.ofNat 64 bs.length) (.own 1) rwPerm [0] from by
      rw [ptsN_eq_bytes, h9, hlen, show x' 10 + x 11 + 8#64 = x' 10 + 8#64 + BitVec.ofNat 64 (x 11).toNat by
        simp; bv_omega]; exact .rfl) $$ Hn
    ihave Hm := (bytesQ_append bs [0] _).2 $$ [Hm Hn]
    · iframe
    iapply wp_ptsN_user (n := 3) $$ Ht
    iintro %hu Ht
    have hp : (x' 10).toNat % 16 = 0 ∧ 16 ≤ (x' 10).toNat ∧ (x' 10).toNat < 2 ^ 47 := by
      refine ⟨hmb.1, hmb.2.1, ?_⟩
      simpa [UserAddr, Sys.userTop] using hu.1
    ihave Ht := (show ptsN (x' 10) (.own 1) rwPerm (3+1) 0#32 ⊢
      ptsN (x' 10) (.own 1) rwPerm 4 (Kind.str bs).code from .rfl) $$ Ht
    sl_step Hc; sl_step Hc
    sl_regs w hw
    have GA := gc_add_spec (LS := []) (x := w) (f := f) (Φ := Φ) (k := .str bs) trivial
      (by subst hw; sl_simp <;> exact h0) (by subst hw; sl_simp <;> exact h3) (by subst hw; sl_simp <;> exact hp)
    subst hw
    try simp (disch := decide) only [updX_same, updX_ne] at GA
    iapply GA $$ Hc HH Ht [Hl Hm] [] [Hsz Hpad]
    · simp only [objRest]
      isplitr
      · ipureintro; simp only [maxStrLen]; bv_omega
      isplitl [Hl]
      · rw [h9, show BitVec.extractLsb' 0 32 (x 11) = BitVec.ofNat 32 bs.length by
          rw [hlen]; apply BitVec.eq_of_toNat_eq; simp]
        iexact Hl
      · iexact Hm
    · simp only [objBody]; iempintro
    · simp only [newBlk, Kind.bsz]; rw [hlen]; iframe
    iintro %y %hcy HH #Ho
    rw [clobbers_eq hcy (by decide)]
    simp only [callerSaved, List.foldl]
    sl_simp
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_regs z hz
    have hcz : Clobbers x z callerSaved := by
      intro j hj
      by_cases h2j : j = 2
      · subst h2j hz; simp [updX, h2]; try bv_omega
      have hj' := hc j hj
      subst hz
      unfold callerSaved at hj
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      simp only [updX] at hj' ⊢
      by_cases a1 : j = 18 <;> by_cases a2 : j = 9 <;> by_cases a3 : j = 8 <;>
        by_cases a4 : j = 1 <;> simp [*] at hj' ⊢ <;> omega
    have hz10 : z 10 = objTag ||| x' 10 := by subst hz; sl_simp; simp only [objTag]; bv_decide
    have hz2 : z 2 = x 2 := by subst hz; sl_simp; rw [h2]; bv_omega
    ihave Hb := (show bytesQ (x' 18) dq ps bs ⊢ bytesQ (x 10) dq ps bs from h18 ▸ .rfl) $$ Hb
    ihave Hs := (slots_split (a := x 2 - 1392) (b := x 2 + 18446744073709551584#64 - 48) 164 6
      (by bv_omega)).2 $$ [Hs H6]
    · iframe
    iapply K $$ %z %(x' 10) %hcz %hz10 Ho Hb [Hs H0 H1 H2 H3] [Hos HS He HA HH Hbn Hd Hsd]
    · iapply (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).2
      isplitl [Hs]; · iexact Hs
      iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
      iapply slots_succ.2; isplitl [H1]; · iexists _; iexact H1
      iapply slots_succ.2; isplitl [H2]; · iexists _; iexact H2
      iapply slots_succ.2; isplitl [H3]; · iexists _; iexact H3
      simp only [slots]; iempintro
    · unfold rtWorld; iexists os; iframe

end heap

end SafeJIT.Sep
