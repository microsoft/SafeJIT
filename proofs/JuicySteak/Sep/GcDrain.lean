/-
`gc`'s drain loop: pop arrays off the mark stack and mark their elements.
-/
import JuicySteak.Sep.GcRoots

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- Take the body of the array `a` popped off the mark stack, to scan it. -/
theorem drain_open {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {a : Addr}
    (hk : get? M a = some .arr) :
    ([∗map] q ↦ k ∈ M, mEnt M H S (T ++ [a]) none q k) ⊢
      (∃ vs, arrRaw a vs ∗ □ ([∗list] v ∈ vs, valOk v)) ∗
        [∗map] q ↦ k ∈ M, mEnt M H S T (some a) q k := by
  iintro Hm
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  simp only [mBody]
  icases Hb with (%h | ⟨%vs, Hr, #Hv, -⟩)
  · cases h
  isplitl [Hr]
  · iexists vs; iframe Hr; imodintro; iexact Hv
  iapply Hcl $$ [] [Hmem Hk]
  · imodintro; iintro %q %v %_ %hne Hq
    iapply mEnt_scan (C := none) (by simp)
    iapply mEnt_mono (S := S) (T := T ++ [a]) (fun _ h => h) ?_ rfl $$ Hq
    intro h1 h2; refine ⟨h1, ?_⟩
    simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h2, hne⟩
  · rw [mEnt_eq]; simp only [mBody]; iframe Hro Hmem Hk; ileft; ipureintro; trivial

/-- Put back the body of the scanned array `a`, whose elements are now marked. -/
theorem drain_close {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {a : Addr}
    {vs : List (BitVec 64)} (hk : get? M a = some .arr) (hm : ∀ v ∈ vs, MarkedV M S v) :
    ([∗map] q ↦ k ∈ M, mEnt M H S T (some a) q k) ⊢ arrRaw a vs -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      [∗map] q ↦ k ∈ M, mEnt M H S T none q k := by
  iintro Hm Hr #Hv
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, -, Hk⟩
  iapply Hcl $$ [] [Hmem Hk Hr]
  · imodintro; iintro %q %v %_ %hne Hq
    iapply mEnt_scan (C := some a) (fun h => hne (Option.some.inj h).symm) $$ Hq
  · rw [mEnt_eq]; simp only [mBody]; iframe Hro Hmem Hk; iright; iexists vs; iframe Hr Hv
    ipureintro; exact fun _ _ => hm

omit HG in
/-- A shape's property count. -/
theorem shapeAt_nprops {s : Addr} {ns : List Nat} {n : Nat} (h : ns.length = n) :
    shapeAt s ns ⊢ ptsN (s + 12#64) .discard rwPerm 4 (BitVec.ofNat 32 n) := by
  subst h
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨-, -, -, H⟩; iexact H
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, -, -, -, -, -, H, -⟩; iexact H

omit HG in
theorem shapeAt_al {s : Addr} {ns : List Nat} : shapeAt s ns ⊢ ⌜s.toNat % 8 = 0⌝ := by
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨%h, -⟩; ipureintro; subst h; decide
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, %h, -⟩; ipureintro; exact h.2.1

omit G HG in
theorem al12 {s : Addr} (h : s.toNat % 8 = 0) : (s + 12#64).toNat % 4 = 0 := by
  rw [BitVec.toNat_add]; simp; omega

/-- Take the body of the object `a` popped off the mark stack, to scan it. -/
theorem drain_openO {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {a : Addr}
    (hk : get? M a = some .obj) :
    ([∗map] q ↦ k ∈ M, mEnt M H S (T ++ [a]) none q k) ⊢
      (∃ sh ns vs, objRaw a sh ns vs ∗ □ shapeAt sh ns ∗ □ ([∗list] v ∈ vs, valOk v)) ∗
        [∗map] q ↦ k ∈ M, mEnt M H S T (some a) q k := by
  iintro Hm
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  simp only [mBody]
  icases Hb with (%h | ⟨%sh, %ns, %vs, Hr, #Hs, #Hv, -⟩)
  · cases h
  isplitl [Hr]
  · iexists sh, ns, vs; iframe Hr; isplitl
    · imodintro; iexact Hs
    · imodintro; iexact Hv
  iapply Hcl $$ [] [Hmem Hk]
  · imodintro; iintro %q %v %_ %hne Hq
    iapply mEnt_scan (C := none) (by simp)
    iapply mEnt_mono (S := S) (T := T ++ [a]) (fun _ h => h) ?_ rfl $$ Hq
    intro h1 h2; refine ⟨h1, ?_⟩
    simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h2, hne⟩
  · rw [mEnt_eq]; simp only [mBody]; iframe Hro Hmem Hk; ileft; ipureintro; trivial

/-- Put back the body of the scanned object `a`, whose properties are now marked. -/
theorem drain_closeO {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {a sh : Addr}
    {ns : List Nat} {vs : List (BitVec 64)} (hk : get? M a = some .obj) (hm : ∀ v ∈ vs, MarkedV M S v) :
    ([∗map] q ↦ k ∈ M, mEnt M H S T (some a) q k) ⊢ objRaw a sh ns vs -∗ □ shapeAt sh ns -∗
      □ ([∗list] v ∈ vs, valOk v) -∗ [∗map] q ↦ k ∈ M, mEnt M H S T none q k := by
  iintro Hm Hr #Hs #Hv
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, -, Hk⟩
  iapply Hcl $$ [] [Hmem Hk Hr]
  · imodintro; iintro %q %v %_ %hne Hq
    iapply mEnt_scan (C := some a) (fun h => hne (Option.some.inj h).symm) $$ Hq
  · rw [mEnt_eq]; simp only [mBody]; iframe Hro Hmem Hk; iright; iexists sh, ns, vs; iframe Hr Hs Hv
    ipureintro; exact fun _ _ => hm

omit G HG in
theorem ult32 (x y : BitVec 32) (hx : x < 0x80000000#32) (hy : y < 0x80000000#32) :
    (BitVec.signExtend 64 x < BitVec.signExtend 64 y) ↔ x < y := by
  bv_decide

omit G HG in
theorem ult_small (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a)) <
      BitVec.signExtend 64 (BitVec.ofNat 32 b)) ↔ a < b := by
  have e : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 a) = BitVec.ofNat 32 a := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, ult32 _ _ (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega)]
  simp [BitVec.lt_def]; omega

set_option maxHeartbeats 8000000 in
/-- The scan of the array `a` at `0x40004c6c`, from element `j` on. -/
theorem gc_scan_loop {M : MemF Kind} {L FS : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} {a : Addr} {vs : List (BitVec 64)} (hok : GcOk M L FS) : ∀ (k j : Nat)
    (y : Nat → BitVec 64) (S T : List Addr), j + k + 1 = vs.length → y 0 = 0 → y 3 = gpAddr →
    (y 2).toNat % 16 = 0 → y 8 = BitVec.ofNat 64 j → y 9 = a → a.toNat % 8 = 0 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗ arrRaw a vs -∗
      slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S T (some a) -∗
      (∀ y' S' T', ⌜Clobbers y y' (1 :: 8 :: callerSaved) ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ i (h : i < vs.length), j ≤ i → MarkedV M S' vs[i]⌝ -∗
        arrRaw a vs -∗ slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' (some a) -∗
        WP (AExpr.run ⟨0x40004c90#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004c6c#64, y, f⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro j y S T hjk hy0 hgp hsp hy8 ha hal
    subst ha
    iintro #HC #HΦ #Hvs Hr Hsl HA HM K
    ihave #Hc := rtCtx_text $$ HC
    unfold arrRaw
    icases Hr with ⟨%cap, %d, %rest, %hc, Hlen, Hcap, Hpad, Hd, Hb⟩
    unfold mblock
    icases Hb with ⟨%hmb, Hbh, Hbp, Hb⟩
    have hj : j < vs.length := by omega
    ihave ⟨He, Hbc⟩ := arr_elem vs rest j d hj $$ Hb
    sl_step Hc with Hd
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hy8, shl3]
    sl_step Hc with He
    ihave Hb := Hbc $$ He
    sl_step Hc
    sl_regs x hx
    have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
    have hx3 : x 3 = gpAddr := by rw [← hx]; sl_simp; try exact hgp
    have hx2 : x 2 = y 2 := by rw [← hx]; sl_simp
    have hx10 : x 10 = vs[j] := by rw [← hx]; sl_simp
    iapply gc_mark_spec (C := some (y 9)) hok hx0 hx3 (by rw [hx2]; exact hsp) $$ HC HΦ [] [Hsl] HA HM
    · rw [hx10]; iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hj)) $$ Hvs
    · rw [hx2]; iexact Hsl
    iintro %z %S1 %T1 %⟨hcz, hS1, hm1⟩ Hsl HA HM
    sl_ret hx
    have hz8 : z 8 = BitVec.ofNat 64 j + 1#64 := by rw [hcz 8 (by decide), ← hx]; sl_simp; try rw [hy8]
    have hz9 : z 9 = y 9 := by rw [hcz 9 (by decide), ← hx]; sl_simp
    have hz0 : z 0 = 0 := (hcz 0 (by decide)).trans hx0
    have hz3 : z 3 = gpAddr := (hcz 3 (by decide)).trans hx3
    have hz2 : z 2 = y 2 := (hcz 2 (by decide)).trans hx2
    rw [← hz9]
    sl_step Hc with Hlen
    sl_step Hc
    sl_step Hc
    have e8 : z 8 = BitVec.ofNat 64 (j + 1) := by
      rw [hz8]; apply BitVec.eq_of_toNat_eq; simp; try omega
    rw [e8]
    rw [if_neg (by rw [ult_small _ _ (by omega) (by omega)]; omega)]
    sl_regs w hw
    iapply K $$ %w %S1 %T1 [] [Hlen Hcap Hpad Hd Hbh Hbp Hb] [Hsl] HA [HM]
    · ipureintro
      refine ⟨?_, hS1, fun i hi hji => ?_⟩
      · intro i hi
        have hi' : i ∉ callerSaved := fun h => hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        have hci := hcz i hi'
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hi
        rw [← hw]; simp [updX, hi]; rw [hci, ← hx]; simp [updX, hi]
      · have : i = j := by omega
        subst this; rw [← hx10]; exact hm1
    · iexists cap, d, rest; iframe Hlen Hcap Hpad Hd Hbh Hbp Hb
      isplitl []
      · ipureintro; exact hc
      · ipureintro; exact hmb
    · rw [← hx2]; iexact Hsl
    · rw [hz9]; iexact HM
  | succ k ih =>
    intro j y S T hjk hy0 hgp hsp hy8 ha hal
    subst ha
    iintro #HC #HΦ #Hvs Hr Hsl HA HM K
    ihave #Hc := rtCtx_text $$ HC
    unfold arrRaw
    icases Hr with ⟨%cap, %d, %rest, %hc, Hlen, Hcap, Hpad, Hd, Hb⟩
    unfold mblock
    icases Hb with ⟨%hmb, Hbh, Hbp, Hb⟩
    have hj : j < vs.length := by omega
    ihave ⟨He, Hbc⟩ := arr_elem vs rest j d hj $$ Hb
    sl_step Hc with Hd
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hy8, shl3]
    sl_step Hc with He
    ihave Hb := Hbc $$ He
    sl_step Hc
    sl_regs x hx
    have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
    have hx3 : x 3 = gpAddr := by rw [← hx]; sl_simp; try exact hgp
    have hx2 : x 2 = y 2 := by rw [← hx]; sl_simp
    have hx10 : x 10 = vs[j] := by rw [← hx]; sl_simp
    iapply gc_mark_spec (C := some (y 9)) hok hx0 hx3 (by rw [hx2]; exact hsp) $$ HC HΦ [] [Hsl] HA HM
    · rw [hx10]; iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hj)) $$ Hvs
    · rw [hx2]; iexact Hsl
    iintro %z %S1 %T1 %⟨hcz, hS1, hm1⟩ Hsl HA HM
    sl_ret hx
    have hz8 : z 8 = BitVec.ofNat 64 j + 1#64 := by rw [hcz 8 (by decide), ← hx]; sl_simp; try rw [hy8]
    have hz9 : z 9 = y 9 := by rw [hcz 9 (by decide), ← hx]; sl_simp
    have hz0 : z 0 = 0 := (hcz 0 (by decide)).trans hx0
    have hz3 : z 3 = gpAddr := (hcz 3 (by decide)).trans hx3
    have hz2 : z 2 = y 2 := (hcz 2 (by decide)).trans hx2
    rw [← hz9]
    sl_step Hc with Hlen
    sl_step Hc
    sl_step Hc
    have e8 : z 8 = BitVec.ofNat 64 (j + 1) := by
      rw [hz8]; apply BitVec.eq_of_toNat_eq; simp; try omega
    rw [e8]
    rw [if_pos (by rw [ult_small _ _ (by omega) (by omega)]; omega)]
    sl_regs w hw
    have hwc : Clobbers z w callerSaved := by
      intro i hi
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hi
      rw [← hw]; simp [updX, hi]
    have hw8 : w 8 = BitVec.ofNat 64 (j + 1) := by rw [hwc 8 (by decide), e8]
    have hw9 : w 9 = y 9 := by rw [hwc 9 (by decide), hz9]
    have hw0 : w 0 = 0 := by rw [hwc 0 (by decide), hz0]
    have hw3 : w 3 = gpAddr := by rw [hwc 3 (by decide), hz3]
    have hw2 : w 2 = y 2 := by rw [hwc 2 (by decide), hz2]
    iapply ih (j + 1) w S1 T1 (by omega) hw0 hw3 (by rw [hw2]; exact hsp) hw8 hw9 hal
      $$ HC HΦ Hvs [Hlen Hcap Hpad Hd Hbh Hbp Hb] [Hsl] HA [HM] [K]
    · unfold arrRaw mblock; rw [hz9]; iexists cap, d, rest; iframe Hlen Hcap Hpad Hd Hbh Hbp Hb
      isplitl []
      · ipureintro; exact hc
      · ipureintro; exact hmb
    · rw [hw2, ← hx2]; iexact Hsl
    · rw [hz9]; iexact HM
    unfold arrRaw mblock; rw [hz9]
    iintro %y' %S' %T' %⟨hc', hS', hm'⟩ Hr Hsl HA HM
    iapply K $$ %y' %S' %T' [] Hr [Hsl] HA HM
    · ipureintro
      refine ⟨?_, fun p h => hS' p (hS1 p h), fun i hi hji => ?_⟩
      · intro i hi
        have hi' : i ∉ callerSaved := fun h => hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        rw [hc' i hi, hwc i hi', hcz i hi', ← hx]
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hi
        simp [updX, hi]
      · rcases Nat.eq_or_lt_of_le hji with h | h
        · subst h; rw [← hx10]; exact MarkedV.mono hm1 hS'
        · exact hm' i hi h
    · rw [hw2]; iexact Hsl

set_option maxHeartbeats 8000000 in
/-- The scan of the object `a` at `0x40004b68`, from slot `j` on. -/
theorem gc_oscan_loop {M : MemF Kind} {L FS : List Addr} {f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} {a sh : Addr} {ns : List Nat} {vs : List (BitVec 64)} (hok : GcOk M L FS) : ∀ (k j : Nat)
    (y : Nat → BitVec 64) (S T : List Addr), j + k + 1 = vs.length → y 0 = 0 → y 3 = gpAddr →
    (y 2).toNat % 16 = 0 → y 8 = BitVec.ofNat 64 j → y 9 = a → a.toNat % 8 = 0 → sh.toNat % 8 = 0 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      □ ptsN (sh + 12#64) .discard rwPerm 4 (BitVec.ofNat 32 vs.length) -∗ objRaw a sh ns vs -∗
      slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S T (some a) -∗
      (∀ y' S' T', ⌜Clobbers y y' (1 :: 8 :: callerSaved) ∧ (∀ p ∈ S, p ∈ S') ∧
          ∀ i (h : i < vs.length), j ≤ i → MarkedV M S' vs[i]⌝ -∗
        objRaw a sh ns vs -∗ slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' (some a) -∗
        WP (AExpr.run ⟨0x40004b90#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40004b68#64, y, f⟩) {{ Φ }} := by
  intro k
  induction k with
  | zero =>
    intro j y S T hjk hy0 hgp hsp hy8 ha hal hsh
    have hsh12 := al12 hsh
    subst ha
    iintro #HC #HΦ #Hvs #Hnp Hr Hsl HA HM K
    ihave #Hc := rtCtx_text $$ HC
    unfold objRaw
    icases Hr with ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hd, Hb⟩
    unfold mblock
    icases Hb with ⟨%hmb, Hbh, Hbp, Hb⟩
    have hj : j < vs.length := by omega
    ihave ⟨He, Hbc⟩ := arr_elem vs rest j d hj $$ Hb
    sl_step Hc with Hd
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hy8, shl3]
    sl_step Hc with He
    ihave Hb := Hbc $$ He
    sl_step Hc
    sl_regs x hx
    have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
    have hx3 : x 3 = gpAddr := by rw [← hx]; sl_simp; try exact hgp
    have hx2 : x 2 = y 2 := by rw [← hx]; sl_simp
    have hx10 : x 10 = vs[j] := by rw [← hx]; sl_simp
    iapply gc_mark_spec (C := some (y 9)) hok hx0 hx3 (by rw [hx2]; exact hsp) $$ HC HΦ [] [Hsl] HA HM
    · rw [hx10]; iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hj)) $$ Hvs
    · rw [hx2]; iexact Hsl
    iintro %z %S1 %T1 %⟨hcz, hS1, hm1⟩ Hsl HA HM
    sl_ret hx
    have hz8 : z 8 = BitVec.ofNat 64 j + 1#64 := by rw [hcz 8 (by decide), ← hx]; sl_simp; try rw [hy8]
    have hz9 : z 9 = y 9 := by rw [hcz 9 (by decide), ← hx]; sl_simp
    have hz0 : z 0 = 0 := (hcz 0 (by decide)).trans hx0
    have hz3 : z 3 = gpAddr := (hcz 3 (by decide)).trans hx3
    have hz2 : z 2 = y 2 := (hcz 2 (by decide)).trans hx2
    rw [← hz9]
    sl_step Hc with Hsh
    sl_step Hc
    sl_step Hc with Hnp
    sl_step Hc
    have e8 : z 8 = BitVec.ofNat 64 (j + 1) := by
      rw [hz8]; apply BitVec.eq_of_toNat_eq; simp; try omega
    rw [e8]
    rw [if_neg (by rw [ult_small _ _ (by omega) (by omega)]; omega)]
    sl_regs w hw
    iapply K $$ %w %S1 %T1 [] [Hcap Hsh Hd Hbh Hbp Hb] [Hsl] HA [HM]
    · ipureintro
      refine ⟨?_, hS1, fun i hi hji => ?_⟩
      · intro i hi
        have hi' : i ∉ callerSaved := fun h => hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        have hci := hcz i hi'
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hi
        rw [← hw]; simp [updX, hi]; rw [hci, ← hx]; simp [updX, hi]
      · have : i = j := by omega
        subst this; rw [← hx10]; exact hm1
    · iexists cap, d, rest; iframe Hcap Hsh Hd Hbh Hbp Hb
      isplitl []
      · ipureintro; exact hc
      · ipureintro; exact hmb
    · rw [← hx2]; iexact Hsl
    · rw [hz9]; iexact HM
  | succ k ih =>
    intro j y S T hjk hy0 hgp hsp hy8 ha hal hsh
    have hsh12 := al12 hsh
    subst ha
    iintro #HC #HΦ #Hvs #Hnp Hr Hsl HA HM K
    ihave #Hc := rtCtx_text $$ HC
    unfold objRaw
    icases Hr with ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hd, Hb⟩
    unfold mblock
    icases Hb with ⟨%hmb, Hbh, Hbp, Hb⟩
    have hj : j < vs.length := by omega
    ihave ⟨He, Hbc⟩ := arr_elem vs rest j d hj $$ Hb
    sl_step Hc with Hd
    sl_step Hc
    sl_step Hc
    sl_step Hc
    rw [hy8, shl3]
    sl_step Hc with He
    ihave Hb := Hbc $$ He
    sl_step Hc
    sl_regs x hx
    have hx0 : x 0 = 0 := by rw [← hx]; sl_simp; try exact hy0
    have hx3 : x 3 = gpAddr := by rw [← hx]; sl_simp; try exact hgp
    have hx2 : x 2 = y 2 := by rw [← hx]; sl_simp
    have hx10 : x 10 = vs[j] := by rw [← hx]; sl_simp
    iapply gc_mark_spec (C := some (y 9)) hok hx0 hx3 (by rw [hx2]; exact hsp) $$ HC HΦ [] [Hsl] HA HM
    · rw [hx10]; iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hj)) $$ Hvs
    · rw [hx2]; iexact Hsl
    iintro %z %S1 %T1 %⟨hcz, hS1, hm1⟩ Hsl HA HM
    sl_ret hx
    have hz8 : z 8 = BitVec.ofNat 64 j + 1#64 := by rw [hcz 8 (by decide), ← hx]; sl_simp; try rw [hy8]
    have hz9 : z 9 = y 9 := by rw [hcz 9 (by decide), ← hx]; sl_simp
    have hz0 : z 0 = 0 := (hcz 0 (by decide)).trans hx0
    have hz3 : z 3 = gpAddr := (hcz 3 (by decide)).trans hx3
    have hz2 : z 2 = y 2 := (hcz 2 (by decide)).trans hx2
    rw [← hz9]
    sl_step Hc with Hsh
    sl_step Hc
    sl_step Hc with Hnp
    sl_step Hc
    have e8 : z 8 = BitVec.ofNat 64 (j + 1) := by
      rw [hz8]; apply BitVec.eq_of_toNat_eq; simp; try omega
    rw [e8]
    rw [if_pos (by rw [ult_small _ _ (by omega) (by omega)]; omega)]
    sl_regs w hw
    have hwc : Clobbers z w callerSaved := by
      intro i hi
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hi
      rw [← hw]; simp [updX, hi]
    have hw8 : w 8 = BitVec.ofNat 64 (j + 1) := by rw [hwc 8 (by decide), e8]
    have hw9 : w 9 = y 9 := by rw [hwc 9 (by decide), hz9]
    have hw0 : w 0 = 0 := by rw [hwc 0 (by decide), hz0]
    have hw3 : w 3 = gpAddr := by rw [hwc 3 (by decide), hz3]
    have hw2 : w 2 = y 2 := by rw [hwc 2 (by decide), hz2]
    icases Hnp with #Hnp
    iapply ih (j + 1) w S1 T1 (by omega) hw0 hw3 (by rw [hw2]; exact hsp) hw8 hw9 hal hsh
      $$ HC HΦ Hvs Hnp [Hcap Hsh Hd Hbh Hbp Hb] [Hsl] HA [HM] [K]
    · unfold objRaw mblock; rw [hz9]; iexists cap, d, rest; iframe Hcap Hsh Hd Hbh Hbp Hb
      isplitl []
      · ipureintro; exact hc
      · ipureintro; exact hmb
    · rw [hw2, ← hx2]; iexact Hsl
    · rw [hz9]; iexact HM
    unfold objRaw mblock; rw [hz9]
    iintro %y' %S' %T' %⟨hc', hS', hm'⟩ Hr Hsl HA HM
    iapply K $$ %y' %S' %T' [] Hr [Hsl] HA HM
    · ipureintro
      refine ⟨?_, fun p h => hS' p (hS1 p h), fun i hi hji => ?_⟩
      · intro i hi
        have hi' : i ∉ callerSaved := fun h => hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
        rw [hc' i hi, hwc i hi', hcz i hi', ← hx]
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hi
        simp [updX, hi]
      · rcases Nat.eq_or_lt_of_le hji with h | h
        · subst h; rw [← hx10]; exact MarkedV.mono hm1 hS'
        · exact hm' i hi h
    · rw [hw2]; iexact Hsl

/-- The mark stack holding `T` in the block `d`. -/
def mstkD (d : Addr) (T : List Addr) : IP := iprop(∃ (cap : Nat) (rest : List Byte),
  ⌜T.length ≤ cap ∧ 0 < cap⌝ ∗ ptsN gcCapA (.own 1) rwPerm 8 (BitVec.ofNat 64 cap) ∗
  ptsN gcNA (.own 1) rwPerm 8 (BitVec.ofNat 64 T.length) ∗ ptsN gcStkA (.own 1) rwPerm 8 d ∗
  mblock d (8 * cap) (wordsBytes T ++ rest))

omit HG in
theorem mstk_d {T : List Addr} : mstk T ⊣⊢ ∃ d, mstkD d T := by
  unfold mstk mstkD
  constructor
  · iintro ⟨%cap, %d, %rest, H⟩; iexists d, cap, rest; iexact H
  · iintro ⟨%d, %cap, %rest, H⟩; iexists cap, d, rest; iexact H

omit G HG in
theorem sext32_eq0 (v : BitVec 32) (h : v < 0x80000000#32) (h0 : BitVec.signExtend 64 v = 0#64) :
    v = 0#32 := by
  bv_decide

omit G HG in
theorem sext0_small {n : Nat} (hn : n < 2 ^ 31) (h0 : BitVec.signExtend 64 (BitVec.ofNat 32 n) = 0#64) :
    n = 0 := by
  have := congrArg BitVec.toNat (sext32_eq0 _ (by rw [BitVec.lt_def]; simp; omega) h0)
  simp at this; omega

omit G HG in
theorem ofNat_pred (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  bv_omega

omit G HG in
theorem wordsBytes_pop (T : List Addr) (a : Addr) (rest : List Byte) :
    wordsBytes (T ++ [a]) ++ rest = wordsBytes T ++ (bytesOf 8 a ++ rest) := by
  simp [wordsBytes, List.flatMap_append]

/-- Borrow the type word of the array `a`. -/
theorem mEnt_ty {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {C : Option Addr} {a : Addr}
    (hk : get? M a = some .arr) :
    ([∗map] q ↦ k ∈ M, mEnt M H S T C q k) ⊢ ptsN a (.own 1) rwPerm 4 1 ∗
      (ptsN a (.own 1) rwPerm 4 1 -∗ [∗map] q ↦ k ∈ M, mEnt M H S T C q k) := by
  iintro Hm
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  simp only [objMem]
  iframe Hmem
  iintro H0
  iapply Hcl $$ [] [H0 Hb Hk]
  · imodintro; iintro %q %v %_ %_ Hq; iexact Hq
  · rw [mEnt_eq]; simp only [objMem]; iframe Hro; iframe

/-- Borrow the type word of the object `a`. -/
theorem mEnt_tyO {M : MemF Kind} {H : Addr → BitVec 64} {S T : List Addr} {C : Option Addr} {a : Addr}
    (hk : get? M a = some .obj) :
    ([∗map] q ↦ k ∈ M, mEnt M H S T C q k) ⊢ ptsN a (.own 1) rwPerm 4 4 ∗
      (ptsN a (.own 1) rwPerm 4 4 -∗ [∗map] q ↦ k ∈ M, mEnt M H S T C q k) := by
  iintro Hm
  icases BigSepM.bigSepM_lookup_acc_impl hk $$ Hm with ⟨Hp, Hcl⟩
  rw [mEnt_eq]
  icases Hp with ⟨#Hro, Hmem, Hb, Hk⟩
  simp only [objMem]
  iframe Hmem
  iintro H0
  iapply Hcl $$ [] [H0 Hb Hk]
  · imodintro; iintro %q %v %_ %_ Hq; iexact Hq
  · rw [mEnt_eq]; simp only [objMem]; iframe Hro; iframe

/-- The continuation of the drain loop: everything marked is scanned. -/
abbrev drK (M : MemF Kind) (L S0 : List Addr) (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ y' S', ⌜Clobbers x y' (1 :: 8 :: 9 :: 20 :: callerSaved) ∧ (∀ p ∈ S0, p ∈ S')⌝ -∗
    slots (x 2 - 192) 24 -∗ allocW -∗ (HG.γh ↪●MAP M) -∗
    ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S') S' [] none p k) -∗ mstkD (y' 10) [] -∗
    WP (AExpr.run ⟨0x40004b9c#64, y', f⟩) {{ Φ }})

/-- The drain loop's invariant at `pc`, with `s4 = 1` if `one`. -/
abbrev drI (M : MemF Kind) (L S0 : List Addr) (x f : Nat → BitVec 64) (Φ : Byte → IP) (pc : Addr)
    (one ne : Bool) : IP :=
  iprop(∀ y S T, ⌜Clobbers x y (1 :: 8 :: 9 :: 20 :: callerSaved) ∧ (∀ p ∈ S0, p ∈ S) ∧
      y 15 = BitVec.ofNat 64 T.length ∧ (∀ p ∈ T, get? M p = some .arr ∨ get? M p = some .obj) ∧ (one → y 20 = 1#64) ∧
      (ne → T ≠ [])⌝ -∗
    slots (x 2 - 192) 24 -∗ allocW -∗ (HG.γh ↪●MAP M) -∗
    ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S T none p k) -∗ mstkD (y 10) T -∗
    WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }})

set_option maxHeartbeats 8000000 in
/-- The drain loop's body at `0x40004b3c`: pop the array `a` off the mark stack and scan it, then
go on to the loop head at `0x40004b98`. -/
theorem gc_drain_body {M : MemF Kind} {L FS S0 : List Addr} {x f : Nat → BitVec 64}
    {Φ : Byte → IP} {pm : Perm} (hok : GcOk M L FS) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ drI M L S0 x f Φ 0x40004b98#64 true false -∗
      drI M L S0 x f Φ 0x40004b3c#64 true true := by
  iintro #HC #HΦ K
  ihave #Hc := rtCtx_text $$ HC
  iintro %y %S %T %⟨hy, hS, h15, hT, h20, hne⟩ Hsl HA Hauth Hm Hstk
  have h20 := h20 rfl
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hx3
  have hy2 : y 2 = x 2 := hy 2 (by decide)
  unfold mstkD
  icases Hstk with ⟨%cap, %rest, %hc, Hcap, Hn, Hsk, Hb⟩
  unfold mblock
  icases Hb with ⟨%hdm, Hdh, Hdp, Hdb⟩
  have hTl : T.length < 2 ^ 61 := by
    have := hdm.2.2.1; have := hc.1; omega
  obtain ⟨T', a, rfl⟩ : ∃ T' a, T = T' ++ [a] := by
    rcases List.eq_nil_or_concat T with h | h
    · exact absurd h (hne rfl)
    · obtain ⟨l, b, h⟩ := h; exact ⟨l, b, by simpa using h⟩
  rcases hT a (by simp) with ha | ha
  rotate_left
  · have haL : a ∈ L := (hok.2.1 a).2 ⟨_, ha, trivial⟩
    have hal := hok.2.2.2.2 a haL
    have he := arr_elem (dq := .own 1) (p := rwPerm) (T' ++ [a]) rest T'.length (y 10) (by simp)
    simp only [List.getElem_concat_length] at he
    ihave ⟨He, Hbc⟩ := he $$ Hdb
    sl_step Hc
    sl_step Hc
    have e15 : y 15 + 18446744073709551615#64 = BitVec.ofNat 64 T'.length := by
      rw [h15, List.length_append, List.length_singleton]; exact ofNat_pred _
    rw [e15, shl3]
    sl_step Hc
    sl_step Hc with He
    ihave Hdb := Hbc $$ He
    sl_step Hc with Hn
    ihave ⟨Hty, Htc⟩ := mEnt_tyO ha $$ Hm
    sl_step Hc with Hty
    ihave Hm := Htc $$ Hty
    sl_step Hc
    rw [if_neg (by simp [h20])]
    ihave ⟨⟨%sh, %ns, %vs, Hr, #Hs, #Hvs⟩, Hm⟩ := drain_openO ha $$ Hm
    unfold objRaw
    icases Hr with ⟨%acap, %ad, %arest, %hac, Hacap, Hsh, Had, Hab⟩
    ihave #Hnp := shapeAt_nprops (s := sh) (ns := ns) (n := vs.length) hac.1.symm $$ Hs
    ihave %hsh := shapeAt_al $$ Hs
    have hsh12 := al12 hsh
    sl_step Hc with Hsh
    sl_step Hc
    sl_step Hc with Hnp
    sl_step Hc
    have hwc : ∀ w : Nat → BitVec 64, (∀ j, j ≠ 15 → j ≠ 14 → j ≠ 9 → j ≠ 8 → w j = y j) →
        Clobbers x w (1 :: 8 :: 9 :: 20 :: callerSaved) := by
      intro w hw j hj
      have hj' := hy j hj
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      rw [hw j (by omega) (by omega) (by omega) (by omega)]; exact hj'
    sl_cases hv
    · have hv0 : vs = [] := List.eq_nil_of_length_eq_zero (sext0_small (by omega) hv)
      subst hv0
      ihave Hm := drain_closeO ha (vs := []) (by simp) $$ Hm [Hacap Hsh Had Hab] Hs Hvs
      · unfold objRaw; iexists acap, ad, arest; iframe; ipureintro; exact hac
      sl_regs w hw
      iapply K $$ %w %S %T' [] [Hsl] HA Hauth [Hm] [Hcap Hn Hsk Hdh Hdp Hdb]
      · ipureintro
        refine ⟨hwc w (fun j a b c e => by rw [← hw]; simp [updX, a, b, c, e]), hS,
          by rw [← hw]; simp [updX], fun p h => hT p (by simp [h]),
          fun _ => by rw [← hw]; simp [updX, h20], fun h => absurd h (by simp)⟩
      · iexact Hsl
      · iexact Hm
      · unfold mstkD mblock
        rw [show w 10 = y 10 by rw [← hw]; simp [updX], wordsBytes_pop]
        rw [wordsBytes_pop] at hdm
        iexists cap, bytesOf 8 a ++ rest; iframe; ipureintro
        exact ⟨⟨by simp at hc; omega, hc.2⟩, hdm⟩
    · have hv0 : vs.length ≠ 0 := fun h => hv (by rw [h]; simp)
      sl_regs w hw
      have hcw : Clobbers x w (1 :: 8 :: 9 :: 20 :: callerSaved) := by
        intro j hj
        have hj' := hy j hj
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
        rw [← hw]; simp [updX, hj]; exact hj'
      have hw0 : w 0 = 0 := (hcw 0 (by decide)).trans hx0
      have hw3 : w 3 = gpAddr := (hcw 3 (by decide)).trans hx3
      have hw2 : w 2 = x 2 := hcw 2 (by decide)
      have hw8 : w 8 = BitVec.ofNat 64 0 := by rw [← hw]; simp [updX]
      have hw9 : w 9 = a := by rw [← hw]; simp [updX]
      have hw20 : w 20 = 1#64 := by rw [← hw]; simp [updX, h20]
      icases Hnp with #Hnp
      iapply gc_oscan_loop (ns := ns) hok (vs.length - 1) 0 w S T' (by omega) hw0 hw3 (by rw [hw2]; exact hsp)
        hw8 hw9 (by omega) hsh $$ HC HΦ Hvs Hnp [Hacap Hsh Had Hab] [Hsl] HA
        [Hauth Hm Hcap Hn Hsk Hdh Hdp Hdb]
      · unfold objRaw; iexists acap, ad, arest; iframe; ipureintro; exact hac
      · rw [hw2]; iexact Hsl
      · unfold markSt; iframe Hauth Hm
        isplitl []
        · ipureintro; exact fun p h => hT p (by simp [h])
        iapply mstk_d.2; iexists (y 10); unfold mstkD mblock
        rw [wordsBytes_pop] at hdm
        rw [wordsBytes_pop]
        iexists cap, bytesOf 8 a ++ rest; iframe; ipureintro
        exact ⟨⟨by simp at hc; omega, hc.2⟩, hdm⟩
      iintro %y' %S' %T'' %⟨hc', hS', hm'⟩ Hr Hsl HA HM
      have hmv : ∀ v ∈ vs, MarkedV M S' v := fun v hv => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv; exact hm' i hi (Nat.zero_le _)
      unfold markSt
      icases HM with ⟨Hauth, Hm, %hT'', Hstk⟩
      ihave Hm := drain_closeO ha hmv $$ Hm Hr Hs Hvs
      ihave ⟨%d2, Hstk⟩ := mstk_d.1 $$ Hstk
      unfold mstkD mblock
      icases Hstk with ⟨%cap2, %rest2, %hc2, Hcap, Hn, Hsk, %hdm2, Hdh, Hdp, Hdb⟩
      have hy'3 : y' 3 = gpAddr := (hc' 3 (by decide)).trans hw3
      sl_step Hc with Hn
      sl_step Hc with Hsk
      sl_regs u hu
      have hc'' : ∀ j, j ∉ 1 :: 8 :: callerSaved → y' j = w j := hc'
      iapply K $$ %u %S' %T'' [] [Hsl] HA Hauth Hm [Hcap Hn Hsk Hdh Hdp Hdb]
      · ipureintro
        refine ⟨?_, fun p h => hS' p (hS p h), by rw [← hu]; simp [updX], hT'',
          fun _ => by rw [← hu]; simp [updX]; rw [hc'' 20 (by decide), hw20], fun h => absurd h (by simp)⟩
        intro j hj
        have h1 := hcw j hj
        have h2 := hc' j (fun h => hj (by
          simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
        rw [← hu]; simp [updX, hj]; rw [h2, h1]
      · rw [← hw2]; iexact Hsl
      · unfold mstkD mblock
        rw [show u 10 = d2 by rw [← hu]; simp [updX]]
        iexists cap2, rest2; iframe; ipureintro; exact ⟨hc2, hdm2⟩
  have haL : a ∈ L := (hok.2.1 a).2 ⟨_, ha, trivial⟩
  have hal := hok.2.2.2.2 a haL
  have he := arr_elem (dq := .own 1) (p := rwPerm) (T' ++ [a]) rest T'.length (y 10) (by simp)
  simp only [List.getElem_concat_length] at he
  ihave ⟨He, Hbc⟩ := he $$ Hdb
  sl_step Hc
  sl_step Hc
  have e15 : y 15 + 18446744073709551615#64 = BitVec.ofNat 64 T'.length := by
    rw [h15, List.length_append, List.length_singleton]; exact ofNat_pred _
  rw [e15, shl3]
  sl_step Hc
  sl_step Hc with He
  ihave Hdb := Hbc $$ He
  sl_step Hc with Hn
  ihave ⟨Hty, Htc⟩ := mEnt_ty ha $$ Hm
  sl_step Hc with Hty
  ihave Hm := Htc $$ Hty
  sl_step Hc
  rw [if_pos (by simp [updX, h20])]
  ihave ⟨⟨%vs, Hr, #Hvs⟩, Hm⟩ := drain_open ha $$ Hm
  unfold arrRaw
  icases Hr with ⟨%acap, %ad, %arest, %hac, Hlen, Hacap, Hapad, Had, Hab⟩
  sl_step Hc with Hlen
  sl_step Hc
  have hwc : ∀ w : Nat → BitVec 64, (∀ j, j ≠ 15 → j ≠ 14 → j ≠ 9 → w j = y j) →
      Clobbers x w (1 :: 8 :: 9 :: 20 :: callerSaved) := by
    intro w hw j hj
    have hj' := hy j hj
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
    rw [hw j (by omega) (by omega) (by omega)]; exact hj'
  sl_cases hv
  · have hv0 : vs = [] := List.eq_nil_of_length_eq_zero (sext0_small (by omega) hv)
    subst hv0
    ihave Hm := drain_close ha (vs := []) (by simp) $$ Hm [Hlen Hacap Hapad Had Hab] Hvs
    · unfold arrRaw; iexists acap, ad, arest; iframe; ipureintro; exact hac
    sl_regs w hw
    iapply K $$ %w %S %T' [] [Hsl] HA Hauth [Hm] [Hcap Hn Hsk Hdh Hdp Hdb]
    · ipureintro
      refine ⟨hwc w (fun j a b c => by rw [← hw]; simp [updX, a, b, c]), hS,
        by rw [← hw]; simp [updX], fun p h => hT p (by simp [h]),
        fun _ => by rw [← hw]; simp [updX, h20], fun h => absurd h (by simp)⟩
    · iexact Hsl
    · iexact Hm
    · unfold mstkD mblock
      rw [show w 10 = y 10 by rw [← hw]; simp [updX], wordsBytes_pop]
      rw [wordsBytes_pop] at hdm
      iexists cap, bytesOf 8 a ++ rest; iframe; ipureintro
      exact ⟨⟨by simp at hc; omega, hc.2⟩, hdm⟩
  · have hv0 : vs.length ≠ 0 := fun h => hv (by rw [h]; simp)
    sl_step Hc
    sl_regs w hw
    have hcw : Clobbers x w (1 :: 8 :: 9 :: 20 :: callerSaved) := by
      intro j hj
      have hj' := hy j hj
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      rw [← hw]; simp [updX, hj]; exact hj'
    have hw0 : w 0 = 0 := (hcw 0 (by decide)).trans hx0
    have hw3 : w 3 = gpAddr := (hcw 3 (by decide)).trans hx3
    have hw2 : w 2 = x 2 := hcw 2 (by decide)
    have hw8 : w 8 = BitVec.ofNat 64 0 := by rw [← hw]; simp [updX]
    have hw9 : w 9 = a := by rw [← hw]; simp [updX]
    have hw20 : w 20 = 1#64 := by rw [← hw]; simp [updX, h20]
    iapply gc_scan_loop hok (vs.length - 1) 0 w S T' (by omega) hw0 hw3 (by rw [hw2]; exact hsp)
      hw8 hw9 (by omega) $$ HC HΦ Hvs [Hlen Hacap Hapad Had Hab] [Hsl] HA
      [Hauth Hm Hcap Hn Hsk Hdh Hdp Hdb]
    · unfold arrRaw; iexists acap, ad, arest; iframe; ipureintro; exact hac
    · rw [hw2]; iexact Hsl
    · unfold markSt; iframe Hauth Hm
      isplitl []
      · ipureintro; exact fun p h => hT p (by simp [h])
      iapply mstk_d.2; iexists (y 10); unfold mstkD mblock
      rw [wordsBytes_pop] at hdm
      rw [wordsBytes_pop]
      iexists cap, bytesOf 8 a ++ rest; iframe; ipureintro
      exact ⟨⟨by simp at hc; omega, hc.2⟩, hdm⟩
    iintro %y' %S' %T'' %⟨hc', hS', hm'⟩ Hr Hsl HA HM
    have hmv : ∀ v ∈ vs, MarkedV M S' v := fun v hv => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv; exact hm' i hi (Nat.zero_le _)
    unfold markSt
    icases HM with ⟨Hauth, Hm, %hT'', Hstk⟩
    ihave Hm := drain_close ha hmv $$ Hm Hr Hvs
    ihave ⟨%d2, Hstk⟩ := mstk_d.1 $$ Hstk
    unfold mstkD mblock
    icases Hstk with ⟨%cap2, %rest2, %hc2, Hcap, Hn, Hsk, %hdm2, Hdh, Hdp, Hdb⟩
    have hy'3 : y' 3 = gpAddr := (hc' 3 (by decide)).trans hw3
    sl_step Hc with Hn
    sl_step Hc with Hsk
    sl_step Hc
    sl_regs u hu
    have hc'' : ∀ j, j ∉ 1 :: 8 :: callerSaved → y' j = w j := hc'
    iapply K $$ %u %S' %T'' [] [Hsl] HA Hauth Hm [Hcap Hn Hsk Hdh Hdp Hdb]
    · ipureintro
      refine ⟨?_, fun p h => hS' p (hS p h), by rw [← hu]; simp [updX], hT'',
        fun _ => by rw [← hu]; simp [updX]; rw [hc'' 20 (by decide), hw20], fun h => absurd h (by simp)⟩
      intro j hj
      have h1 := hcw j hj
      have h2 := hc' j (fun h => hj (by
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega))
      simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
      rw [← hu]; simp [updX, hj]; rw [h2, h1]
    · rw [← hw2]; iexact Hsl
    · unfold mstkD mblock
      rw [show u 10 = d2 by rw [← hu]; simp [updX]]
      iexists cap2, rest2; iframe; ipureintro; exact ⟨hc2, hdm2⟩

set_option maxHeartbeats 8000000 in
/-- The drain loop's head at `0x40004b98`. -/
theorem gc_drain_head {M : MemF Kind} {L FS S0 : List Addr} {x f : Nat → BitVec 64}
    {Φ : Byte → IP} {pm : Perm} (hok : GcOk M L FS) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ drK M L S0 x f Φ -∗ drI M L S0 x f Φ 0x40004b98#64 true false := by
  iintro #HC #HΦ
  ihave #Hc := rtCtx_text $$ HC
  iloeb as IH
  iintro K %y %S %T %⟨hy, hS, h15, hT, h20, -⟩ Hsl HA Hauth Hm Hstk
  unfold mstkD
  icases Hstk with ⟨%cap, %rest, %hc, Hcap, Hn, Hsk, Hb⟩
  unfold mblock
  icases Hb with ⟨%hdm, Hdh, Hdp, Hdb⟩
  have hTl : T.length < 2 ^ 61 := by
    have := hdm.2.2.1; have := hc.1; omega
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  rw [h15]
  sl_cases hz
  · iapply gc_drain_body hok hx0 hx3 hsp $$ HC HΦ [IH K] %y %S %T [] Hsl HA Hauth Hm
      [Hcap Hn Hsk Hdh Hdp Hdb]
    · iapply IH $$ K
    · ipureintro
      refine ⟨hy, hS, h15, hT, h20, fun _ h => hz ?_⟩
      subst h; rfl
    · unfold mstkD mblock; iexists cap, rest; iframe; ipureintro; exact ⟨hc, hdm⟩
  · have hT0 : T = [] := by
      apply List.eq_nil_of_length_eq_zero
      have := congrArg BitVec.toNat (Classical.not_not.mp hz)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simpa using this
    subst hT0
    iapply K $$ %y %S [] [Hsl] HA Hauth Hm [Hcap Hn Hsk Hdh Hdp Hdb]
    · ipureintro; exact ⟨hy, hS⟩
    · iexact Hsl
    · unfold mstkD mblock; iexists cap, rest; iframe; ipureintro; exact ⟨hc, hdm⟩

set_option maxHeartbeats 8000000 in
/-- The drain loop, entered at `0x40004b34`: pop arrays off the mark stack and scan them. -/
theorem gc_drain_loop {M : MemF Kind} {L FS S0 : List Addr} {x f : Nat → BitVec 64}
    {Φ : Byte → IP} {pm : Perm} (hok : GcOk M L FS) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ drK M L S0 x f Φ -∗ drI M L S0 x f Φ 0x40004b34#64 false false := by
  iintro #HC #HΦ K
  ihave #Hc := rtCtx_text $$ HC
  iintro %y %S %T %⟨hy, hS, h15, hT, -, -⟩ Hsl HA Hauth Hm Hstk
  unfold mstkD
  icases Hstk with ⟨%cap, %rest, %hc, Hcap, Hn, Hsk, Hb⟩
  unfold mblock
  icases Hb with ⟨%hdm, Hdh, Hdp, Hdb⟩
  have hTl : T.length < 2 ^ 61 := by
    have := hdm.2.2.1; have := hc.1; omega
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  sl_step Hc
  rw [h15]
  sl_cases hz
  · have hT0 : T = [] := by
      apply List.eq_nil_of_length_eq_zero
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simpa using this
    subst hT0
    iapply K $$ %y %S [] [Hsl] HA Hauth Hm [Hcap Hn Hsk Hdh Hdp Hdb]
    · ipureintro; exact ⟨hy, hS⟩
    · iexact Hsl
    · unfold mstkD mblock; iexists cap, rest; iframe; ipureintro; exact ⟨hc, hdm⟩
  · sl_step Hc
    sl_regs w hw
    iapply gc_drain_body hok hx0 hx3 hsp $$ HC HΦ [K] %w %S %T [] Hsl HA Hauth Hm
      [Hcap Hn Hsk Hdh Hdp Hdb]
    · iapply gc_drain_head hok hx0 hx3 hsp $$ HC HΦ K
    · ipureintro
      refine ⟨?_, hS, by rw [← hw]; simp [updX, h15], hT, fun _ => by rw [← hw]; simp [updX],
        fun _ h => hz ?_⟩
      · intro j hj
        have hj' := hy j hj
        simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
        rw [← hw]; simp [updX, hj]; exact hj'
      · subst h; rfl
    · rw [show w 10 = y 10 by rw [← hw]; simp [updX]]
      unfold mstkD mblock; iexists cap, rest; iframe; ipureintro; exact ⟨hc, hdm⟩

end JuicySteak.Sep
