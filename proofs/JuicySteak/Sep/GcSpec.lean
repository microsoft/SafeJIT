/-
**The collector** `gc` (`4000458c`): mark from the roots, drain the mark stack, sweep, and end
the heap epoch.
-/
import JuicySteak.Sep.GcEpoch

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- `gc`'s frame at `x 2 - 64`, holding the saved registers. -/
def gcFrame (x : Nat → BitVec 64) : IP := iprop(word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗
  ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) ∗ ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) ∗
  ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) ∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) ∗
  ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) ∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1))

/-- The runtime's world but the allocator's and the heap's parts. -/
abbrev rtRest : IP := iprop(bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld)

/-- The registers `gc` saves. -/
abbrev gcR : List Nat := 1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved

/-- The continuation of `gc`. -/
abbrev gcK (x f : Nat → BitVec 64) (R : List (BitVec 64)) (B : Addr) (Φ : Byte → IP) : IP :=
  iprop(∀ (HG' : HeapGS) (x' : Nat → BitVec 64), ⌜Clobbers x x' callerSaved⌝ -∗
    epT HG HG' (x 10 :: R) -∗ vstk (HG := HG') B R -∗ slots (x 2 - 256) 32 -∗
    rtWorld (HG := HG') -∗ globalsInv (HG := HG') -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

omit HG in
theorem frame_slots {a b1 b2 b3 b4 b5 b6 b7 : Addr} {w2 w3 w4 w5 w6 w7 : BitVec (8 * 8)}
    (h1 : b1 = a + 8) (h2 : b2 = a + 16) (h3 : b3 = a + 24) (h4 : b4 = a + 32) (h5 : b5 = a + 40)
    (h6 : b6 = a + 48) (h7 : b7 = a + 56) :
    ⊢ word8 a -∗ word8 b1 -∗ ptsN b2 (.own 1) rwPerm 8 w2 -∗ ptsN b3 (.own 1) rwPerm 8 w3 -∗
      ptsN b4 (.own 1) rwPerm 8 w4 -∗ ptsN b5 (.own 1) rwPerm 8 w5 -∗
      ptsN b6 (.own 1) rwPerm 8 w6 -∗ ptsN b7 (.own 1) rwPerm 8 w7 -∗ slots a 8 := by
  subst h1 h2 h3 h4 h5 h6 h7
  iintro H0 H1 H2 H3 H4 H5 H6 H7
  simp only [slots]
  iframe H0 H1
  isplitl [H2]; · iexists _; iapply ptsN_at (by bv_omega) $$ H2
  isplitl [H3]; · iexists _; iapply ptsN_at (by bv_omega) $$ H3
  isplitl [H4]; · iexists _; iapply ptsN_at (by bv_omega) $$ H4
  isplitl [H5]; · iexists _; iapply ptsN_at (by bv_omega) $$ H5
  isplitl [H6]; · iexists _; iapply ptsN_at (by bv_omega) $$ H6
  isplitl [H7]; · iexists _; iapply ptsN_at (by bv_omega) $$ H7
  iempintro

omit G HG in
theorem cl_ext {v u w : Nat → BitVec 64} {L L' : List Nat} (h1 : Clobbers v u L) (h2 : Clobbers u w L')
    (h : ∀ j ∈ L', j ∈ L) : Clobbers v w L :=
  h1.trans (h2.mono h)

set_option maxHeartbeats 8000000 in
/-- `gc` from `40004658`: drain, sweep, and end the epoch. -/
theorem gc_tail {M : MemF Kind} {L FS S T : List Addr} {x y f : Nat → BitVec 64} {Φ : Byte → IP}
    {pm : Perm} {R ns rest vals : List (BitVec 64)} {B : Addr} (hok : GcOk M L FS)
    (hy : Clobbers x y gcR) (hy2 : y 2 = x 2 - 64) (hx0 : x 0 = 0) (hx3 : x 3 = gpAddr)
    (hsp : (x 2).toNat % 16 = 0) (hT : ∀ p ∈ T, get? M p = some .arr ∨ get? M p = some .obj)
    (hfs : ∀ g ∈ FS, ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S v)
    (hR : ∀ v ∈ x 10 :: R, MarkedV M S v) (hG : ∀ v ∈ vals, MarkedV M S v) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 256) 24 -∗ allocW -∗ hAuth M -∗
      ([∗map] p ↦ k ∈ M, mEnt M (mhdr L S) S T none p k) -∗ mstk T -∗
      ptsN gcObjsA (.own 1) rwPerm 8 (gcHead L) -∗
      (∃ c, ptsN gcFnsA (.own 1) rwPerm 8 c ∗ fnReg c FS) -∗ word8 gcCountA -∗ word8 gcLimitA -∗
      gcFrame x -∗ vstk B R -∗ globalsAt ns rest vals -∗ rtRest -∗ gcK x f R B Φ -∗
      WP (AExpr.run ⟨0x40004b2c#64, y, f⟩) {{ Φ }} := by
  iintro #HC #HΦ Hsl HA Hauth Hm Hstk Hg Hfn Hcnt Hlim Hfr Hv Hgl Hrt K
  ihave #Hc := rtCtx_text $$ HC
  have hy0 : y 0 = 0 := (hy 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy 3 (by decide)).trans hx3
  ihave ⟨%d, Hstk⟩ := mstk_d.1 $$ Hstk
  unfold mstkD
  icases Hstk with ⟨%cap, %rst, %hc, Hcap, Hn, Hsk, Hb⟩
  sl_step Hc with Hn
  sl_step Hc with Hsk
  sl_regs y1 hy1
  have hy1s : (y1 2).toNat % 16 = 0 := by rw [← hy1]; sl_simp <;> (rw [hy2]; bv_omega)
  iapply gc_drain_loop (S0 := S) (x := y1) hok (by rw [← hy1]; sl_simp <;> exact hy0)
    (by rw [← hy1]; sl_simp <;> exact hy3) hy1s $$ HC HΦ [Hg Hfn Hcnt Hlim Hfr Hv Hgl Hrt K] %y1 %S %T [] [Hsl] HA Hauth Hm
    [Hcap Hn Hsk Hb]
  · iintro %y2 %S' %⟨hc2, hS'⟩ Hsl HA Hauth Hm Hstk
    have e2 : y2 2 = x 2 - 64 := by rw [hc2 2 (by decide), ← hy1]; sl_simp <;> exact hy2
    have e0 : y2 0 = 0 := by rw [hc2 0 (by decide), ← hy1]; sl_simp <;> exact hy0
    have e3 : y2 3 = gpAddr := by rw [hc2 3 (by decide), ← hy1]; sl_simp <;> exact hy3
    unfold gcFrame
    icases Hfr with ⟨H0, H5, H20, H19, H18, H9, H8, H1⟩
    iapply gc_sweep hok y2 e0 e3 (by rw [e2]; bv_omega) $$ HC HA Hstk Hg [H5] [H0] Hm
    · rw [show y2 2 + 8#64 = x 2 - 56 by rw [e2]; bv_omega]; iexact H5
    · rw [e2]; iexact H0
    iintro %y3 %hc3 HA H5 H0 Hcap Hn Hsk Hsw
    have f2 : y3 2 = x 2 - 64 := by rw [hc3 2 (by decide), e2]
    have f3 : y3 3 = gpAddr := by rw [hc3 3 (by decide), e3]
    have f0 : y3 0 = 0 := by rw [hc3 0 (by decide), e0]
    ihave H1 := ptsN_at (show x 2 - 8 = y3 2 + 56#64 by rw [f2]; bv_omega) $$ H1
    ihave H8 := ptsN_at (show x 2 - 16 = y3 2 + 48#64 by rw [f2]; bv_omega) $$ H8
    ihave H9 := ptsN_at (show x 2 - 24 = y3 2 + 40#64 by rw [f2]; bv_omega) $$ H9
    ihave H18 := ptsN_at (show x 2 - 32 = y3 2 + 32#64 by rw [f2]; bv_omega) $$ H18
    ihave H19 := ptsN_at (show x 2 - 40 = y3 2 + 24#64 by rw [f2]; bv_omega) $$ H19
    ihave H20 := ptsN_at (show x 2 - 48 = y3 2 + 16#64 by rw [f2]; bv_omega) $$ H20
    icases Hcnt with ⟨%wc, Hcnt⟩
    icases Hlim with ⟨%wl, Hlim⟩
    sl_step Hc with H1
    sl_step Hc with H8
    sl_step Hc with Hcnt
    all_goals try (rw [f3]; rfl)
    sl_step Hc with Hlim
    all_goals try (rw [f3]; rfl)
    sl_step Hc with H9
    sl_step Hc with H18
    sl_step Hc with H19
    sl_step Hc with H20
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have hcz : Clobbers x z callerSaved := by
      intro j hj
      by_cases hk : j = 1 ∨ j = 2 ∨ j = 8 ∨ j = 9 ∨ j = 18 ∨ j = 19 ∨ j = 20
      · rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [← hz] <;> sl_simp
        rw [f2]; bv_omega
      · simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj hk
        have h3 := hc3 j (by simp only [swR, callerSaved, List.mem_cons, List.not_mem_nil,
          _root_.or_false, not_or]; omega)
        have h2' := hc2 j (by simp only [callerSaved, List.mem_cons, List.not_mem_nil,
          _root_.or_false, not_or]; omega)
        have h0 := hy j (by simp only [gcR, callerSaved, List.mem_cons, List.not_mem_nil,
          _root_.or_false, not_or]; omega)
        have h1 : y1 j = y j := by rw [← hy1]; simp only [updX]; rw [if_neg (by omega), if_neg (by omega)]
        rw [← hz]; simp only [updX]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega), h3, h2', h1, h0]
    have hS'' : ∀ v, MarkedV M S v → MarkedV M S' v := fun _ h => h.mono hS'
    imod gc_epoch hok (fun g hg fi hf v hv => hS'' _ (hfs g hg fi hf v hv)) $$ Hauth Hsw
      [Hfn Hcnt Hlim Hsk Hn Hcap] with ⟨%HG', HH, #T, #Hold⟩
    · unfold gcRest; iframe
      isplitl [Hcnt]; · iexists _; iexact Hcnt
      iexists _; iexact Hlim
    ihave #T' := epK_epT (HG := HG) (HG' := HG') (R := x 10 :: R) hok
      (fun g hg fi hf v hv => hS'' _ (hfs g hg fi hf v hv)) (fun v h => hS'' _ (hR v h)) $$ Hold T
    ihave Hv := vstk_epK (HG := HG) (HG' := HG') R B (fun v h => hS'' _ (hR v (List.mem_cons_of_mem _ h))) $$ T Hv
    unfold globalsAt
    icases Hgl with ⟨%hgl, Hgc, Hgn, Hgv, #Hns, #Hvs, HPo⟩
    ihave #Hvs := epK_vals (HG := HG) (HG' := HG') (fun v h => hS'' _ (hG v h)) $$ T Hvs
    ihave Hfr := frame_slots (a := x 2 - 64) (b1 := x 2 - 56) (b2 := y3 2 + 16#64)
      (b3 := y3 2 + 24#64) (b4 := y3 2 + 32#64) (b5 := y3 2 + 40#64) (b6 := y3 2 + 48#64)
      (b7 := y3 2 + 56#64) (by bv_omega) (by rw [f2]; bv_omega) (by rw [f2]; bv_omega)
      (by rw [f2]; bv_omega) (by rw [f2]; bv_omega) (by rw [f2]; bv_omega) (by rw [f2]; bv_omega)
      $$ [H0] [H5] H20 H19 H18 H9 H8 H1
    · rw [e2]; iexact H0
    · rw [show y2 2 + 8#64 = x 2 - 56 by rw [e2]; bv_omega]; iexact H5
    ihave Hsl := slots_cat (a := x 2 - 256) (b := x 2 - 64) 24 8 (by bv_omega) $$
      [Hsl] Hfr
    · iapply slots_mv (by rw [← hy1]; sl_simp; rw [hy2]; bv_omega) $$ Hsl
    ihave HA := allocW_eq.1 $$ HA
    icases HA with ⟨%os, Hos, HSt, He, HA⟩
    iapply K $$ %HG' %z %hcz T' Hv Hsl [Hos HSt He HA HH Hrt] [Hgc Hgn Hgv HPo]
    · unfold rtWorld; iexists os; iframe
    · unfold globalsInv globalsAt; iexists ns, rest, vals; iframe; iframe Hns Hvs; ipureintro; exact hgl
  · ipureintro; refine ⟨fun _ _ => rfl, fun _ h => h, ?_, hT, nofun, nofun⟩
    rw [← hy1]; sl_simp
  · iapply slots_mv (by rw [← hy1]; sl_simp; rw [hy2]; bv_omega) $$ Hsl
  · unfold mstkD; iexists cap, rst; iframe
    rw [show y1 10 = d by rw [← hy1]; sl_simp]; iframe; ipureintro; exact hc

/-- What marking the roots establishes. -/
abbrev rootsOk (M : MemF Kind) (S' FS : List Addr) (R vals : List (BitVec 64)) : Prop :=
  (∀ v ∈ R, MarkedV M S' v) ∧ (∀ v ∈ vals, MarkedV M S' v) ∧
    ∀ g ∈ FS, ∀ fi, get? M g = some (.fn fi) → ∀ v ∈ fi.consts, MarkedV M S' v

/-- The continuation of the root marking. -/
abbrev rtsK (M : MemF Kind) (L S FS : List Addr) (R vals : List (BitVec 64)) (B c : Addr)
    (y f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ y' S' T', ⌜Clobbers y y' (1 :: 8 :: 9 :: callerSaved) ∧ (∀ p ∈ S, p ∈ S') ∧
      rootsOk M S' FS R vals⌝ -∗
    vstk B R -∗ vstk gVals vals -∗ slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S' T' none -∗
    ptsN gcFnsA (.own 1) rwPerm 8 c -∗ WP (AExpr.run ⟨0x40004b2c#64, y', f⟩) {{ Φ }})

set_option maxHeartbeats 8000000 in
/-- Marking the globals and the functions' constants, from `400045f0`. -/
theorem gc_roots_g {M : MemF Kind} {L FS S T : List Addr} {y f : Nat → BitVec 64}
    {Φ : Byte → IP} {pm : Perm} {R vals : List (BitVec 64)} {B c : Addr} (hok : GcOk M L FS)
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hvl : vals.length = 4096)
    (hR : ∀ v ∈ R, MarkedV M S v) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnReg c FS -∗ vstk B R -∗ vstk gVals vals -∗
      slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S T none -∗ ptsN gcFnsA (.own 1) rwPerm 8 c -∗
      rtsK M L S FS R vals B c y f Φ -∗ WP (AExpr.run ⟨0x40004ac4#64, y, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hr Hv Hg Hsl HA HM Hfa K
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hne : vals ≠ [] := by intro h; rw [h] at hvl; simp at hvl
  have z2 : z 2 = y 2 := by rw [← hz]; sl_simp
  have z8 : z 8 = gVals := by rw [← hz]; sl_simp <;> rfl
  iapply gc_glob_loop hok vals z S T hne (by rw [← hz]; sl_simp <;> exact hy0)
    (by rw [← hz]; sl_simp <;> exact hy3) (by rw [z2]; exact hsp)
    (by rw [← hz]; sl_simp; rw [hvl]; rfl) (by rw [← hz]; sl_simp; rw [hvl]; decide)
    (by rw [← hz]; sl_simp <;> decide) $$ HC HΦ [Hg] [Hsl] HA HM
  · rw [z8]; iexact Hg
  · rw [z2]; iexact Hsl
  rw [z8, z2]
  iintro %z1 %S1 %T1 %⟨hc1, h81, hS1, hv1⟩ Hg Hsl HA HM
  have e0 : z1 0 = 0 := by rw [hc1 0 (by decide), ← hz]; sl_simp <;> exact hy0
  have e3 : z1 3 = gpAddr := by rw [hc1 3 (by decide), ← hz]; sl_simp <;> exact hy3
  have e2 : z1 2 = y 2 := by rw [hc1 2 (by decide), z2]
  have hzc : Clobbers y z1 (1 :: 8 :: 9 :: callerSaved) :=
    cl_ext (by rw [← hz]; eclobu (fun _ _ => rfl : Clobbers y y (1 :: 8 :: 9 :: callerSaved))) hc1
      (by decide)
  sl_step Hc with Hfa
  all_goals try (rw [e3]; rfl)
  sl_step Hc
  sl_cases h0
  · cases FS with
    | cons g fs => icases fnReg_ne $$ Hr with %hc0; exact absurd h0 hc0
    | nil =>
      sl_regs w hw
      have hwc : Clobbers z1 w (1 :: 8 :: 9 :: callerSaved) := by
        rw [← hw]; eclobu (fun _ _ => rfl : Clobbers z1 z1 (1 :: 8 :: 9 :: callerSaved))
      iapply K $$ %w %S1 %T1 [] Hv Hg Hsl HA HM Hfa
      ipureintro
      exact ⟨hzc.trans hwc, hS1, fun v h => (hR v h).mono hS1, hv1, by simp⟩
  · cases FS with
    | nil => icases fnReg_nil $$ Hr with %hc0; exact absurd hc0 h0
    | cons g fs =>
      sl_regs w hw
      have w2 : w 2 = y 2 := by rw [← hw]; sl_simp <;> exact e2
      iapply gc_reg_loop hok (g :: fs) w S1 T1 (by simp) (by rw [← hw]; sl_simp <;> exact e0)
        (by rw [← hw]; sl_simp <;> exact e3) (by rw [w2]; exact hsp) (fun p h => hok.2.2.2.1 p h)
        $$ HC HΦ [] [Hsl] HA HM [K Hg Hv Hfa]
      · rw [show w 9 = c by rw [← hw]; sl_simp]; iexact Hr
      · rw [w2]; iexact Hsl
      rw [w2]
      iintro %w1 %S2 %T2 %⟨hc2, hS2, hf2⟩ Hsl HA HM
      have hwc : Clobbers z1 w (1 :: 8 :: 9 :: callerSaved) := by
        rw [← hw]; eclobu (fun _ _ => rfl : Clobbers z1 z1 (1 :: 8 :: 9 :: callerSaved))
      iapply K $$ %w1 %S2 %T2 [] Hv Hg Hsl HA HM Hfa
      · ipureintro
        refine ⟨hzc.trans (hwc.trans hc2), fun p h => hS2 _ (hS1 _ h),
          fun v h => (hR v h).mono (fun p h => hS2 _ (hS1 _ h)), fun v h => (hv1 v h).mono hS2, hf2⟩

set_option maxHeartbeats 8000000 in
/-- Marking the roots from `400045d8`: the VM stack, then `gc_roots_g`. -/
theorem gc_roots {M : MemF Kind} {L FS S T : List Addr} {y f : Nat → BitVec 64}
    {Φ : Byte → IP} {pm : Perm} {R vals : List (BitVec 64)} {B c : Addr} (hok : GcOk M L FS)
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hvl : vals.length = 4096)
    (hR : B.toNat + 8 * R.length = (y 9).toNat) (hB : B.toNat % 8 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ ptsN &vm_stack#64 .discard rwPerm 8 B -∗ □ fnReg c FS -∗
      vstk B R -∗ vstk gVals vals -∗
      slots (y 2 - 192) 24 -∗ allocW -∗ markSt M L S T none -∗ ptsN gcFnsA (.own 1) rwPerm 8 c -∗
      rtsK M L S FS R vals B c y f Φ -∗ WP (AExpr.run ⟨0x40004aac#64, y, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hst #Hr Hv Hg Hsl HA HM Hfa K
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc with Hst
  all_goals try (rw [hy3]; rfl)
  sl_step Hc
  sl_regs z hz
  have z2 : z 2 = y 2 := by rw [← hz]; sl_simp
  have z8 : z 8 = B := by rw [← hz]; sl_simp
  have z9 : z 9 = y 9 := by rw [← hz]; sl_simp
  have z0 : z 0 = 0 := by rw [← hz]; sl_simp <;> exact hy0
  have z3 : z 3 = gpAddr := by rw [← hz]; sl_simp <;> exact hy3
  have hzc : Clobbers y z (1 :: 8 :: 9 :: callerSaved) := by
    rw [← hz]; eclobu (fun _ _ => rfl : Clobbers y y (1 :: 8 :: 9 :: callerSaved))
  have h9 := (y 9).isLt
  sl_cases hge
  · have hR0 : R = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [BitVec.lt_def] at hge; omega
    subst hR0
    iapply gc_roots_g (S := S) hok z0 z3 (by rw [z2]; exact hsp) hvl (by simp) $$ HC HΦ Hr Hv Hg
      [Hsl] HA HM Hfa
    · rw [z2]; iexact Hsl
    unfold rtsK; rw [z2]
    iintro %y' %S' %T' %⟨hc, hS, hok'⟩
    iapply K $$ %y' %S' %T'
    ipureintro; exact ⟨hzc.trans hc, hS, hok'⟩
  · have hne : R ≠ [] := by rintro rfl; rw [BitVec.lt_def] at hge; simp at hR; omega
    iapply gc_stk_loop hok R z S T hne z0 z3 (by rw [z2]; exact hsp)
      (by rw [z8, z9]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by rw [z8]; omega) (by rw [z8]; exact hB) $$ HC HΦ [Hv] [Hsl] HA HM
    · rw [z8]; iexact Hv
    · rw [z2]; iexact Hsl
    rw [z8, z2]
    iintro %z1 %S1 %T1 %⟨hc1, -, hS1, hv1⟩ Hv Hsl HA HM
    have e0 : z1 0 = 0 := by rw [hc1 0 (by decide), z0]
    have e3 : z1 3 = gpAddr := by rw [hc1 3 (by decide), z3]
    have e2 : z1 2 = y 2 := by rw [hc1 2 (by decide), z2]
    iapply gc_roots_g hok e0 e3 (by rw [e2]; exact hsp) hvl hv1 $$ HC HΦ Hr Hv Hg [Hsl] HA HM Hfa
    · rw [e2]; iexact Hsl
    unfold rtsK; rw [e2]
    iintro %y' %S' %T' %⟨hc, hS, hok'⟩
    iapply K $$ %y' %S' %T'
    ipureintro
    exact ⟨hzc.trans ((hc1.mono (by decide)).trans hc), fun p h => hS _ (hS1 _ h), hok'⟩

omit HG in
theorem slots8_open {a : Addr} : ⊢ slots a 8 -∗ word8 a ∗ word8 (a + 8) ∗ word8 (a + 16) ∗
    word8 (a + 24) ∗ word8 (a + 32) ∗ word8 (a + 40) ∗ word8 (a + 48) ∗ word8 (a + 56) := by
  iintro H
  simp only [slots]
  icases H with ⟨H0, H1, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, ⟨%w6, H6⟩, ⟨%w7, H7⟩, -⟩
  iframe H0 H1
  isplitl [H2]; · iexists w2; iapply ptsN_at (by bv_omega) $$ H2
  isplitl [H3]; · iexists w3; iapply ptsN_at (by bv_omega) $$ H3
  isplitl [H4]; · iexists w4; iapply ptsN_at (by bv_omega) $$ H4
  isplitl [H5]; · iexists w5; iapply ptsN_at (by bv_omega) $$ H5
  isplitl [H6]; · iexists w6; iapply ptsN_at (by bv_omega) $$ H6
  iexists w7; iapply ptsN_at (by bv_omega) $$ H7

theorem heapEnt_mEnt {M : MemF Kind} {L : List Addr} {p : Addr} {k : Kind} :
    heapEnt [] (gcNext L) p k ⊢ mEnt M (mhdr L []) [] [] none p k := by
  unfold heapEnt mEnt
  iintro ⟨Hr, Hm, Hb, Hk⟩
  simp only [List.count_nil, hpow, mhdr_nil]
  iframe Hr Hm Hk
  cases k with
  | arr =>
    unfold mBody objBody arrBody
    icases Hb with ⟨%vs, Hraw, Hv⟩
    iright; iexists vs; iframe; ipureintro; simp
  | obj =>
    unfold mBody objBody objBodyO
    icases Hb with ⟨%sh, %ns, %vs, Hraw, Hs, Hv⟩
    iright; iexists sh, ns, vs; iframe; ipureintro; simp
  | _ => unfold mBody; iexact Hb

/-- The native stack `gc` may use. -/
def gcW : Nat := 1024

set_option maxHeartbeats 16000000 in
/-- **The collector** `gc(extra, top)`: the roots are `extra`, the values `R` on the VM stack
from `vm_stack` up to `top`, the globals and the constants of all functions. It ends the heap
epoch, keeping the objects of the roots. -/
theorem gc_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {E : Addr} {ob : List Byte}
    {R : List (BitVec 64)} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * gcW ≤ (x 2).toNat) (hR : (E - 0x800000#64).toNat + 8 * R.length = (x 11).toNat) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ vmRo E ob -∗ □ valOk (x 10) -∗ vstk (E - 0x800000#64) R -∗
      slots (x 2 - BitVec.ofNat 64 (8 * gcW)) gcW -∗ rtWorld -∗ globalsInv -∗
      (∀ (HG' : HeapGS) (x' f' : Nat → BitVec 64), ⌜Clobbers x x' callerSaved ∧ FKeep f f'⌝ -∗
        epT HG HG' (x 10 :: R) -∗ vstk (HG := HG') (E - 0x800000#64) R -∗
        slots (x 2 - BitVec.ofNat 64 (8 * gcW)) gcW -∗ rtWorld (HG := HG') -∗
        globalsInv (HG := HG') -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gc#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #HRo #Hv Hvs Hsl HW HGl K
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #Hrt := rtCtx_rt $$ HC
  unfold vmRo
  icases HRo with ⟨%hE, -, -, #Hst⟩
  unfold rtWorld heapInv heapL gcSt
  icases HW with ⟨%os, Hos, HSt, He, HA, ⟨%M, %L, %FS, Hauth, Hm, %hok, Hg, ⟨%c, Hfa, #Hr⟩,
    Hcnt, Hlim, ⟨%ws, Hstk⟩, ⟨%wn, Hn⟩, ⟨%wc, Hcap⟩⟩, Hbn, Hdig, Hsd⟩
  unfold globalsInv globalsAt
  icases HGl with ⟨%ns, %rest, %vals, %hgl, Hgc, Hgn, Hgv, #Hns, #Hgvs, HPo⟩
  ihave Hgv := (vstk_words gVals vals).1 $$ [Hgv]
  · iframe Hgv; iexact Hgvs
  -- the native stack
  unfold gcW at hsl ⊢
  ihave ⟨Hlo, Hsl⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 1024)) (b := x 2 - 256) 992 32
    (by bv_omega)).1 $$ Hsl
  ihave ⟨Hs24, Hfr⟩ := (slots_split (a := x 2 - 256) (b := x 2 - 64) 24 8 (by bv_omega)).1 $$ Hsl
  ihave ⟨Hs6, Hs18⟩ := (slots_split (a := x 2 - 256) (b := x 2 - 208) 6 18 (by bv_omega)).1 $$ Hs24
  ihave ⟨F0, F1, ⟨%f2, F2⟩, ⟨%f3, F3⟩, ⟨%f4, F4⟩, ⟨%f5, F5⟩, ⟨%f6, F6⟩, ⟨%f7, F7⟩⟩ :=
    slots8_open $$ Hfr
  sl_step Hc
  sl_regs y hy
  have y2 : y 2 = x 2 - 64 := by rw [← hy]; sl_simp <;> bv_omega
  have y3 : y 3 = gpAddr := by rw [← hy]; sl_simp <;> exact hgp
  ihave F2 := ptsN_at (show x 2 - 64 + 16 = y 2 + 16#64 by rw [y2]; rfl) $$ F2
  ihave F3 := ptsN_at (show x 2 - 64 + 24 = y 2 + 24#64 by rw [y2]; rfl) $$ F3
  ihave F4 := ptsN_at (show x 2 - 64 + 32 = y 2 + 32#64 by rw [y2]; rfl) $$ F4
  ihave F5 := ptsN_at (show x 2 - 64 + 40 = y 2 + 40#64 by rw [y2]; rfl) $$ F5
  ihave F6 := ptsN_at (show x 2 - 64 + 48 = y 2 + 48#64 by rw [y2]; rfl) $$ F6
  ihave F7 := ptsN_at (show x 2 - 64 + 56 = y 2 + 56#64 by rw [y2]; rfl) $$ F7
  sl_step Hc with F6
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with F4
  sl_step Hc
  sl_step Hc with Hcap
  all_goals try (rw [y3]; rfl)
  sl_step Hc with F7
  sl_step Hc with F5
  sl_step Hc with F3
  sl_step Hc
  sl_step Hc with F2
  sl_step Hc with Hn
  all_goals try (rw [y3]; rfl)
  sl_step Hc
  sl_regs w hw
  have w0 : w 0 = 0 := by rw [← hw]; sl_simp <;> first | rfl | (rw [← hy]; sl_simp <;> exact hx0)
  have w2 : w 2 = x 2 - 64 := by rw [← hw]; sl_simp <;> exact y2
  have w3 : w 3 = gpAddr := by rw [← hw]; sl_simp <;> exact y3
  have hxs : xmSize (w 10) = 2048 := by rw [show w 10 = 2048#64 by rw [← hw]; sl_simp]; decide
  iapply xmalloc_spec (x := w) (f := f) (os := os) (Φ := Φ) (pm := pm) w0 w3
    (by rw [w2]; bv_omega) hpm $$ Hc Hrt HΦ [Hs18] Hos HSt He HA
  · iapply slots_mv (by rw [w2]; bv_omega) $$ Hs18
  iintro %x1 %hc1 Hmb HA Hs18 Hos HSt He
  rw [show w 1 &&& 18446744073709551614#64 = 0x40004a9c#64 by rw [← hw]; sl_simp <;> rfl, hxs]
  have yx : ∀ j, j ≠ 2 → y j = x j := by intro j hj; rw [← hy]; simp [updX, hj]
  have a0 : x1 0 = 0 := by rw [hc1 0 (by decide), w0]
  have a2 : x1 2 = x 2 - 64 := by rw [hc1 2 (by decide), w2]
  have a3 : x1 3 = gpAddr := by rw [hc1 3 (by decide), w3]
  have a8 : x1 8 = x 10 := by rw [hc1 8 (by decide), ← hw]; sl_simp; exact yx 10 (by decide)
  have a9 : x1 9 = x 11 := by rw [hc1 9 (by decide), ← hw]; sl_simp; exact yx 11 (by decide)
  have hxc : Clobbers x x1 gcR := by
    refine Clobbers.trans ?_ (hc1.mono (by decide))
    refine Clobbers.trans (?_ : Clobbers x y gcR) ?_
    · rw [← hy]; eclobu (fun _ _ => rfl : Clobbers x x gcR)
    · rw [← hw]; eclobu (fun _ _ => rfl : Clobbers y y gcR)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hstk
  all_goals try (rw [a3]; rfl)
  sl_step Hc
  sl_regs u hu
  have u0 : u 0 = 0 := by rw [← hu]; sl_simp <;> exact a0
  have u2 : u 2 = x 2 - 64 := by rw [← hu]; sl_simp <;> exact a2
  have u3 : u 3 = gpAddr := by rw [← hu]; sl_simp <;> exact a3
  have u10 : u 10 = x 10 := by rw [← hu]; sl_simp <;> exact a8
  have hxu : Clobbers x u gcR := hxc.trans (by rw [← hu]; eclobu (fun _ _ => rfl : Clobbers x1 x1 gcR))
  ihave HM : markSt M L [] [] none $$ [Hauth Hm Hcap Hn Hstk Hmb]
  · unfold markSt mstk; iframe Hauth
    isplitl [Hm]
    · iapply BigSepM.bigSepM_impl $$ Hm
      iintro !> %p %k %- H; iapply heapEnt_mEnt (M := M) $$ H
    isplitr; · ipureintro; simp
    iexists 256, x1 10, List.replicate 2048 0
    isplitr; · ipureintro; decide
    rw [show y 0 + 256#64 = 256#64 by rw [yx 0 (by decide), hx0]; rfl]
    iframe Hcap
    rw [show wordsBytes ([] : List Addr) ++ List.replicate 2048 (0 : Byte) = List.replicate 2048 0 from
      List.nil_append _, show y 0 = BitVec.ofNat 64 ([] : List Addr).length by
      rw [yx 0 (by decide), hx0]; rfl]
    iframe
  ihave Hs6 := slots_mv (b := u 2 - 192) (by rw [u2]; bv_omega) $$ Hs6
  ihave Hs18 := slots_mv (b := u 2 - 192 + BitVec.ofNat 64 (8 * 6)) (by rw [u2, w2]; bv_omega) $$ Hs18
  ihave Hs24 := (slots_add 6 18 (u 2 - 192)).2 $$ [Hs6 Hs18]
  · iframe
  ihave HA : allocW $$ [Hos HSt He HA]
  · iapply allocW_eq.2; iexists os; iframe
  iapply gc_mark_spec hok u0 u3 (by rw [u2]; bv_omega) $$ HC HΦ [] Hs24 HA HM
  · rw [u10]; iexact Hv
  iintro %z %S1 %T1 %⟨hcz, -, hmk⟩ Hs24 HA HM
  rw [show u 1 &&& 18446744073709551614#64 = 0x40004aac#64 by rw [← hu]; sl_simp <;> rfl]
  have z0 : z 0 = 0 := by rw [hcz 0 (by decide), u0]
  have z2 : z 2 = x 2 - 64 := by rw [hcz 2 (by decide), u2]
  have z3 : z 3 = gpAddr := by rw [hcz 3 (by decide), u3]
  have z9 : z 9 = x 11 := by rw [hcz 9 (by decide), ← hu]; sl_simp <;> exact a9
  iapply gc_roots (R := R) (vals := vals) (B := E - 0x800000#64) (c := c) hok z0 z3
    (by rw [z2]; bv_omega) hgl.2 (by rw [z9]; exact hR) (by bv_omega) $$ HC HΦ Hst Hr Hvs Hgv [Hs24]
    HA HM Hfa
  · rw [z2]; rw [u2] at *; iapply slots_mv (by bv_omega) $$ Hs24
  unfold rtsK
  iintro %y' %S' %T' %⟨hc', hS', hrok⟩ Hvs Hgv Hs24 HA HM Hfa
  unfold markSt
  icases HM with ⟨Hauth, Hm, %hT, Hmst⟩
  ihave ⟨Hgvb, #Hgvs'⟩ := (vstk_words gVals vals).2 $$ Hgv
  have hxy : Clobbers x y' gcR := hxu.trans ((hcz.mono (by decide)).trans (hc'.mono (by decide)))
  have e2 : y' 2 = x 2 - 64 := by rw [hc' 2 (by decide), z2]
  rw [yx 1 (by decide), yx 8 (by decide), yx 9 (by decide), yx 18 (by decide), yx 19 (by decide),
    yx 20 (by decide), y2]
  iapply gc_tail (x := x) (y := y') (R := R) (ns := ns) (rest := rest) (vals := vals)
    (B := E - 0x800000#64) hok hxy e2 hx0 hgp hsp hT hrok.2.2
    (by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [← u10]; exact hmk.mono hS'
      · exact hrok.1 v hv) hrok.2.1
    $$ HC HΦ [Hs24] HA Hauth Hm Hmst Hg [Hfa] Hcnt Hlim [F0 F1 F2 F3 F4 F5 F6 F7] Hvs
      [Hgc Hgn Hgvb HPo] [Hbn Hdig Hsd] [K Hlo]
  · iapply slots_mv (by rw [z2]; bv_omega) $$ Hs24
  · iexists c; iframe Hfa; iexact Hr
  · unfold gcFrame
    icases F1 with ⟨%w1, F1⟩
    iframe F0
    isplitl [F1]; · iexists w1; iapply ptsN_at (by bv_omega) $$ F1
    isplitl [F2]; · iapply ptsN_at (by bv_omega) $$ F2
    isplitl [F3]; · iapply ptsN_at (by bv_omega) $$ F3
    isplitl [F4]; · iapply ptsN_at (by bv_omega) $$ F4
    isplitl [F5]; · iapply ptsN_at (by bv_omega) $$ F5
    isplitl [F6]; · iapply ptsN_at (by bv_omega) $$ F6
    iapply ptsN_at (by bv_omega) $$ F7
  · unfold globalsAt; iframe; iframe Hns Hgvs; ipureintro; exact hgl
  · simp only [rtRest]; iframe
  · unfold gcK rtWorld heapInv heapL gcSt globalsInv globalsAt
    iintro %HG' %x' %hcx T Hv' Hs Hw Hgl
    iapply K $$ %HG' %x' %f [] T Hv' [Hs Hlo] Hw Hgl
    · ipureintro; exact ⟨hcx, fun _ _ => rfl⟩
    · iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * 1024)) (b := x 2 - 256) 992 32
        (by bv_omega)).2; iframe

end JuicySteak.Sep
