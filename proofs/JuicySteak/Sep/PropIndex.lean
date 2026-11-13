/-
`prop_index`, which interns property names, and `vm_init`.
-/
import JuicySteak.Sep.Globals

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- `propsInv` with `N` names. -/
def propsAt (N : Nat) : IP := iprop(⌜N ≤ 4096⌝ ∗ ptsN npropsA (.own 1) rwPerm 4 (BitVec.ofNat 32 N) ∗
  (□ ∀ i, ⌜i < N⌝ → propName i) ∗ anyBytes (propNamesA + BitVec.ofNat 64 (8 * N)) (8 * (4096 - N)))

omit HG in
theorem propsInv_eq : propsInv ⊣⊢ ∃ N, propsAt N := .rfl

/-- The continuation of `prop_index`: an interned property. -/
abbrev pixK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' (i : Nat), ⌜Clobbers x x' callerSaved ∧ x' 10 = BitVec.ofNat 64 i⌝ -∗ □ propName i -∗
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW -∗ propsInv -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

def pixMsg : List Byte := sb "too many property names"

omit G HG in
theorem pix_img : (postText.drop 3592).take (pixMsg.length + 1) = pixMsg ++ [0] := by decide +kernel

section pi
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * giW ≤ (x 2).toNat)

/-- The callee-saved registers `prop_index`'s prologue spills. -/
abbrev pixSaved (x : Nat → BitVec 64) : IP := savedAt (x 2 - 64) x (frameSaves &prop_index)

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `4000aa3c`: restore the spilled registers and return `s1`. -/
theorem pix_ret {z : Nat → BitVec 64} {i : Nat} (hzA : Clobbers x z (1 :: 2 :: 9 :: 18 :: 19 :: 20 :: 21 :: callerSaved))
    (hz2 : z 2 = x 2 - 64) (hz9 : z 9 = BitVec.ofNat 64 i) :
    ⊢ □ rtCtx pm -∗ □ propName i -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 -∗ word8 (x 2 - 64) -∗
      word8 (x 2 - 16) -∗ pixSaved x -∗ propsInv -∗ rtWorld -∗ pixK x f Φ -∗
      WP (AExpr.run ⟨&prop_index+0x90#64, z, f⟩) {{ Φ }} := by
  iintro #HC #Hi Hl H0 H6 Sv HG HW K
  ihave #Hc := rtCtx_text $$ HC
  sl_unsave Sv
  iterate 9 sl_step Hc
  sl_regs w hw
  have h1 : Clobbers x w (1 :: 2 :: 9 :: 18 :: 19 :: 20 :: 21 :: callerSaved) := by subst hw; eclobu hzA
  have hwA : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix h1 (by subst hw; sl_simp))
      (by subst hw; sl_simp; rw [hz2]; bv_omega)) (by subst hw; sl_simp)) (by subst hw; sl_simp))
      (by subst hw; sl_simp)) (by subst hw; sl_simp)) (by subst hw; sl_simp)
  iapply K $$ %w %i %⟨hwA, by subst hw; sl_simp; exact hz9⟩ Hi [Hl H0 H6 Sv_21 Sv_20 Sv_19 Sv_18 Sv_9 Sv_1] HG HW
  iapply gi_close hsl
  iframe Hl H0 H6
  isplitl [Sv_21]; · iexists _; iapply ptsN_mv (by bv_omega) $$ Sv_21
  isplitl [Sv_20]; · iexists _; iapply ptsN_mv (by bv_omega) $$ Sv_20
  isplitl [Sv_19]; · iexists _; iapply ptsN_mv (by bv_omega) $$ Sv_19
  isplitl [Sv_18]; · iexists _; iapply ptsN_mv (by bv_omega) $$ Sv_18
  isplitl [Sv_9]; · iexists _; iapply ptsN_mv (by bv_omega) $$ Sv_9
  iexists _; iapply ptsN_mv (by bv_omega) $$ Sv_1

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `4000aa24`: intern `name` as property number `N`. -/
theorem pix_new {z : Nat → BitVec 64} {N : Nat}
    (hz : Clobbers x z (1 :: 2 :: 9 :: 18 :: 19 :: 20 :: callerSaved))
    (hz2 : z 2 = x 2 - 64) (hz18 : z 18 = BitVec.ofNat 64 N) (hz19 : z 19 = x 10)
    (hz20 : z 20 = propNamesA) (hn : N < 4096) :
    ⊢ □ rtCtx pm -∗ □ gName (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 -∗ word8 (x 2 - 64) -∗
      word8 (x 2 - 16) -∗ pixSaved x -∗ propsAt N -∗ rtWorld -∗ pixK x f Φ -∗
      WP (AExpr.run ⟨&prop_index+0x78#64, z, f⟩) {{ Φ }} := by
  iintro #HC #Hn Hl H0 H6 HS HG HW K
  unfold propsAt
  icases HG with ⟨%hN, Hcnt, #Hps, Hfr⟩
  ihave #Hc := rtCtx_text $$ HC
  have hz3 : z 3 = gpAddr := by rw [hz 3 (by decide)]; exact hgp
  have hsh : z 18 <<< 3#6 = BitVec.ofNat 64 (8 * N) := by
    have key : ∀ v : BitVec 64, v <<< 3#6 = v * 8#64 := by intro v; bv_decide
    rw [hz18, key]; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [show 8 * (4096 - N) = 8 * ((4096 - N - 1) + 1) by omega]
  ihave ⟨⟨%w, Hw⟩, Hfr⟩ := anyBytes_succ8 _ $$ Hfr
  iterate 3 sl_step Hc
  sl_step Hc with Hw
  sl_step Hc with Hcnt
  sl_step Hc
  all_goals try (rw [hsh, hz20]; done)
  sl_regs w hw
  have hcnt : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (z 18 + 1#64))) =
      BitVec.ofNat 32 (N + 1) := by
    rw [hz18, addiw_succ (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  rw [hcnt] at *
  imod ptsN_persist 8 _ _ _ $$ Hw with #Hw
  ihave #HpN : propName N $$ []
  · unfold propName; iexists x 10; isplitl []; · ipureintro; exact hn
    isplit
    · rw [← hz19, ← hz20, ← hsh]; iexact Hw
    · iexact Hn
  iapply pix_ret hx0 hgp hsp hsl (z := w) (i := N)
    (by subst hw; eclobu (hz.mono (by intro j hj; simp [callerSaved] at hj ⊢; omega)))
    (by subst hw; sl_simp; exact hz2) (by subst hw; sl_simp; exact hz18) $$ HC HpN Hl H0 H6 HS [Hcnt Hfr] HW K
  unfold propsInv
  iexists N + 1
  isplitl []; · ipureintro; omega
  iframe Hcnt
  isplit
  · imodintro; iintro %i %hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · iapply Hps $$ %i %hi
    · iexact HpN
  · rw [show propNamesA + BitVec.ofNat 64 (8 * (N + 1)) = propNamesA + BitVec.ofNat 64 (8 * N) + 8#64 by
      apply BitVec.eq_of_toNat_eq; simp; omega, show 8 * (4096 - (N + 1)) = 8 * (4096 - N - 1) by omega]
    iexact Hfr

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `4000aa18`: the name is not yet interned; fail if the table is full. -/
theorem pix_miss {z : Nat → BitVec 64} {N : Nat}
    (hz : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved))
    (hz2 : z 2 = x 2 - 64) (hz18 : z 18 = BitVec.ofNat 64 N) (hz19 : z 19 = x 10)
    (hz20 : z 20 = propNamesA) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 -∗
      word8 (x 2 - 64) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ pixSaved x -∗ propsAt N -∗
      rtWorld -∗ pixK x f Φ -∗
      WP (AExpr.run ⟨&prop_index+0x6c#64, z, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hn Hl H0 H6 HS HG HW K
  ihave #Hc := rtCtx_text $$ HC
  unfold propsAt
  icases HG with ⟨%hN, HG⟩
  have hz0 : z 0 = 0 := by rw [hz 0 (by decide)]; exact hx0
  have hz3 : z 3 = gpAddr := by rw [hz 3 (by decide)]; exact hgp
  sl_step Hc
  sl_step Hc
  sl_cases hfull
  · ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
    ihave ⟨%os, Hos, HSt, -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
    ihave HM := roImg_str (pm := pm) 3592 _ pix_img (by decide) $$ HI
    iterate 3 sl_step Hc
    sl_regs v hv
    iapply js_error_lit (x := v) (fs := pixMsg) (by subst hv; sl_simp; try exact hz0)
      (by subst hv; sl_simp; exact hz3) (by subst hv; sl_simp; rw [hz2]; bv_omega)
      (by subst hv; sl_simp; rw [hz2]; unfold giW at hsl; bv_omega) hpm hpm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      $$ Hc HF HR [Hl] Hos HSt [HM] Hbn Hd HΦ
    · subst hv; sl_simp; rw [hz2, show x 2 - 64 - 1360 = x 2 - BitVec.ofNat 64 (8 * giW) by
        unfold giW; bv_omega]; iexact Hl
    · subst hv; sl_simp; iexact HM
  have hn : N < 4096 := by
    rw [hz18] at hfull
    have : N ≠ 4096 := fun e => hfull (by rw [e])
    omega
  sl_step Hc
  sl_regs w hw
  iapply pix_new hx0 hgp hsp hsl (z := w) (N := N)
    (by subst hw; refine Clobbers.restore (clob_upd hz (by decide)) rfl (by decide) ?_; intro j hj hj'; simp [callerSaved] at hj ⊢; omega)
    (by subst hw; sl_simp; exact hz2) (by subst hw; sl_simp; exact hz18) (by subst hw; sl_simp; exact hz19)
    (by subst hw; sl_simp; exact hz20) hn $$ HC Hn Hl H0 [H6] HS [HG] HW K
  · iexists _; iexact H6
  · unfold propsAt; isplitl []
    · ipureintro; exact hN
    · iexact HG

/-- The registers at the loop head `4000aa00` for the comparison with property `i`. -/
def PixSt (x : Nat → BitVec 64) (n i : Nat) (z : Nat → BitVec 64) : Prop :=
  Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved) ∧ z 2 = x 2 - 64 ∧
    z 8 = propNamesA + BitVec.ofNat 64 (8 * i) ∧ z 9 = BitVec.ofNat 64 i ∧ z 18 = BitVec.ofNat 64 n ∧
    z 19 = x 10 ∧ z 20 = propNamesA

/-- The resources of `prop_index` from `4000aa00` on. -/
abbrev pixAt (x : Nat → BitVec 64) (f : Nat → BitVec 64) (Φ : Byte → IP) (pm : Perm) (N : Nat)
    (pc : BitVec 64) (z : Nat → BitVec 64) : IP :=
  iprop(□ rtCtx pm -∗ □ Φ 1 -∗ □ gName (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 -∗
      word8 (x 2 - 64) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ pixSaved x -∗ propsAt N -∗
      rtWorld -∗ pixK x f Φ -∗ WP (AExpr.run ⟨pc, z, f⟩) {{ Φ }})

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- One iteration of the search loop. -/
theorem pix_iter {z : Nat → BitVec 64} {N i : Nat}
    (hst : PixSt x N i z) (hi : i < N)
    (IH : i + 1 < N → ∀ z', PixSt x N (i + 1) z' → ⊢ pixAt x f Φ pm N &prop_index+0x54#64 z') :
    ⊢ pixAt x f Φ pm N &prop_index+0x54#64 z := by
  obtain ⟨hz, hz2, hz8, hz9, hz18, hz19, hz20⟩ := hst
  iintro #HC #HΦ #Hn Hl H0 H6 HS HG HW K
  ihave #Hc := rtCtx_text $$ HC
  ihave #Hpi : propName i $$ [HG]
  · unfold propsAt; icases HG with ⟨-, -, #Hps, -⟩; iapply Hps $$ %i %hi
  ihave ⟨%a, %hi4, #Hp, #Hg⟩ := (show propName i ⊢ iprop(∃ a : Addr, ⌜i < 4096⌝ ∗
    ptsN (propNamesA + BitVec.ofNat 64 (8 * i)) .discard rwPerm 8 a ∗ gName a) from .rfl) $$ Hpi
  have hz0 : z 0 = 0 := by rw [hz 0 (by decide)]; exact hx0
  sl_step Hc with Hp
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  ihave ⟨%pn, %sn, %hpn, #Hsn⟩ := gName_open $$ Hn
  ihave ⟨%pg, %sg, %hpg, #Hsg⟩ := gName_open $$ Hg
  have P := strcmp_spec v f .discard .discard pg pn hpg hpn sg sn (by subst hv; sl_simp; try exact hz0) Φ
  subst hv
  simp (disch := decide) only [updX_same, updX_ne, BitVec.reduceNot, BitVec.reduceAnd] at P
  rw [hz19] at P ⊢
  iapply P $$ Hc Hsg Hsn
  iintro - - %x1 %hc1
  clear P
  have hy : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved) :=
    Clobbers.trans (by eclobu hz) (hc1.mono fun j h => by
      simp only [cmpRegs, callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at h ⊢; omega)
  have e : ∀ j, j ∉ cmpRegs → x1 j = updX (updX (updX z 10 a) 11 (x 10)) 1 &prop_index+0x60#64 j :=
    fun j hj => hc1 j hj
  have hx2 : x1 2 = x 2 - 64 := by rw [e 2 (by decide)]; sl_simp; exact hz2
  have hx8 : x1 8 = propNamesA + BitVec.ofNat 64 (8 * i) := by rw [e 8 (by decide)]; sl_simp; exact hz8
  have hx9 : x1 9 = BitVec.ofNat 64 i := by rw [e 9 (by decide)]; sl_simp; exact hz9
  have hx18 : x1 18 = BitVec.ofNat 64 N := by rw [e 18 (by decide)]; sl_simp; exact hz18
  have hx19 : x1 19 = x 10 := by rw [e 19 (by decide)]; sl_simp; exact hz19
  have hx20 : x1 20 = propNamesA := by rw [e 20 (by decide)]; sl_simp; exact hz20
  have hx0' : x1 0 = 0 := hy 0 (by decide) |>.trans hx0
  have hx3 : x1 3 = gpAddr := hy 3 (by decide) |>.trans hgp
  clear e
  sl_step Hc
  sl_cases hne
  · sl_step Hc
    sl_step Hc
    have hs1 : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (x1 9 + 1#64)) = BitVec.ofNat 64 (i + 1) := by
      rw [hx9, addiw_succ (by omega)]
    rw [hs1]
    sl_step Hc
    sl_cases hlast
    · sl_regs w hw
      iapply pix_miss hx0 hgp hsp hsl (z := w) (N := N)
        (by subst hw; eclobu hy) (by subst hw; sl_simp; exact hx2)
        (by subst hw; sl_simp; exact hx18) (by subst hw; sl_simp; exact hx19)
        (by subst hw; sl_simp; exact hx20) $$ HC HΦ Hn Hl H0 H6 HS HG HW K
    · sl_regs w hw
      have hn : i + 1 < N := by
        rw [hx18] at hlast
        have : N ≠ i + 1 := fun e => hlast (by rw [e])
        omega
      iapply IH hn w ⟨by subst hw; eclobu hy, by subst hw; sl_simp; exact hx2,
        by subst hw; sl_simp; rw [hx8]; bv_omega, by subst hw; sl_simp, by subst hw; sl_simp; exact hx18,
        by subst hw; sl_simp; exact hx19, by subst hw; sl_simp; exact hx20⟩
        $$ HC HΦ Hn Hl H0 H6 HS HG HW K
  · sl_step Hc
    sl_step Hc
    sl_regs w hw
    iapply pix_ret hx0 hgp hsp hsl (z := w) (i := i)
      (by subst hw; refine Clobbers.restore hy rfl (by decide) ?_
          intro j hj hj'; simp [callerSaved] at hj ⊢; omega)
      (by subst hw; sl_simp; exact hx2) (by subst hw; sl_simp; exact hx9)
      $$ HC Hpi Hl H0 [H6] HS [HG] HW K
    · iexists _; iexact H6
    · iapply propsInv_eq.2; iexists N; iexact HG

include hx0 hgp hsp hsl in
theorem pix_loop {N : Nat} :
    ∀ (k i : Nat) (z : Nat → BitVec 64), N = i + k + 1 → PixSt x N i z →
      ⊢ pixAt x f Φ pm N &prop_index+0x54#64 z := by
  intro k
  induction k with
  | zero =>
    intro i z hk hst
    exact pix_iter hx0 hgp hsp hsl hst (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i z hk hst
    exact pix_iter hx0 hgp hsp hsl hst (by omega) fun _ z' hz' => ih (i + 1) z' (by omega) hz'

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `prop_index(name)` (`4000a9ac`): the index of the property `name`, interned if new. -/
theorem prop_index_spec :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW -∗ propsInv -∗
      rtWorld -∗ pixK x f Φ -∗ WP (AExpr.run ⟨&prop_index#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hn Hl HG HW K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hl, H0, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, H6, ⟨%w7, H7⟩⟩ := gi_open hsl $$ Hl
  unfold propsInv
  icases HG with ⟨%N, %hN, Hcnt, HG⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hcnt
  iterate 7 sl_step Hc
  have hn : BitVec.signExtend 64 (BitVec.ofNat 32 N) = BitVec.ofNat 64 N := by
    have key : ∀ v : BitVec 32, v ≤ 4096#32 → BitVec.signExtend 64 v = BitVec.setWidth 64 v := by
      intro v; bv_decide
    rw [key _ (by rw [BitVec.le_def]; simp; omega)]
    apply BitVec.eq_of_toNat_eq; simp; omega
  sl_step Hc
  rw [hn]
  have hle : BitVec.ofNat 64 N ≤ 4096#64 := by rw [BitVec.le_def]; simp; omega
  sl_cases hb
  · have key : ∀ v : BitVec 64, v ≤ 4096#64 → (!BitVec.slt 0 v) = true → v = 0 := by intro v; bv_decide
    have h0 : N = 0 := by
      have := congrArg BitVec.toNat (key _ hle hb); simp at this; omega
    sl_saved Sv : pixSaved x
    sl_regs z hz
    iapply pix_new hx0 hgp hsp hsl (z := z) (N := N)
      (by subst hz; eclobu (fun j _ => rfl)) (by subst hz; sl_simp; bv_omega) (by subst hz; sl_simp)
      (by subst hz; sl_simp) (by subst hz; sl_simp) (by omega)
      $$ HC Hn Hl H0 H6 Sv [Hcnt HG] HW K
    · unfold propsAt; isplitl []
      · ipureintro; exact hN
      · iframe Hcnt; iexact HG
  · have key : ∀ v : BitVec 64, v ≤ 4096#64 → (!BitVec.slt 0 v) = false → v ≠ 0 := by intro v; bv_decide
    have h0 : N ≠ 0 := by
      intro e; apply key _ hle (by simpa using hb); rw [e]; rfl
    icases H6 with ⟨%w6, H6⟩
    sl_step Hc
    iterate 5 sl_step Hc
    sl_saved Sv : pixSaved x
    sl_regs z hz
    iapply pix_loop hx0 hgp hsp hsl (N := N) (N - 1) 0 z (by omega)
      ⟨by subst hz; eclobu (fun j _ => rfl), by subst hz; sl_simp; bv_omega, by subst hz; sl_simp; rfl,
        by subst hz; sl_simp; rfl, by subst hz; sl_simp, by subst hz; sl_simp, by subst hz; sl_simp⟩
      $$ HC HΦ Hn Hl H0 H6 Sv [Hcnt HG] HW K
    · unfold propsAt; isplitl []
      · ipureintro; exact hN
      · iframe Hcnt; iexact HG

end pi

/-- `vm_stack` and `vm_stack_end` before `vm_init`. -/
def vmVars : IP := iprop(∃ a b : BitVec 64, ptsN &vm_stack#64 (.own 1) rwPerm 8 a ∗
  ptsN &vm_stack_end#64 (.own 1) rwPerm 8 b)

/-- The interpreter's value stack: `vm_stack = p`, `vm_stack_end = p + 8 MiB`, and the block. -/
def vmStackIs (p : Addr) : IP := iprop(ptsN &vm_stack#64 (.own 1) rwPerm 8 p ∗
  ptsN &vm_stack_end#64 (.own 1) rwPerm 8 (p + 0x800000#64) ∗ mblock p 0x800000 (List.replicate 0x800000 0))

/-- `vm_init`'s stack: its own frame and `install_natives`'. -/
def viW : Nat := inW + 2

section vminit
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * viW ≤ (x 2).toNat)

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `vm_init()`: allocate the value stack, install the natives and intern `"length"`. -/
theorem vm_init_spec :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * viW)) viW -∗ vmVars -∗ globalsInv -∗
      rtWorld -∗ (∀ x' p, ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * viW)) viW -∗
        vmStackIs p -∗ globalsInv -∗ rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&vm_init#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ Hl HV HG HW K
  unfold vmVars; icases HV with ⟨%a, %b, Va, Vb⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, #HR, -⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HSt, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  have e2 : slots (x 2 - BitVec.ofNat 64 (8 * viW)) viW ⊣⊢
      slots (x 2 - BitVec.ofNat 64 (8 * viW)) inW ∗ slots (x 2 - 16) 2 :=
    slots_split_top 2 (by unfold viW; omega) (by unfold viW inW at hsl ⊢; bv_omega)
  ihave ⟨Hl, H2⟩ := e2.1 $$ Hl
  ihave ⟨Hl, H18⟩ := (slots_split_top 18 (by unfold inW; omega) (k := inW)
    (a := x 2 - BitVec.ofNat 64 (8 * viW)) (b := x 2 - 160) (by unfold viW inW at hsl ⊢; bv_omega)).1 $$ Hl
  ihave ⟨⟨%w0, H0⟩, H2⟩ := slots_succ.1 $$ H2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs v hv
  iapply xmalloc_spec (x := v) (f := f) (os := os) (Φ := Φ) (pm := pm)
    (by subst hv; sl_simp; try exact hx0) (by subst hv; sl_simp; exact hgp) (by subst hv; sl_simp; bv_omega)
    hpm $$ Hc HR HΦ [H18] Hos HSt He HA
  · subst hv; sl_simp; rw [show x 2 + 18446744073709551600#64 - 144 = x 2 - 160 by bv_omega]; iexact H18
  iintro %y %hcy Hm HA H18 Hos HSt He
  have ey : ∀ k, k ∉ callerSaved → y k = v k := hcy
  have hy0 : y 0 = 0 := by rw [ey 0 (by decide)]; subst hv; sl_simp; try exact hx0
  have hy2 : y 2 = x 2 - 16 := by rw [ey 2 (by decide)]; subst hv; sl_simp; bv_omega
  have hy3 : y 3 = gpAddr := by rw [ey 3 (by decide)]; subst hv; sl_simp; exact hgp
  have hra : v 1 &&& 18446744073709551614#64 = &vm_init+0x10#64 := by subst hv; sl_simp
  have hsz : xmSize (v 10) = 0x800000 := by subst hv; sl_simp; rfl
  rw [hra, hsz]
  sl_step Hc
  sl_step Hc
  sl_step Hc with Va
  all_goals try (rw [hy3]; rfl)
  sl_step Hc with Vb
  all_goals try (rw [hy3]; rfl)
  sl_step Hc
  sl_regs u hu
  have hu0 : u 0 = 0 := by subst hu; sl_simp; try exact hy0
  have hu2 : u 2 = x 2 - 16 := by subst hu; sl_simp; exact hy2
  have hu3 : u 3 = gpAddr := by subst hu; sl_simp; exact hy3
  iapply install_natives_spec (x := u) (f := f) (Φ := Φ) (pm := pm) hu0 hu3 (by rw [hu2]; bv_omega)
    (by rw [hu2]; unfold viW at hsl; bv_omega) $$ HC HΦ [Hl H18] HG [Hos HSt He HA HH Hbn Hd Hsd]
  · rw [hu2, show x 2 - 16 - BitVec.ofNat 64 (8 * inW) = x 2 - BitVec.ofNat 64 (8 * viW) by
      unfold viW; bv_omega]
    iapply (slots_split_top 18 (by unfold inW; omega) (k := inW)
      (a := x 2 - BitVec.ofNat 64 (8 * viW)) (b := x 2 - 160) (by unfold viW inW at hsl ⊢; bv_omega)).2
    iframe Hl
    subst hv; sl_simp; rw [show x 2 + 18446744073709551600#64 - 144 = x 2 - 160 by bv_omega]; iexact H18
  · unfold rtWorld; iexists os; iframe
  iintro %x' %hc' Hl HG HW
  have ex : ∀ k, k ∉ callerSaved → x' k = u k := hc'
  have hx'0 : x' 0 = 0 := by rw [ex 0 (by decide)]; exact hu0
  have hx'2 : x' 2 = x 2 - 16 := by rw [ex 2 (by decide)]; exact hu2
  have hx'3 : x' 3 = gpAddr := by rw [ex 3 (by decide)]; exact hu3
  have hra' : u 1 &&& 18446744073709551614#64 = &vm_init+0x24#64 := by subst hu; sl_simp
  have hs : ∀ j, j ∈ callerSaved → j ∈ (1 :: 2 :: callerSaved) := by
    intro j hj; simp [callerSaved] at hj ⊢; omega
  have c1 : Clobbers x y (1 :: 2 :: callerSaved) :=
    Clobbers.trans (by subst hv; eclobu (fun _ _ => rfl : Clobbers x x (1 :: 2 :: callerSaved))) (hcy.mono hs)
  have c2 : Clobbers x x' (1 :: 2 :: callerSaved) :=
    Clobbers.trans (by subst hu; eclobu c1) (hc'.mono hs)
  ihave Hl := (show slots (u 2 - BitVec.ofNat 64 (8 * inW)) inW ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * viW)) inW by
      rw [hu2, show x 2 - 16 - BitVec.ofNat 64 (8 * inW) = x 2 - BitVec.ofNat 64 (8 * viW) by
        unfold viW; bv_omega]) $$ Hl
  rw [hra']
  iterate 5 sl_step Hc with H1
  sl_regs t ht
  have ht2 : t 2 = x 2 := by subst ht; sl_simp; rw [hx'2]; bv_omega
  have c3' : Clobbers x t (1 :: 2 :: callerSaved) := by subst ht; eclobu c2
  have c3 : Clobbers x t callerSaved := clob_fix (clob_fix c3' (by subst ht; sl_simp)) ht2
  unfold globalsInv globalsAt
  icases HG with ⟨%ns, %rest, %vals, %hgl, Hcnt, Hnm, Hvl, #Hns, #Hvs, HP, HS⟩
  ihave ⟨-, -, -, HI⟩ := rtCtx_open $$ HC
  ihave #HL := roImg_str (pm := pm) 1960 (sb "length") (by decide +kernel) (by decide) $$ HI
  ihave Hl := (show slots (x 2 - BitVec.ofNat 64 (8 * viW)) inW ∗ slots (x 2 - 16) 2 ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * viW)) viW from e2.2) $$ [Hl H0 H1]
  · iframe Hl
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
    simp only [slots]; iempintro
  have e3 : slots (x 2 - BitVec.ofNat 64 (8 * viW)) viW ⊣⊢
      slots (x 2 - BitVec.ofNat 64 (8 * viW)) (viW - giW) ∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW :=
    slots_split_top giW (by unfold viW inW giW; omega) (by unfold viW inW at hsl ⊢; unfold giW; bv_omega)
  ihave ⟨Hl1, Hl2⟩ := e3.1 $$ Hl
  iapply prop_index_spec (x := t) (f := f) (Φ := Φ) (pm := pm) (by subst ht; sl_simp; try exact hx'0)
    (by subst ht; sl_simp; exact hx'3) (by rw [ht2]; exact hsp) (by rw [ht2]; unfold viW inW at hsl; unfold giW; omega)
    $$ HC HΦ [] [Hl2] HP HW
  · subst ht; sl_simp; unfold gName; iexists pm, sb "length"; isplitl []; · ipureintro; exact hpm
    unfold cstrQ; isplitl []; · ipureintro; decide
    iexact HL
  · rw [ht2]; iexact Hl2
  iintro %x'' %i %⟨hc'', -⟩ - Hl2 HP HW
  have ht1 : t 1 = x 1 := c3 1 (by decide)
  rw [ht1]
  iapply K $$ %x'' %(y 10) %(Clobbers.trans c3 hc'') [Hl1 Hl2] [Va Vb Hm] [Hcnt Hnm Hvl HP HS] HW
  · iapply e3.2; iframe Hl1; rw [ht2]; iexact Hl2
  · unfold vmStackIs; iframe
  · iexists ns, rest, vals; iframe; isplitl []; · ipureintro; exact hgl
    isplit <;> imodintro <;> iassumption

end vminit

end JuicySteak.Sep
