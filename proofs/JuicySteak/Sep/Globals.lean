/-
The interpreter's global variables: `vm_globals`, `vm_global_names`, `vm_nglobals`,
`global_index` and `install_natives`.
-/
import JuicySteak.Sep.Natives

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]
variable [HG : HeapGS]

/-- `vm_nglobals`. -/
abbrev gCount : Addr := 0x4001e308#64
/-- `vm_global_names`. -/
abbrev gNames : Addr := 0x4001e330#64
/-- `vm_globals`. -/
abbrev gVals : Addr := 0x40026330#64

/-- A global's name: a constant C string. -/
def gName (a : Addr) : IP := iprop(∃ (pn : Perm) (s : List Byte), ⌜pn.r = true⌝ ∗ cstrQ a .discard pn s)

instance {a} : Persistent (gName a) := by unfold gName; infer_instance

/-- The globals: the names `ns` of the `ns.length ≤ 4096` globals defined so far, the
unused name slots `rest`, and `4096` valid values. -/
def globalsAt (ns rest vals : List (BitVec 64)) : IP := iprop(
  ⌜ns.length + rest.length = 4096 ∧ vals.length = 4096⌝ ∗
  ptsN gCount (.own 1) rwPerm 4 (BitVec.ofNat 32 ns.length) ∗
  bytesQ gNames (.own 1) rwPerm (wordsBytes (ns ++ rest)) ∗ bytesQ gVals (.own 1) rwPerm (wordsBytes vals) ∗
  □ ([∗list] a ∈ ns, gName a) ∗ □ ([∗list] v ∈ vals, valOk v))

def globalsInv : IP := iprop(∃ ns rest vals, globalsAt ns rest vals)

omit G HG in
theorem list_set_mid {α} : ∀ (ns : List α) (r : α) (rt : List α) (a : α),
    (ns ++ r :: rt).set ns.length a = (ns ++ [a]) ++ rt
  | [], _, _, _ => rfl
  | n :: ns, r, rt, a => by simp [list_set_mid ns r rt a]

/-- `global_index`'s stack: its 8-word frame above `js_error`'s 170. -/
def giW : Nat := 178

/-- The continuation of `global_index`: an index below `4096`. -/
abbrev giK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x' (i : Nat), ⌜Clobbers x x' callerSaved ∧ x' 10 = BitVec.ofNat 64 i ∧ i < 4096⌝ -∗
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW -∗ globalsInv -∗ rtWorld -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

def giMsg : List Byte := sb "too many globals"

omit G HG in
theorem gi_img : (postText.drop 1724).take (giMsg.length + 1) = giMsg ++ [0] := by decide +kernel

/-- Read the name of global `i`. -/
theorem globalsAt_read {ns rest vals : List (BitVec 64)} (i : Nat) (h : i < ns.length) :
    globalsAt ns rest vals ⊢ ⌜ns.length + rest.length = 4096⌝ ∗
      ptsN (gNames + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 ns[i] ∗ □ gName ns[i] ∗
      (ptsN (gNames + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 ns[i] -∗ globalsAt ns rest vals) := by
  have h' : i < (ns ++ rest).length := by simp; omega
  have e := args_elem (dq := .own 1) (p := rwPerm) (ns ++ rest) i gNames h'
  rw [List.getElem_append_left h] at e
  unfold globalsAt
  iintro ⟨%hl, Hc, Hn, Hv, #Hns, #Hvs⟩
  ihave ⟨Hp, Hcl⟩ := e $$ Hn
  ihave #Hg := BigSepL.bigSepL_lookup (Φ := fun _ a => gName a) (List.getElem?_eq_getElem h) $$ Hns
  isplitl []; · ipureintro; exact hl.1
  iframe Hp
  isplitr; · imodintro; iexact Hg
  iintro Hp
  ihave Hn := Hcl $$ Hp
  isplitl []; · ipureintro; exact hl
  iframe Hc Hn Hv
  isplit <;> imodintro <;> iassumption

section gi
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * giW ≤ (x 2).toNat)

/-- The callee-saved registers `global_index` spills, but `s0`. -/
abbrev giSaved (x : Nat → BitVec 64) : IP :=
  iprop(ptsN (x 2 - 56) (.own 1) rwPerm 8 (x 21) ∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) ∗
    ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) ∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) ∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1))

include hsl in
omit HG hx0 hgp hsp in
theorem gi_open : slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗ word8 (x 2 - 48) ∗
      word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗ word8 (x 2 - 8) := by
  iintro Hl
  ihave Hl := (show slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) (170 + 8) from .rfl) $$ Hl
  ihave ⟨Hl, Hf⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * giW)) (b := x 2 - 64) 170 8
    (by unfold giW at hsl ⊢; bv_omega)).1 $$ Hl
  iframe Hl
  ihave ⟨H0, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, H4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, H5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, H6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, H7⟩, -⟩ := slots_succ.1 $$ Hf
  iframe H0
  isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
  isplitl [H6]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H6
  iexists _; iapply ptsN_mv (by bv_omega) $$ H7

include hsl in
omit HG hx0 hgp hsp in
theorem gi_close : slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗
      word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗
      word8 (x 2 - 8) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW := by
  iintro ⟨Hl, H0, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, ⟨%w6, H6⟩, ⟨%w7, H7⟩⟩
  iapply (show slots (x 2 - BitVec.ofNat 64 (8 * giW)) (170 + 8) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW from .rfl)
  iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * giW)) (b := x 2 - 64) 170 8
    (by unfold giW at hsl ⊢; bv_omega)).2
  iframe Hl
  iapply slots_succ.2; iframe H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  iapply slots_succ.2; isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  iapply slots_succ.2; isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
  iapply slots_succ.2; isplitl [H6]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H6
  iapply slots_succ.2; isplitl [H7]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H7
  simp only [slots]; iempintro

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `400045f8`: restore the spilled registers and return `s1`. -/
theorem gi_ret {z : Nat → BitVec 64} {i : Nat} (hzA : Clobbers x z (1 :: 2 :: 9 :: 18 :: 19 :: 20 :: 21 :: callerSaved))
    (hz2 : z 2 = x 2 - 64) (hz9 : z 9 = BitVec.ofNat 64 i) (hi : i < 4096) :
    ⊢ □ rtCtx pm -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 -∗ word8 (x 2 - 64) -∗ word8 (x 2 - 16) -∗
      giSaved x -∗ globalsInv -∗ rtWorld -∗ giK x f Φ -∗
      WP (AExpr.run ⟨0x400045f8#64, z, f⟩) {{ Φ }} := by
  iintro #HC Hl H0 H6 ⟨H1, H2, H3, H4, H5, H7⟩ HG HW K
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc with H7
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc with H5
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have h1 : Clobbers x w (1 :: 2 :: 9 :: 18 :: 19 :: 20 :: 21 :: callerSaved) := by subst hw; eclobu hzA
  have hwA : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix h1 (by subst hw; sl_simp))
      (by subst hw; sl_simp; rw [hz2]; bv_omega)) (by subst hw; sl_simp)) (by subst hw; sl_simp))
      (by subst hw; sl_simp)) (by subst hw; sl_simp)) (by subst hw; sl_simp)
  iapply K $$ %w %i %⟨hwA, by subst hw; sl_simp; exact hz9, hi⟩ [Hl H0 H1 H2 H3 H4 H5 H6 H7] HG HW
  iapply gi_close hsl
  iframe Hl H0 H6
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  isplitl [H5]; · iexists _; iexact H5
  iexists _; iexact H7

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `400045c4`: append `name` as global number `n`. -/
theorem gi_new {z : Nat → BitVec 64} {ns rest vals : List (BitVec 64)}
    (hz : Clobbers x z (1 :: 2 :: 9 :: 18 :: 19 :: 20 :: callerSaved))
    (hz2 : z 2 = x 2 - 64) (hz18 : z 18 = BitVec.ofNat 64 ns.length) (hz19 : z 19 = x 10)
    (hz20 : z 20 = gNames) (hn : ns.length < 4096) :
    ⊢ □ rtCtx pm -∗ □ gName (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 -∗ word8 (x 2 - 64) -∗
      word8 (x 2 - 16) -∗ giSaved x -∗ globalsAt ns rest vals -∗ rtWorld -∗ giK x f Φ -∗
      WP (AExpr.run ⟨0x400045c4#64, z, f⟩) {{ Φ }} := by
  iintro #HC #Hn Hl H0 H6 HS HG HW K
  unfold globalsAt
  icases HG with ⟨%hlen, Hcnt, Hnm, Hvl, #Hns, #Hvs⟩
  ihave #Hc := rtCtx_text $$ HC
  obtain ⟨hl1, hl2⟩ := hlen
  obtain ⟨r, rt, rfl⟩ : ∃ r rt, rest = r :: rt := by
    cases rest with
    | nil => simp at hl1; omega
    | cons r rt => exact ⟨r, rt, rfl⟩
  have hin : ns.length < (ns ++ r :: rt).length := by simp
  have hz3 : z 3 = gpAddr := by rw [hz 3 (by decide)]; exact hgp
  have hsh : z 18 <<< 3#6 = BitVec.ofNat 64 (8 * ns.length) := by
    have key : ∀ v : BitVec 64, v <<< 3#6 = v * 8#64 := by intro v; bv_decide
    rw [hz18, key]; apply BitVec.eq_of_toNat_eq; simp; omega
  have hiv : ns.length < vals.length := by omega
  ihave Hnm := (show bytesQ gNames (.own 1) rwPerm (wordsBytes (ns ++ r :: rt)) ⊢
    bytesQ gNames (.own 1) rwPerm (wordsBytes (ns ++ r :: rt) ++ []) by rw [List.append_nil]) $$ Hnm
  ihave ⟨Hn1, Hncl⟩ := arr_set (ns ++ r :: rt) [] ns.length gNames hin $$ Hnm
  ihave Hvl := (show bytesQ gVals (.own 1) rwPerm (wordsBytes vals) ⊢
    bytesQ gVals (.own 1) rwPerm (wordsBytes vals ++ []) by rw [List.append_nil]) $$ Hvl
  ihave ⟨Hv1, Hvcl⟩ := arr_set vals [] ns.length gVals hiv $$ Hvl
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hn1
  sl_step Hc with Hv1
  sl_step Hc with Hcnt
  sl_step Hc
  all_goals try (rw [hsh]; done)
  all_goals try (rw [hsh, hz20]; done)
  sl_regs w hw
  have hz0 : z 0 = 0 := by rw [hz 0 (by decide)]; exact hx0
  have hcnt : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (z 18 + 1#64))) =
      BitVec.ofNat 32 (ns ++ [x 10]).length := by
    rw [hz18, addiw_succ (by omega)]; apply BitVec.eq_of_toNat_eq; simp
  have hund : (z 0 + 18446744073709551613#64) <<< 49#6 + 3#64 = undefV := by rw [hz0]; decide
  rw [hcnt] at *
  rw [hund] at *
  ihave Hn1 := Hncl $$ Hn1
  ihave Hv1 := Hvcl $$ Hv1
  iapply gi_ret hx0 hgp hsp hsl (z := w) (i := ns.length)
    (by subst hw; eclobu (hz.mono (by intro j hj; simp [callerSaved] at hj ⊢; omega)))
    (by subst hw; sl_simp; exact hz2) (by subst hw; sl_simp; exact hz18) hn $$ HC Hl H0 H6 HS [Hcnt Hn1 Hv1] HW K
  unfold globalsInv globalsAt
  iexists ns ++ [x 10], rt, vals.set ns.length undefV
  isplitl []
  · ipureintro; simp at hl1 ⊢; omega
  iframe Hcnt
  isplitl [Hn1]
  · iapply (show bytesQ gNames (.own 1) rwPerm (wordsBytes ((ns ++ r :: rt).set ns.length (z 19)) ++ []) ⊢
      bytesQ gNames (.own 1) rwPerm (wordsBytes (ns ++ [x 10] ++ rt)) by
        rw [list_set_mid, hz19, List.append_nil])
    iexact Hn1
  isplitl [Hv1]
  · iapply (show bytesQ gVals (.own 1) rwPerm (wordsBytes (vals.set ns.length undefV) ++ []) ⊢
      bytesQ gVals (.own 1) rwPerm (wordsBytes (vals.set ns.length undefV)) by
        rw [List.append_nil])
    iexact Hv1
  isplit
  · imodintro
    iapply BigSepL.bigSepL_snoc.2
    isplit
    · iexact Hns
    · iexact Hn
  · imodintro
    iapply valOks_set vals ns.length undefV hiv
    isplit
    · iexact Hvs
    · imodintro; iapply special_valOk; unfold IsSpecial undefV ptrMask; decide

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `400045b8`: the name is not yet a global; fail if the table is full. -/
theorem gi_miss {z : Nat → BitVec 64} {ns rest vals : List (BitVec 64)}
    (hz : Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved))
    (hz2 : z 2 = x 2 - 64) (hz18 : z 18 = BitVec.ofNat 64 ns.length) (hz19 : z 19 = x 10)
    (hz20 : z 20 = gNames) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 -∗
      word8 (x 2 - 64) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ giSaved x -∗ globalsAt ns rest vals -∗
      rtWorld -∗ giK x f Φ -∗
      WP (AExpr.run ⟨0x400045b8#64, z, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hn Hl H0 H6 HS HG HW K
  ihave #Hc := rtCtx_text $$ HC
  unfold globalsAt
  icases HG with ⟨%hlen, HG⟩
  have hz0 : z 0 = 0 := by rw [hz 0 (by decide)]; exact hx0
  have hz3 : z 3 = gpAddr := by rw [hz 3 (by decide)]; exact hgp
  sl_step Hc
  sl_step Hc
  sl_cases hfull
  · ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
    ihave ⟨%os, Hos, HSt, -, -, -, Hbn, Hd, -⟩ := rtWorld_open.1 $$ HW
    ihave HM := roImg_str (pm := pm) 1724 _ gi_img (by decide) $$ HI
    iterate 3 sl_step Hc
    sl_regs v hv
    iapply js_error_lit (x := v) (fs := giMsg) (by subst hv; sl_simp; try exact hz0)
      (by subst hv; sl_simp; exact hz3) (by subst hv; sl_simp; rw [hz2]; bv_omega)
      (by subst hv; sl_simp; rw [hz2]; unfold giW at hsl; bv_omega) hpm hpm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      $$ Hc HF HR [Hl] Hos HSt [HM] Hbn Hd HΦ
    · subst hv; sl_simp; rw [hz2, show x 2 - 64 - 1360 = x 2 - BitVec.ofNat 64 (8 * giW) by
        unfold giW; bv_omega]; iexact Hl
    · subst hv; sl_simp; iexact HM
  have hn : ns.length < 4096 := by
    rw [hz18] at hfull
    have : ns.length ≠ 4096 := fun e => hfull (by rw [e])
    omega
  sl_step Hc with H6
  sl_regs w hw
  iapply gi_new hx0 hgp hsp hsl (z := w) (ns := ns) (rest := rest) (vals := vals)
    (by subst hw; refine Clobbers.restore (clob_upd hz (by decide)) rfl (by decide) ?_; intro j hj hj'; simp [callerSaved] at hj ⊢; omega)
    (by subst hw; sl_simp; exact hz2) (by subst hw; sl_simp; exact hz18) (by subst hw; sl_simp; exact hz19)
    (by subst hw; sl_simp; exact hz20) hn $$ HC Hn Hl H0 [H6] HS [HG] HW K
  · iexists _; iexact H6
  · unfold globalsAt; isplitl []
    · ipureintro; exact hlen
    · iexact HG

omit HG in
theorem gName_open {a : Addr} : gName a ⊢ ∃ (pn : Perm) (s : List Byte), ⌜pn.r = true⌝ ∗ cstrQ a .discard pn s :=
  .rfl

/-- The registers at the loop head `400045a0` for the comparison with global `i`. -/
def GiSt (x : Nat → BitVec 64) (n i : Nat) (z : Nat → BitVec 64) : Prop :=
  Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: callerSaved) ∧ z 2 = x 2 - 64 ∧
    z 8 = gNames + BitVec.ofNat 64 (8 * i) ∧ z 9 = BitVec.ofNat 64 i ∧ z 18 = BitVec.ofNat 64 n ∧
    z 19 = x 10 ∧ z 20 = gNames

/-- The resources of `global_index` from `400045a0` on. -/
abbrev giAt (x : Nat → BitVec 64) (f : Nat → BitVec 64) (Φ : Byte → IP) (pm : Perm) (ns rest vals : List (BitVec 64))
    (pc : BitVec 64) (z : Nat → BitVec 64) : IP :=
  iprop(□ rtCtx pm -∗ □ Φ 1 -∗ □ gName (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) 170 -∗
      word8 (x 2 - 64) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ giSaved x -∗ globalsAt ns rest vals -∗
      rtWorld -∗ giK x f Φ -∗ WP (AExpr.run ⟨pc, z, f⟩) {{ Φ }})

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- One iteration of the search loop. -/
theorem gi_iter {z : Nat → BitVec 64} {ns rest vals : List (BitVec 64)} {i : Nat}
    (hst : GiSt x ns.length i z) (hi : i < ns.length)
    (IH : i + 1 < ns.length → ∀ z', GiSt x ns.length (i + 1) z' → ⊢ giAt x f Φ pm ns rest vals 0x400045a0#64 z') :
    ⊢ giAt x f Φ pm ns rest vals 0x400045a0#64 z := by
  obtain ⟨hz, hz2, hz8, hz9, hz18, hz19, hz20⟩ := hst
  iintro #HC #HΦ #Hn Hl H0 H6 HS HG HW K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hlen, Hp, #Hg, Hgcl⟩ := globalsAt_read i hi $$ HG
  have hz0 : z 0 = 0 := by rw [hz 0 (by decide)]; exact hx0
  sl_step Hc with Hp
  ihave HG := Hgcl $$ Hp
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
  have e : ∀ j, j ∉ cmpRegs → x1 j = updX (updX (updX z 10 ns[i]) 11 (x 10)) 1 1073759660#64 j :=
    fun j hj => hc1 j hj
  have hx2 : x1 2 = x 2 - 64 := by rw [e 2 (by decide)]; sl_simp; exact hz2
  have hx8 : x1 8 = gNames + BitVec.ofNat 64 (8 * i) := by rw [e 8 (by decide)]; sl_simp; exact hz8
  have hx9 : x1 9 = BitVec.ofNat 64 i := by rw [e 9 (by decide)]; sl_simp; exact hz9
  have hx18 : x1 18 = BitVec.ofNat 64 ns.length := by rw [e 18 (by decide)]; sl_simp; exact hz18
  have hx19 : x1 19 = x 10 := by rw [e 19 (by decide)]; sl_simp; exact hz19
  have hx20 : x1 20 = gNames := by rw [e 20 (by decide)]; sl_simp; exact hz20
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
      have hn : ns.length = i + 1 := by
        rw [hx18] at hlast
        have := congrArg BitVec.toNat hlast; simp at this; omega
      iapply gi_miss hx0 hgp hsp hsl (z := w) (ns := ns) (rest := rest) (vals := vals)
        (by subst hw; eclobu hy) (by subst hw; sl_simp; exact hx2)
        (by subst hw; sl_simp; exact hx18) (by subst hw; sl_simp; exact hx19)
        (by subst hw; sl_simp; exact hx20) $$ HC HΦ Hn Hl H0 H6 HS HG HW K
    · sl_regs w hw
      have hn : i + 1 < ns.length := by
        rw [hx18] at hlast
        have : ns.length ≠ i + 1 := fun e => hlast (by rw [e])
        omega
      iapply IH hn w ⟨by subst hw; eclobu hy, by subst hw; sl_simp; exact hx2,
        by subst hw; sl_simp; rw [hx8]; bv_omega, by subst hw; sl_simp, by subst hw; sl_simp; exact hx18,
        by subst hw; sl_simp; exact hx19, by subst hw; sl_simp; exact hx20⟩
        $$ HC HΦ Hn Hl H0 H6 HS HG HW K
  · sl_step Hc with H6
    sl_step Hc
    sl_regs w hw
    iapply gi_ret hx0 hgp hsp hsl (z := w) (i := i)
      (by subst hw; refine Clobbers.restore hy rfl (by decide) ?_
          intro j hj hj'; simp [callerSaved] at hj ⊢; omega)
      (by subst hw; sl_simp; exact hx2) (by subst hw; sl_simp; exact hx9) (by omega)
      $$ HC Hl H0 [H6] HS [HG] HW K
    · iexists _; iexact H6
    · unfold globalsInv; iexists _, _, _; iexact HG

include hx0 hgp hsp hsl in
theorem gi_loop {ns rest vals : List (BitVec 64)} :
    ∀ (k i : Nat) (z : Nat → BitVec 64), ns.length = i + k + 1 → GiSt x ns.length i z →
      ⊢ giAt x f Φ pm ns rest vals 0x400045a0#64 z := by
  intro k
  induction k with
  | zero =>
    intro i z hk hst
    exact gi_iter hx0 hgp hsp hsl hst (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro i z hk hst
    exact gi_iter hx0 hgp hsp hsl hst (by omega) fun _ z' hz' => ih (i + 1) z' (by omega) hz'

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `global_index(name)` (`4000454c`): the index of the global `name`, added if new. -/
theorem global_index_spec :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ gName (x 10) -∗ slots (x 2 - BitVec.ofNat 64 (8 * giW)) giW -∗ globalsInv -∗
      rtWorld -∗ giK x f Φ -∗ WP (AExpr.run ⟨0x4000454c#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ #Hn Hl HG HW K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hl, H0, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, H6, ⟨%w7, H7⟩⟩ := gi_open hsl $$ Hl
  unfold globalsInv globalsAt
  icases HG with ⟨%ns, %rest, %vals, %hlen, Hcnt, HG⟩
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc with H4
  sl_step Hc with Hcnt
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc with H5
  sl_step Hc
  sl_step Hc
  have hn : BitVec.signExtend 64 (BitVec.ofNat 32 ns.length) = BitVec.ofNat 64 ns.length := by
    have key : ∀ v : BitVec 32, v ≤ 4096#32 → BitVec.signExtend 64 v = BitVec.setWidth 64 v := by
      intro v; bv_decide
    have hl : ns.length ≤ 4096 := by omega
    rw [key _ (by rw [BitVec.le_def]; simp; omega)]
    apply BitVec.eq_of_toNat_eq; simp; omega
  sl_step Hc
  rw [hn]
  have hl : ns.length ≤ 4096 := by omega
  have hle : BitVec.ofNat 64 ns.length ≤ 4096#64 := by rw [BitVec.le_def]; simp; omega
  sl_cases hb
  · have key : ∀ v : BitVec 64, v ≤ 4096#64 → (!BitVec.slt 0 v) = true → v = 0 := by intro v; bv_decide
    have h0 : ns.length = 0 := by
      have := congrArg BitVec.toNat (key _ hle hb); simp at this; omega
    sl_regs z hz
    iapply gi_new hx0 hgp hsp hsl (z := z) (ns := ns) (rest := rest) (vals := vals)
      (by subst hz; eclobu (fun j _ => rfl)) (by subst hz; sl_simp; bv_omega) (by subst hz; sl_simp)
      (by subst hz; sl_simp) (by subst hz; sl_simp) (by omega)
      $$ HC Hn Hl H0 H6 [H1 H2 H3 H4 H5 H7] [Hcnt HG] HW K
    · unfold giSaved; iframe H1 H2 H3 H4 H5 H7
    · unfold globalsAt; isplitl []
      · ipureintro; exact hlen
      · iframe Hcnt; iexact HG
  · have key : ∀ v : BitVec 64, v ≤ 4096#64 → (!BitVec.slt 0 v) = false → v ≠ 0 := by intro v; bv_decide
    have h0 : ns.length ≠ 0 := by
      intro e; apply key _ hle (by simpa using hb); rw [e]; rfl
    icases H6 with ⟨%w6, H6⟩
    sl_step Hc with H6
    iterate 5 sl_step Hc
    sl_regs z hz
    iapply gi_loop hx0 hgp hsp hsl (ns := ns) (rest := rest) (vals := vals) (ns.length - 1) 0 z (by omega)
      ⟨by subst hz; eclobu (fun j _ => rfl), by subst hz; sl_simp; bv_omega, by subst hz; sl_simp; rfl,
        by subst hz; sl_simp; rfl, by subst hz; sl_simp, by subst hz; sl_simp, by subst hz; sl_simp⟩
      $$ HC HΦ Hn Hl H0 H6 [H1 H2 H3 H4 H5 H7] [Hcnt HG] HW K
    · unfold giSaved; iframe H1 H2 H3 H4 H5 H7
    · unfold globalsAt; isplitl []
      · ipureintro; exact hlen
      · iframe Hcnt; iexact HG

end gi

end JuicySteak.Sep
