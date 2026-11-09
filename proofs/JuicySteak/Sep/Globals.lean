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
abbrev gCount : Addr := &vm_nglobals#64
/-- `vm_global_names`. -/
abbrev gNames : Addr := &vm_global_names#64
/-- `vm_globals`. -/
abbrev gVals : Addr := &vm_globals#64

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
      WP (AExpr.run ⟨&global_index+0xac#64, z, f⟩) {{ Φ }} := by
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
      WP (AExpr.run ⟨&global_index+0x78#64, z, f⟩) {{ Φ }} := by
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
      WP (AExpr.run ⟨&global_index+0x6c#64, z, f⟩) {{ Φ }} := by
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
    (IH : i + 1 < ns.length → ∀ z', GiSt x ns.length (i + 1) z' → ⊢ giAt x f Φ pm ns rest vals &global_index+0x54#64 z') :
    ⊢ giAt x f Φ pm ns rest vals &global_index+0x54#64 z := by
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
      ⊢ giAt x f Φ pm ns rest vals &global_index+0x54#64 z := by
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
      rtWorld -∗ giK x f Φ -∗ WP (AExpr.run ⟨&global_index#64, x, f⟩) {{ Φ }} := by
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

/-! ## `install_natives` -/

/-- `install_natives`'s table `natives` at `4000fe88`: name and entry point of each native. -/
def natTbl : List (BitVec 64) :=
  [&"print"#64, &nat_print#64, &"sqrt"#64, &nat_sqrt#64, &"floor"#64, &nat_floor#64,
   &"Array"#64, &nat_array#64, &"push"#64, &nat_push#64, &"clock"#64, &nat_clock#64]

def natNames : List (List Byte) := [sb "print", sb "sqrt", sb "floor", sb "Array", sb "push", sb "clock"]

omit G HG in
theorem natTbl_img : (postText.drop 7700).take (wordsBytes natTbl).length = wordsBytes natTbl := by decide +kernel

omit G HG in
theorem natTbl_name : ∀ j, j < 6 → natTbl[2 * j]? = some (&"print"#64 + BitVec.ofNat 64 (8 * j)) := by
  decide

omit G HG in
theorem natTbl_fn' : ∀ j, j < 6 → natTbl[2 * j + 1]? = nativeFns[j]? := by
  decide

omit G HG in
theorem natTbl_fn (j : Nat) (hj : j < 6) : ∃ fp, natTbl[2 * j + 1]? = some fp ∧ fp ∈ nativeFns := by
  rw [natTbl_fn' j hj]
  have h : j < nativeFns.length := by simp [nativeFns]; omega
  exact ⟨_, List.getElem?_eq_getElem h, List.getElem_mem h⟩

omit G HG in
theorem natNames_img : ∀ j, j < 6 →
    (postText.drop (3380 + 8 * j)).take ((natNames.getD j []).length + 1) = natNames.getD j [] ++ [0] := by
  decide +kernel

omit G HG in
theorem natNames_ok : ∀ j, j < 6 → 0 ∉ natNames.getD j [] ∧ (natNames.getD j []).length < 2 ^ 32 := by
  decide

/-- The global's name of native `j`. -/
theorem nat_gName {pm : Perm} (j : Nat) (hj : j < 6) :
    rtCtx pm ⊢ cstrQ (&"print"#64 + BitVec.ofNat 64 (8 * j)) .discard pm (natNames.getD j []) ∗
      ⌜pm.r = true⌝ := by
  unfold rtCtx
  iintro ⟨%hpm, -, -, -, -, HI⟩
  ihave H := roImg_str (pm := pm) (3380 + 8 * j) _ (natNames_img j hj) (by omega) $$ HI
  isplitl [H]
  · unfold cstrQ
    isplitl []; · ipureintro; exact (natNames_ok j hj).1
    rw [show &"print"#64 + BitVec.ofNat 64 (8 * j) = &_etext#64 + BitVec.ofNat 64 (3380 + 8 * j) by
      apply BitVec.eq_of_toNat_eq; simp; omega]
    iexact H
  · ipureintro; exact hpm

/-- The table, read-only. -/
theorem natTbl_ro {pm : Perm} : rtCtx pm ⊢ bytesQ &natives#64 .discard pm (wordsBytes natTbl) := by
  unfold rtCtx
  iintro ⟨-, -, -, -, -, HI⟩
  have L := roImg_bytes (pm := pm) 7700 (wordsBytes natTbl) natTbl_img (by omega)
  rw [show (&_etext#64 + BitVec.ofNat 64 7700) = &natives#64 by decide] at L
  iapply L $$ HI

omit HG in
theorem nat_blk {p : Addr} :
    bytesAt p rwPerm (List.replicate 24 0) ⊢
      ptsN p (.own 1) rwPerm 4 0 ∗ anyBytes (p + 4#64) 4 ∗
      ptsN (p + 8#64) (.own 1) rwPerm 8 0 ∗ ptsN (p + 16#64) (.own 1) rwPerm 8 0 := by
  have hr : List.replicate 24 (0 : Byte) =
      bytesOf 4 0 ++ (List.replicate 4 0 ++ (bytesOf 8 0 ++ bytesOf 8 0)) := rfl
  rw [hr]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · simp only [bytesOf_length, BitVec.ofNat_eq_ofNat]
    unfold anyBytes; iintro H; iexists _; iframe; ipureintro; rfl
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length, List.length_replicate]
    rw [show p + 4#64 + BitVec.ofNat 64 4 = p + 8#64 by bv_omega]
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length, List.length_replicate]
    rw [show p + 4#64 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 = p + 16#64 by bv_omega]

/-- Write a valid value to global `i`. -/
theorem globalsInv_set (i : Nat) (hi : i < 4096) :
    globalsInv ⊢ ∃ w0, ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w0 ∗
      ∀ w, □ valOk w -∗ ptsN (gVals + BitVec.ofNat 64 (8 * i)) (.own 1) rwPerm 8 w -∗ globalsInv := by
  unfold globalsInv globalsAt
  iintro ⟨%ns, %rest, %vals, %hl, Hc, Hn, Hv, #Hns, #Hvs⟩
  have h' : i < vals.length := by omega
  have e := arr_set (dq := .own 1) (p := rwPerm) vals [] i gVals h'
  simp only [List.append_nil] at e
  ihave ⟨Hp, Hcl⟩ := e $$ Hv
  iexists _; iframe Hp
  iintro %w #Hw Hp
  ihave Hv := Hcl $$ Hp
  iexists ns, rest, vals.set i w
  isplitl []; · ipureintro; simp [hl.1, hl.2]
  iframe Hc Hn Hv
  isplit
  · imodintro; iexact Hns
  · imodintro; iapply valOks_set vals i w h'; isplit
    · iexact Hvs
    · imodintro; iexact Hw

/-- `install_natives`'s stack: its 8-word frame above `global_index`'s. -/
def inW : Nat := 186

abbrev inK (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * inW)) inW -∗ globalsInv -∗
    rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

/-- The callee-saved registers `install_natives` spills. -/
abbrev inSaved (x : Nat → BitVec 64) : IP :=
  iprop(ptsN (x 2 - 56) (.own 1) rwPerm 8 (x 21) ∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) ∗
    ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) ∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) ∗
    ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) ∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) ∗
    ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1))

/-- The registers at the loop head `40009fe4` for native `j`. -/
def InSt (x : Nat → BitVec 64) (j : Nat) (z : Nat → BitVec 64) : Prop :=
  Clobbers x z (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: callerSaved) ∧ z 2 = x 2 - 64 ∧
    z 9 = &natives#64 + BitVec.ofNat 64 (16 * j) ∧ z 18 = objTag ∧ z 19 = gVals ∧ z 20 = 3#64 ∧
    z 21 = &natives+0x60#64

abbrev inAt (x f : Nat → BitVec 64) (Φ : Byte → IP) (pm : Perm) (pc : BitVec 64) (z : Nat → BitVec 64) : IP :=
  iprop(□ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * inW)) 178 -∗ word8 (x 2 - 64) -∗
    inSaved x -∗ globalsInv -∗ rtWorld -∗ inK x f Φ -∗ WP (AExpr.run ⟨pc, z, f⟩) {{ Φ }})

section inst
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * inW ≤ (x 2).toNat)

include hsl in
omit HG hx0 hgp hsp in
theorem in_close : slots (x 2 - BitVec.ofNat 64 (8 * inW)) 178 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗
      word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗
      word8 (x 2 - 8) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * inW)) inW := by
  iintro ⟨Hl, H0, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, ⟨%w6, H6⟩, ⟨%w7, H7⟩⟩
  iapply (show slots (x 2 - BitVec.ofNat 64 (8 * inW)) (178 + 8) ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * inW)) inW from .rfl)
  iapply (slots_split (a := x 2 - BitVec.ofNat 64 (8 * inW)) (b := x 2 - 64) 178 8
    (by unfold inW at hsl ⊢; bv_omega)).2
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

include hsl in
omit HG hx0 hgp hsp in
theorem in_open : slots (x 2 - BitVec.ofNat 64 (8 * inW)) inW ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * inW)) 178 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗ word8 (x 2 - 48) ∗
      word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗ word8 (x 2 - 8) := by
  iintro Hl
  ihave Hl := (show slots (x 2 - BitVec.ofNat 64 (8 * inW)) inW ⊢
    slots (x 2 - BitVec.ofNat 64 (8 * inW)) (178 + 8) from .rfl) $$ Hl
  ihave ⟨Hl, Hf⟩ := (slots_split (a := x 2 - BitVec.ofNat 64 (8 * inW)) (b := x 2 - 64) 178 8
    (by unfold inW at hsl ⊢; bv_omega)).1 $$ Hl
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

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `4000a024`: restore the spilled registers and return. -/
theorem in_ret {z : Nat → BitVec 64} (hst : InSt x 6 z) : ⊢ inAt x f Φ pm &install_natives+0x80#64 z := by
  obtain ⟨hz, hz2, -⟩ := hst
  iintro #HC #HΦ Hl H0 ⟨H1, H2, H3, H4, H5, H6, H7⟩ HG HW K
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc with H7
  sl_step Hc with H6
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have h1 : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: callerSaved) := by subst hw; eclobu hz
  have hwA : Clobbers x w callerSaved :=
    clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix (clob_fix h1
      (by subst hw; sl_simp)) (by subst hw; sl_simp; rw [hz2]; bv_omega)) (by subst hw; sl_simp))
      (by subst hw; sl_simp)) (by subst hw; sl_simp)) (by subst hw; sl_simp)) (by subst hw; sl_simp))
      (by subst hw; sl_simp)
  iapply K $$ %w %hwA [Hl H0 H1 H2 H3 H4 H5 H6 H7] HG HW
  iapply in_close hsl
  iframe Hl H0
  isplitl [H1]; · iexists _; iexact H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  isplitl [H5]; · iexists _; iexact H5
  isplitl [H6]; · iexists _; iexact H6
  iexists _; iexact H7

include hx0 hgp hsp hsl in
set_option maxHeartbeats 16000000 in
/-- One iteration of `install_natives`: allocate native `j` and bind it. -/
theorem in_iter {z : Nat → BitVec 64} {j : Nat} (hst : InSt x j z) (hj : j < 6)
    (IH : j + 1 < 6 → ∀ z', InSt x (j + 1) z' → ⊢ inAt x f Φ pm &install_natives+0x40#64 z') :
    ⊢ inAt x f Φ pm &install_natives+0x40#64 z := by
  obtain ⟨hz, hz2, hz9, hz18, hz19, hz20, hz21⟩ := hst
  have hz0 : z 0 = 0 := by rw [hz 0 (by decide)]; exact hx0
  have hz3 : z 3 = gpAddr := by rw [hz 3 (by decide)]; exact hgp
  iintro #HC #HΦ Hl H0 HS HG HW K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, #HR, -⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HSt, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨Hl, H16⟩ := (slots_split_top 16 (by omega) (k := 178) (a := x 2 - BitVec.ofNat 64 (8 * inW))
    (b := x 2 - 192) (by unfold inW at hsl ⊢; bv_omega)).1 $$ Hl
  ihave ⟨H10, Hm6⟩ := (slots_split (a := x 2 - 192) (b := x 2 - 112) 10 6 (by bv_omega)).1 $$ H16
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  iapply malloc_spec v f os (by subst hv; sl_simp; try exact hz0) (by subst hv; sl_simp; exact hz3)
    (by subst hv; sl_simp; rw [hz2]; bv_omega) $$ Hc Hos He HA [Hm6]
  · subst hv; sl_simp; rw [show x 2 - 112 = z 2 - 48 by rw [hz2]; bv_omega]; iexact Hm6
  iintro %x1 %hc1 Hm HA Hm6 Hos He
  have e1 : ∀ k, k ∉ callerSaved → k ≠ 1 → x1 k = z k := by
    intro k hk hk1; rw [hc1 k hk]; subst hv
    have : k ≠ 10 := by rintro rfl; exact hk (by decide)
    simp [updX, this, hk1]
  have h0 : x1 0 = 0 := by rw [e1 0 (by decide) (by decide)]; exact hz0
  have h2 : x1 2 = x 2 - 64 := by rw [e1 2 (by decide) (by decide)]; exact hz2
  have h3 : x1 3 = gpAddr := by rw [e1 3 (by decide) (by decide)]; exact hz3
  subst hv
  sl_simp
  sl_step Hc
  sl_step Hc
  sl_cases hnz
  · ihave H16 := (slots_split (a := x 2 - 192) (b := x 2 - 112) 10 6 (by bv_omega)).2 $$ [H10 Hm6]
    · iframe H10; rw [show x 2 - 112 = z 2 - 48 by rw [hz2]; bv_omega]; iexact Hm6
    iapply oom_exit (Φ := Φ) _ (by sl_simp; try exact h0) (by sl_simp; exact h3)
      (by sl_simp; rw [h2]; bv_omega) hpm (.inr (.inr (.inr (.inr rfl)))) $$ Hc HR [H16] Hos HSt HΦ
    sl_simp; rw [h2, show x 2 - 64 - 128 = x 2 - 192 by bv_omega]; iexact H16
  icases Hm with (%hm | Hm)
  · sl_simp at hm hnz; exact absurd hm hnz
  have key3 : ∀ v : BitVec 64, v <<< 3#6 = v * 8#64 := by intro v; bv_decide
  have h9 : x1 9 = &natives#64 + BitVec.ofNat 64 (16 * j) := by rw [e1 9 (by decide) (by decide)]; exact hz9
  have h18 : x1 18 = objTag := by rw [e1 18 (by decide) (by decide)]; exact hz18
  have h19 : x1 19 = gVals := by rw [e1 19 (by decide) (by decide)]; exact hz19
  have h20 : x1 20 = 3#64 := by rw [e1 20 (by decide) (by decide)]; exact hz20
  have h21 : x1 21 = &natives+0x60#64 := by rw [e1 21 (by decide) (by decide)]; exact hz21
  ihave ⟨%hb, -, -, Hm⟩ := mblock_eq.1 $$ Hm
  ihave ⟨Ht, -, Hn, Hf⟩ := nat_blk $$ Hm
  have hj2 : 2 * j < natTbl.length := by simp [natTbl]; omega
  have hj3 : 2 * j + 1 < natTbl.length := by simp [natTbl]; omega
  have eN : natTbl[2 * j] = &"print"#64 + BitVec.ofNat 64 (8 * j) := by
    have := natTbl_name j hj; rw [List.getElem?_eq_getElem hj2] at this; exact Option.some.inj this
  obtain ⟨fp, hfp, hfpm⟩ := natTbl_fn j hj
  have eF : natTbl[2 * j + 1] = fp := by
    rw [List.getElem?_eq_getElem hj3] at hfp; exact Option.some.inj hfp
  have L0 := args_elem (dq := .discard) (p := pm) natTbl (2 * j) &natives#64 hj2
  have L1 := args_elem (dq := .discard) (p := pm) natTbl (2 * j + 1) &natives#64 hj3
  rw [eN, show BitVec.ofNat 64 (8 * (2 * j)) = BitVec.ofNat 64 (16 * j) by congr 1; omega] at L0
  rw [eF, show &natives#64 + BitVec.ofNat 64 (8 * (2 * j + 1)) =
    &natives#64 + BitVec.ofNat 64 (16 * j) + 8#64 by
      apply BitVec.eq_of_toNat_eq; simp; omega] at L1
  ihave HT := natTbl_ro $$ HC
  ihave ⟨HT0, -⟩ := L0 $$ HT
  ihave HT := natTbl_ro $$ HC
  ihave ⟨HT1, -⟩ := L1 $$ HT
  sl_step Hc with HT0
  all_goals try (rw [h9]; done)
  sl_step Hc with HT1
  all_goals try (rw [h9]; done)
  sl_step Hc with Ht
  sl_step Hc with Hn
  sl_step Hc with Hf
  sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by subst hw; sl_simp; try exact h0
  have hw2 : w 2 = x 2 - 64 := by subst hw; sl_simp; exact h2
  have hw3 : w 3 = gpAddr := by subst hw; sl_simp; exact h3
  have hw10 : w 10 = &"print"#64 + BitVec.ofNat 64 (8 * j) := by subst hw; sl_simp
  have hwsp : (w 2).toNat % 16 = 0 := by rw [hw2]; bv_omega
  have hwsl : 8 * giW ≤ (w 2).toNat := by rw [hw2]; unfold inW at hsl; unfold giW; bv_omega
  ihave Ht := (show ptsN (x1 10) (.own 1) rwPerm 4 (BitVec.extractLsb' 0 32 (x1 20)) ⊢
    ptsN (x1 10) (.own 1) rwPerm 4 Kind.nat.code by rw [h20]; exact .rfl) $$ Ht
  iapply wp_ptsN_user $$ Ht
  iintro %hu Ht
  have hp : (x1 10).toNat % 16 = 0 ∧ 16 ≤ (x1 10).toNat ∧ (x1 10).toNat < 2 ^ 38 :=
    ⟨hb.1, hb.2.1, by simpa [UserAddr, Sys.userTop] using hu.1⟩
  imod ptsN_persist 8 _ _ _ $$ Hn with #Hn
  imod ptsN_persist 8 _ _ _ $$ Hf with #Hf
  ihave ⟨#Hnm, %-⟩ := nat_gName j hj $$ HC
  have hnm0 : (&"print"#64 + BitVec.ofNat 64 (8 * j)) ≠ 0 := by
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  imod heap_alloc (k := .nat) hp $$ HH Ht [] [] with ⟨HH, #Ho⟩
  · simp only [objRest]
    isplitl
    · unfold nameAt
      iexists _, pm, natNames.getD j []
      isplitr; · ipureintro; exact ⟨hpm, hnm0, (natNames_ok j hj).2⟩
      iframe Hn Hnm
    · iexists fp; iframe Hf; ipureintro; exact hfpm
  · simp only [objBody]; iempintro
  iapply global_index_spec (x := w) (f := f) (Φ := Φ) (pm := pm) hw0 hw3 hwsp hwsl $$ HC HΦ [] [Hl H10 Hm6] HG
    [Hos HSt He HA HH Hbn Hd Hsd]
  · rw [hw10]; unfold gName; iexists pm, _; isplitr; · ipureintro; exact hpm
    iexact Hnm
  · rw [hw2, show x 2 - 64 - BitVec.ofNat 64 (8 * giW) = x 2 - BitVec.ofNat 64 (8 * inW) by
      unfold inW giW; bv_omega]
    unfold giW
    iapply (slots_split_top 16 (by omega) (k := 178) (a := x 2 - BitVec.ofNat 64 (8 * inW))
      (b := x 2 - 192) (by unfold inW at hsl ⊢; bv_omega)).2
    iframe Hl
    iapply (slots_split (a := x 2 - 192) (b := x 2 - 112) 10 6 (by bv_omega)).2
    iframe H10; rw [show x 2 - 112 = z 2 - 48 by rw [hz2]; bv_omega]; iexact Hm6
  · unfold rtWorld; iexists os; iframe
  iintro %y %i %⟨hcy, hy10, hi⟩ Hl HG HW
  have ey : ∀ k, k ∉ callerSaved → y k = w k := hcy
  have hy8 : y 8 = x1 10 := by rw [ey 8 (by decide)]; subst hw; sl_simp
  have hy9 : y 9 = &natives#64 + BitVec.ofNat 64 (16 * j) := by rw [ey 9 (by decide)]; subst hw; sl_simp; exact h9
  have hy18 : y 18 = objTag := by rw [ey 18 (by decide)]; subst hw; sl_simp; exact h18
  have hy19 : y 19 = gVals := by rw [ey 19 (by decide)]; subst hw; sl_simp; exact h19
  have hy21 : y 21 = &natives+0x60#64 := by rw [ey 21 (by decide)]; subst hw; sl_simp; exact h21
  have hra : w 1 &&& 18446744073709551614#64 = &install_natives+0x68#64 := by subst hw; sl_simp
  rw [hra]
  ihave ⟨%w0, Hg, HGc⟩ := globalsInv_set i hi $$ HG
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hg
  all_goals try (rw [hy19, hy10, key3]; apply BitVec.eq_of_toNat_eq; simp; omega)
  ihave HG := HGc $$ %(y 8 ||| y 18) [] Hg
  · rw [hy8, hy18, BitVec.or_comm]; imodintro; iapply objAt_valOk; iexact Ho
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have hu9 : u 9 = &natives#64 + BitVec.ofNat 64 (16 * (j + 1)) := by
    subst hu; sl_simp; rw [hy9]; apply BitVec.eq_of_toNat_eq; simp; omega
  have hst' : InSt x (j + 1) u := by
    refine ⟨?_, ?_, hu9, ?_, ?_, ?_, ?_⟩
    · have c1 : Clobbers x x1 (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: callerSaved) :=
        Clobbers.trans hz (fun k hk => e1 k (fun h => hk (by simp [callerSaved] at h ⊢; omega))
          (by rintro rfl; exact hk (by decide)))
      have c2 : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: callerSaved) := by subst hw; eclobu c1
      have c3 : Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 20 :: 21 :: callerSaved) :=
        Clobbers.trans c2 (Clobbers.mono hcy (fun k hk => by simp [callerSaved] at hk ⊢; omega))
      subst hu; eclobu c3
    · subst hu; sl_simp; rw [ey 2 (by decide), hw2]
    · subst hu; sl_simp; exact hy18
    · subst hu; sl_simp; exact hy19
    · subst hu; sl_simp; rw [ey 20 (by decide)]; subst hw; sl_simp; exact h20
    · subst hu; sl_simp; exact hy21
  sl_cases hbr
  · have hj1 : j + 1 < 6 := by
      rcases Nat.lt_or_ge (j + 1) 6 with h | h
      · exact h
      · exfalso; have : j + 1 = 6 := by omega
        subst hu; sl_simp at hbr; rw [hy21, hy9] at hbr
        obtain rfl : j = 5 := by omega
        exact hbr (by decide)
    iapply IH hj1 u hst' $$ HC HΦ [Hl] H0 HS HG HW K
    rw [hw2]; unfold giW
    rw [show x 2 - BitVec.ofNat 64 (8 * inW) = x 2 - 64 - BitVec.ofNat 64 (8 * 178) by unfold inW; bv_omega]
    iexact Hl
  · have hj1 : j + 1 = 6 := by
      subst hu; sl_simp at hbr; rw [hy21, hy9] at hbr
      have := congrArg BitVec.toNat (Decidable.of_not_not hbr); simp at this; omega
    rw [hj1] at hst'
    iapply in_ret hx0 hgp hsp hsl hst' $$ HC HΦ [Hl] H0 HS HG HW K
    rw [hw2]; unfold giW
    rw [show x 2 - BitVec.ofNat 64 (8 * inW) = x 2 - 64 - BitVec.ofNat 64 (8 * 178) by unfold inW; bv_omega]
    iexact Hl

include hx0 hgp hsp hsl in
theorem in_loop : ∀ (k j : Nat) (z : Nat → BitVec 64), j + k + 1 = 6 → InSt x j z →
    ⊢ inAt x f Φ pm &install_natives+0x40#64 z := by
  intro k
  induction k with
  | zero =>
    intro j z hk hst
    exact in_iter hx0 hgp hsp hsl hst (by omega) fun h => absurd h (by omega)
  | succ k ih =>
    intro j z hk hst
    exact in_iter hx0 hgp hsp hsl hst (by omega) fun _ z' hz' => ih (j + 1) z' (by omega) hz'

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `install_natives()` (`40009fa4`): bind each native's global to a fresh native-function object. -/
theorem install_natives_spec :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * inW)) inW -∗ globalsInv -∗ rtWorld -∗
      inK x f Φ -∗ WP (AExpr.run ⟨&install_natives#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ Hl HG HW K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hl, H0, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, ⟨%w6, H6⟩, ⟨%w7, H7⟩⟩ :=
    in_open hsl $$ Hl
  sl_step Hc
  sl_step Hc with H5
  sl_step Hc
  sl_step Hc with H4
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H7
  sl_step Hc with H6
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_regs z hz
  have hst : InSt x 0 z := by
    subst hz
    refine ⟨by eclobu (fun _ _ => rfl : Clobbers x x _), by sl_simp; bv_omega, by sl_simp; rfl,
      by sl_simp; unfold objTag; decide, by sl_simp, by sl_simp, by sl_simp⟩
  iapply in_loop hx0 hgp hsp hsl 5 0 z (by omega) hst $$ HC HΦ Hl H0 [H1 H2 H3 H4 H5 H6 H7] HG HW K
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [H6]; · iexact H6
  iexact H7

end inst

/-- `vm_stack` and `vm_stack_end` before `vm_init`. -/
def vmVars : IP := iprop(∃ a b : BitVec 64, ptsN &vm_stack#64 (.own 1) rwPerm 8 a ∗
  ptsN &vm_stack_end#64 (.own 1) rwPerm 8 b)

/-- The interpreter's value stack: `vm_stack = p`, `vm_stack_end = p + 8 MiB`, and the block. -/
def vmStackIs (p : Addr) : IP := iprop(ptsN &vm_stack#64 (.own 1) rwPerm 8 p ∗
  ptsN &vm_stack_end#64 (.own 1) rwPerm 8 (p + 0x800000#64) ∗ mblock p 0x800000 (List.replicate 0x800000 0))

section vminit
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
  (hsl : 8 * inW ≤ (x 2).toNat)

include hx0 hgp hsp hsl in
set_option maxHeartbeats 8000000 in
/-- `vm_init()` (`40004628`): allocate the value stack and install the natives. -/
theorem vm_init_spec :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * inW)) inW -∗ vmVars -∗ globalsInv -∗
      rtWorld -∗ (∀ x' p, ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - BitVec.ofNat 64 (8 * inW)) inW -∗
        vmStackIs p -∗ globalsInv -∗ rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&vm_init#64, x, f⟩) {{ Φ }} := by
  iintro #HC #HΦ Hl HV HG HW K
  unfold vmVars; icases HV with ⟨%a, %b, Va, Vb⟩
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, #HR, -⟩ := rtCtx_open $$ HC
  ihave ⟨%os, Hos, HSt, He, HA, HH, Hbn, Hd, Hsd⟩ := rtWorld_open.1 $$ HW
  ihave ⟨Hl, H2⟩ := (slots_split_top 2 (by unfold inW; omega) (k := inW) (a := x 2 - BitVec.ofNat 64 (8 * inW))
    (b := x 2 - 16) (by unfold inW at hsl ⊢; bv_omega)).1 $$ Hl
  ihave ⟨Hl, H18⟩ := (slots_split_top 18 (by unfold inW; omega) (k := inW - 2)
    (a := x 2 - BitVec.ofNat 64 (8 * inW)) (b := x 2 - 160) (by unfold inW at hsl ⊢; bv_omega)).1 $$ Hl
  ihave ⟨⟨%w0, H0⟩, H2⟩ := slots_succ.1 $$ H2
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ H2
  sl_step Hc
  sl_step Hc
  sl_step Hc with H1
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
  sl_step Hc with H1
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with Va
  all_goals try (rw [hy3]; rfl)
  sl_step Hc
  sl_step Hc with Vb
  all_goals try (rw [hy3]; rfl)
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have hcu : Clobbers x u callerSaved := by
    intro k hk
    subst hu
    by_cases k1 : k = 1
    · subst k1; sl_simp
    by_cases k2 : k = 2
    · subst k2; sl_simp; rw [hy2]; bv_omega
    have : k ≠ 15 := by rintro rfl; exact hk (by decide)
    have k10 : k ≠ 10 := by rintro rfl; exact hk (by decide)
    simp only [updX, k1, k2, this, _root_.false_and, if_false]
    rw [ey k hk]; subst hv; simp [updX, k1, k2, k10]
  have hu0 : u 0 = 0 := by subst hu; sl_simp; try exact hy0
  have hu2 : u 2 = x 2 := by subst hu; sl_simp; rw [hy2]; bv_omega
  have hu3 : u 3 = gpAddr := by subst hu; sl_simp; exact hy3
  have hu1 : u 1 = x 1 := by subst hu; sl_simp
  iapply install_natives_spec (x := u) (f := f) (Φ := Φ) (pm := pm) hu0 hu3 (by rw [hu2]; exact hsp)
    (by rw [hu2]; exact hsl) $$ HC HΦ [Hl H18 H0 H1] HG [Hos HSt He HA HH Hbn Hd Hsd] [K Va Vb Hm]
  · rw [hu2]
    iapply (slots_split_top 2 (by unfold inW; omega) (k := inW) (a := x 2 - BitVec.ofNat 64 (8 * inW))
      (b := x 2 - 16) (by unfold inW at hsl ⊢; bv_omega)).2
    isplitl [Hl H18]
    · iapply (slots_split_top 18 (by unfold inW; omega) (k := inW - 2)
        (a := x 2 - BitVec.ofNat 64 (8 * inW)) (b := x 2 - 160) (by unfold inW at hsl ⊢; bv_omega)).2
      iframe Hl
      subst hv; sl_simp; rw [show x 2 + 18446744073709551600#64 - 144 = x 2 - 160 by bv_omega]; iexact H18
    iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
    iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
    simp only [slots]; iempintro
  · unfold rtWorld; iexists os; iframe
  iintro %x' %hc' Hl HG HW
  rw [hu1, hu2]
  iapply K $$ %x' %(y 10) %(Clobbers.trans hcu hc') Hl [Va Vb Hm] HG HW
  unfold vmStackIs; iframe

end vminit

end JuicySteak.Sep
