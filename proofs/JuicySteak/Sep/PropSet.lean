import JuicySteak.Sep.PropGet
import JuicySteak.Sep.SetElem

/-! `rt_set_prop` (`4000ac08`): `v.name = x` through an inline cache, adding the property (a
shape transition) if needed. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

/-- `" (setting '"` -/
def spErrMid : List Byte := sb " (setting '"

/-- The format string after its first `%s`. -/
def spErrT : List Byte := spErrMid ++ 37 :: 115 :: geErrPost

/-- The format string at `4000fed8`. -/
def spErrF : List Byte := seErrPre ++ 37 :: 115 :: spErrT

omit G in
theorem spErr_img : (postText.drop 3616).take (spErrF.length + 1) = spErrF ++ [0] := by
  decide +kernel

omit G in
/-- `spErrF` with a `%s` for a property name, which may be null. -/
theorem spErr_fmt (a b : Addr) (args : List (BitVec 64)) (s : List Byte) (ss2 : List StrR) (l2 : Nat)
    {dq : DFrac} {pm : Perm} (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s)
    (hd : DirS (115#8 :: geErrPost) (b :: args) ss2 l2) :
    FmtS spErrF (a :: b :: args) (⟨a, dq, pm, s⟩ :: ss2)
      (seErrPre.length + (s.length + (spErrMid.length + (l2 + (geErrPost.length + 0))))) := by
  have hq : parseDir (115#8 :: spErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := spErrT } := by rfl
  have hp : parseDir ((115 : Byte) :: spErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := spErrT } := by rfl
  unfold spErrF
  refine FmtS.lits seErrPre (by decide +kernel) ?_
  refine (show (⟨a, dq, pm, s⟩ :: ss2 : List StrR) = [⟨a, dq, pm, s⟩] ++ ss2
    from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hq, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  simp only [hp, Dir.hasArg, Dir.isInt, Dir.nargs]
  unfold spErrT
  refine FmtS.lits spErrMid (by decide +kernel) ?_
  rw [show ss2 = ss2 ++ [] by simp]
  refine FmtS.dir _ _ _ _ _ _ (by simpa using hd) ?_
  simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
  exact FmtS.lits geErrPost (by decide +kernel) (FmtS.nil _)

/-- The properties of a shape are distinct interned names. -/
theorem shapeAt_nodup {s : Addr} : ∀ {ns : List Nat}, shapeAt s ns ⊢ ⌜ns.Nodup ∧ ∀ m ∈ ns, m < 4096⌝
  | [] => by iintro -; ipureintro; simp
  | n :: ns => by
    simp only [shapeAt]
    iintro ⟨%par, %⟨-, -, hn⟩, -, #Hpn, -, -, -, #Hr⟩
    ihave %h := shapeAt_nodup $$ Hr
    ihave ⟨%a, %ha, -⟩ := (show propName n ⊢ iprop(∃ a : Addr, ⌜n < 4096⌝ ∗
      ptsN (propNamesA + BitVec.ofNat 64 (8 * n)) .discard rwPerm 8 a ∗ gName a) from .rfl) $$ Hpn
    ipureintro
    refine ⟨List.nodup_cons.2 ⟨hn, h.1⟩, ?_⟩
    intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ha
    · exact h.2 m hm

omit G in
theorem nodup_len_le {N : Nat} {ns : List Nat} (hd : ns.Nodup) (h : ∀ m ∈ ns, m < N) : ns.length ≤ N := by
  have := (List.subperm_of_subset hd (l₂ := List.range N) (fun m hm => List.mem_range.2 (h m hm))).length_le
  simpa using this

theorem propName_lt {n : Nat} : propName n ⊢ ⌜n < 4096⌝ := by
  unfold propName
  iintro ⟨%a, %ha, -⟩; ipureintro; exact ha

theorem ptsN8_ne {a b : Addr} {w v : BitVec (8 * 8)} {dq : DFrac} {p p' : Perm} :
    ⊢ ptsN a (.own 1) p 8 w -∗ ptsN b dq p' 8 v -∗ ⌜a ≠ b⌝ := by
  simp only [ptsN, ptsC]
  iintro ⟨H1, -⟩ ⟨H2, -⟩
  iapply ghost_map_elem_ne $$ H1 H2

/-- A cell owned outside the shapes is no shape's `kids` field. -/
theorem shapes_fresh {t : Addr} {w : BitVec (8 * 8)} : ∀ {SM : MemF (List Nat)},
    ⊢ ptsN (t + 16#64) (.own 1) rwPerm 8 w -∗
      ([∗map] s ↦ ns ∈ SM, ∃ (k : Addr) (m : Nat), ptsN (s + 16#64) (.own 1) rwPerm 8 k ∗ kidChain m k ns) -∗
      ⌜get? SM t = none⌝ := by
  intro SM
  iintro H Hm
  cases hk : get? SM t with
  | none => ipureintro; rfl
  | some ns =>
    icases (BigSepM.bigSepM_lookup_acc hk).1 $$ Hm with ⟨⟨%k, %m, Hk, -⟩, -⟩
    ihave %h := ptsN8_ne $$ H Hk
    exact absurd rfl h

/-- Read the `kids` field of a shape. -/
theorem shapes_kids {s : Addr} {ns : List Nat} :
    ⊢ □ shapeAt s ns -∗ shapesInv -∗ ∃ (k : Addr) (m : Nat), ptsN (s + 16#64) (.own 1) rwPerm 8 k ∗
      □ kidChain m k ns ∗ (ptsN (s + 16#64) (.own 1) rwPerm 8 k -∗ shapesInv) := by
  iintro #Hs HI
  icases (show shapesInv ⊢ iprop(shapeAt rootShapeA [] ∗ ∃ SM : MemF (List Nat), (G.γs ↪●MAP SM) ∗
    [∗map] s ↦ ns ∈ SM, ∃ (k : Addr) (m : Nat), ptsN (s + 16#64) (.own 1) rwPerm 8 k ∗ kidChain m k ns)
    from .rfl) $$ HI with ⟨#Hr, %SM, Ha, Hm⟩
  ihave Hf := shapeAt_frag $$ Hs
  ihave %hl := ghost_map_lookup $$ Ha Hf
  icases (BigSepM.bigSepM_lookup_acc hl).1 $$ Hm with ⟨⟨%k, %m, Hk, #Hc⟩, Hcl⟩
  iexists k, m
  iframe Hk
  isplitr; · iexact Hc
  iintro Hk
  unfold shapesInv
  iframe Hr
  iexists SM
  iframe Ha
  iapply Hcl
  iexists k, m
  iframe Hk
  iexact Hc

/-- Add the shape `t`, `s` plus the property `n`, as the first child of `s`. -/
theorem shapes_add {s t : Addr} {ns : List Nat} {n : Nat} (hn : n ∉ ns) (ht : t ≠ 0 ∧ t.toNat % 8 = 0) :
    ⊢ □ shapeAt s ns -∗ □ propName n -∗ shapesInv -∗ ∃ k : Addr, ptsN (s + 16#64) (.own 1) rwPerm 8 k ∗
      (ptsN (s + 16#64) (.own 1) rwPerm 8 t -∗ ptsN t (.own 1) rwPerm 8 s -∗
        ptsN (t + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗
        ptsN (t + 12#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (ns.length + 1)) -∗
        ptsN (t + 16#64) (.own 1) rwPerm 8 0 -∗ ptsN (t + 24#64) (.own 1) rwPerm 8 k ==∗
        shapesInv ∗ shapeAt t (n :: ns)) := by
  iintro #Hs #Hpn HI
  icases (show shapesInv ⊢ iprop(shapeAt rootShapeA [] ∗ ∃ SM : MemF (List Nat), (G.γs ↪●MAP SM) ∗
    [∗map] s ↦ ns ∈ SM, ∃ (k : Addr) (m : Nat), ptsN (s + 16#64) (.own 1) rwPerm 8 k ∗ kidChain m k ns)
    from .rfl) $$ HI with ⟨#Hr, %SM, Ha, Hm⟩
  ihave Hf := shapeAt_frag $$ Hs
  ihave %hl := ghost_map_lookup $$ Ha Hf
  icases (BigSepM.bigSepM_delete hl).1 $$ Hm with ⟨⟨%k, %m, Hk, #Hc⟩, Hm⟩
  iexists k
  iframe Hk
  iintro Hk H0 H8 H12 H16 H24
  ihave %hd := shapes_fresh $$ H16 Hm
  ihave %hne := ptsN8_ne $$ H16 Hk
  have hts : s ≠ t := by intro h; subst h; exact hne rfl
  have hfr : get? SM t = none := by rw [LawfulPartialMap.get?_delete] at hd; simpa [hts] using hd
  imod ghost_map_insert_persist t (n :: ns) hfr $$ Ha with ⟨Ha, #Hft⟩
  imod ptsN_persist 8 _ _ _ $$ H0 with #H0
  imod ptsN_persist 4 _ _ _ $$ H8 with #H8
  imod ptsN_persist 4 _ _ _ $$ H12 with #H12
  imod ptsN_persist 8 _ _ _ $$ H24 with #H24
  ihave #Hst : shapeAt t (n :: ns) $$ []
  · simp only [shapeAt]
    iexists s
    isplitr; · ipureintro; exact ⟨ht.1, ht.2, hn⟩
    iframe Hft Hpn H0 H8 H12 Hs
  imodintro
  iframe Hst
  unfold shapesInv
  iframe Hr
  iexists insert SM t (n :: ns)
  iframe Ha
  iapply (BigSepM.bigSepM_insert hfr).2
  isplitl [H16]
  · iexists 0, 0
    iframe H16
    simp only [kidChain]
    ipureintro; trivial
  iapply (BigSepM.bigSepM_delete hl).2
  iframe Hm
  iexists t, m + 1
  iframe Hk
  simp only [kidChain]
  iright
  iexists n, k
  iframe Hst H24 Hc

/-- The `stdio`, allocator and OS part of `rtWorld`, passed along `rt_set_prop`. -/
abbrev spW (os : OS) : IP := iprop(osIs os ∗ stdStreams os ∗ errno ∗ allocInv)

/-- `rt_set_prop`'s stack: its 8-word frame above `js_error`'s 170. -/
theorem sp_open (x : Nat → BitVec 64) (hsl : 1424 ≤ (x 2).toNat) :
    slots (x 2 - 1424) 178 ⊢ slots (x 2 - 1424) 170 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗
      word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗
      word8 (x 2 - 8) := by
  iintro Hs
  ihave ⟨Hl, Hs⟩ := (slots_split (a := x 2 - 1424) (b := x 2 - 64) 170 8 (by bv_omega)).1 $$ Hs
  iframe Hl
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w1, H1⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w2, H2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w3, H3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w4, H4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w5, H5⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w6, H6⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%w7, H7⟩, -⟩ := slots_succ.1 $$ Hs
  isplitl [H0]; · iexists _; iexact H0
  isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
  isplitl [H6]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H6
  iexists _; iapply ptsN_mv (by bv_omega) $$ H7

theorem sp_close (x : Nat → BitVec 64) (hsl : 1424 ≤ (x 2).toNat) :
    slots (x 2 - 1424) 170 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗
      word8 (x 2 - 48) ∗ word8 (x 2 - 40) ∗ word8 (x 2 - 32) ∗ word8 (x 2 - 24) ∗ word8 (x 2 - 16) ∗
      word8 (x 2 - 8) ⊢ slots (x 2 - 1424) 178 := by
  iintro ⟨Hl, ⟨%w0, H0⟩, ⟨%w1, H1⟩, ⟨%w2, H2⟩, ⟨%w3, H3⟩, ⟨%w4, H4⟩, ⟨%w5, H5⟩, ⟨%w6, H6⟩, ⟨%w7, H7⟩⟩
  iapply (slots_split (a := x 2 - 1424) (b := x 2 - 64) 170 8 (by bv_omega)).2
  iframe Hl
  iapply slots_succ.2; isplitl [H0]; · iexists _; iexact H0
  iapply slots_succ.2; isplitl [H1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H1
  iapply slots_succ.2; isplitl [H2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H2
  iapply slots_succ.2; isplitl [H3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H3
  iapply slots_succ.2; isplitl [H4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H4
  iapply slots_succ.2; isplitl [H5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H5
  iapply slots_succ.2; isplitl [H6]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H6
  iapply slots_succ.2; isplitl [H7]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H7
  simp only [slots]; iempintro

/-- The frame of `rt_set_prop` once all its registers are saved. -/
abbrev spM (x : Nat → BitVec 64) : IP :=
  iprop(slots (x 2 - 1424) 170 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 56) ∗ sv (x 2 - 48) (x 21) ∗
    sv (x 2 - 40) (x 19) ∗ sv (x 2 - 32) (x 18) ∗ sv (x 2 - 24) (x 9) ∗ sv (x 2 - 16) (x 8) ∗
    sv (x 2 - 8) (x 1))

/-- Registers inside `rt_set_prop`'s frame: `s3` holds the inline cache. -/
def SP (x y : Nat → BitVec 64) : Prop :=
  Clobbers x y (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 21 :: callerSaved) ∧ y 2 = x 2 - 64 ∧ y 19 = x 11

/-- After `rt_set_prop` returns. -/
abbrev spR (x f : Nat → BitVec 64) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = x 12⌝ -∗ slots (x 2 - 1424) 178 -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

section sp
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1424 ≤ (x 2).toNat)
include hx0 hgp hsp hsl

set_option maxHeartbeats 4000000 in
/-- `+0x170`: restore all registers and return `a2`. -/
theorem sp_ret {y : Nat → BitVec 64} (hy : SP x y) (h12 : y 12 = x 12) :
    ⊢ textCode -∗ spM x -∗ spR x f Φ -∗ WP (AExpr.run ⟨&rt_set_prop+0x170#64, y, f⟩) {{ Φ }} := by
  iintro #Hc ⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩ K
  obtain ⟨hyA, hy2, hy19⟩ := hy
  sl_step Hc with H6
  sl_step Hc with H7
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with H2
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z [] [Hl H0 H1 H2 H3 H4 H5 H6 H7]
  · ipureintro; refine ⟨by subst hz; restore_clob hyA, by subst hz; sl_simp; exact h12⟩
  iapply sp_close x hsl
  iframe Hl H0 H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  isplitl [H5]; · iexists _; iexact H5
  isplitl [H6]; · iexists _; iexact H6
  iexists _; iexact H7

set_option maxHeartbeats 4000000 in
/-- `+0x38` with `s0`, `s1`, `s2` and `s5` restored: restore `ra` and `s3` and return `a2`. -/
theorem sp_ret38 {y : Nat → BitVec 64} (hy : SP x y) (h12 : y 12 = x 12) (h8 : y 8 = x 8) (h9 : y 9 = x 9)
    (h18 : y 18 = x 18) (h21 : y 21 = x 21) :
    ⊢ textCode -∗ spM x -∗ spR x f Φ -∗ WP (AExpr.run ⟨&rt_set_prop+0x38#64, y, f⟩) {{ Φ }} := by
  iintro #Hc ⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩ K
  obtain ⟨hyA, hy2, hy19⟩ := hy
  have hyB : Clobbers x y (1 :: 2 :: 19 :: callerSaved) := by
    intro j hj
    rcases (show j = 8 ∨ j = 9 ∨ j = 18 ∨ j = 21 ∨ (j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 18 ∧ j ≠ 21) by omega)
      with rfl | rfl | rfl | rfl | h
    · exact h8
    · exact h9
    · exact h18
    · exact h21
    · apply hyA; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj ⊢
      omega
  sl_step Hc with H7
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  iapply K $$ %z [] [Hl H0 H1 H2 H3 H4 H5 H6 H7]
  · ipureintro; refine ⟨by subst hz; restore_clob hyB, by subst hz; sl_simp; exact h12⟩
  iapply sp_close x hsl
  iframe Hl H0 H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  isplitl [H5]; · iexists _; iexact H5
  isplitl [H6]; · iexists _; iexact H6
  iexists _; iexact H7

end sp

section heap
variable [HG : HeapGS]

set_option maxHeartbeats 4000000 in
/-- The error tail of `rt_set_prop` (`+0x250`, `null`/`undefined` receiver): never returns. -/
theorem sp_err {y f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {n : Nat} {w : BitVec 32}
    (hy0 : y 0 = 0) (hgp : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hsl : 1360 ≤ (y 2).toNat)
    (hal : (y 19).toNat % 8 = 0) (hw : w = BitVec.ofNat 32 n) :
    ⊢ □ rtCtx pm -∗ □ valOk (y 10) -∗ □ propName n -∗ ptsN (y 19 + 16#64) (.own 1) rwPerm 4 w -∗
      slots (y 2 - 1360) 170 -∗ word8 (y 2 + 16#64) -∗ word8 (y 2 + 32#64) -∗ word8 (y 2 + 40#64) -∗
      word8 (y 2 + 48#64) -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run ⟨&rt_set_prop+0x250#64, y, f⟩) {{ Φ }} := by
  subst hw
  iintro #HC #Hv #Hpn Hn Hs ⟨%w0, H0⟩ ⟨%w1, H1⟩ ⟨%w2, H2⟩ ⟨%w3, H3⟩ HW HΦ
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave HM := roImg_str (pm := pm) 3616 _ spErr_img (by decide) $$ HI
  ihave ⟨%nm, %hn, #Hpa, #Hg⟩ := (show propName n ⊢ iprop(∃ a : Addr, ⌜n < 4096⌝ ∗
    ptsN (propNamesA + BitVec.ofNat 64 (8 * n)) .discard rwPerm 8 a ∗ gName a) from .rfl) $$ Hpn
  ihave ⟨%pn, %t, %hpn, #Ht⟩ := (show gName nm ⊢ iprop(∃ (pn : Perm) (s : List Byte), ⌜pn.r = true⌝ ∗
    cstrQ nm .discard pn s) from .rfl) $$ Hg
  have hal16 : (y 19 + 16#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  sl_step Hc with H3
  sl_step Hc with H2
  sl_step Hc with H1
  sl_step Hc with H0
  sl_step Hc
  iapply type_name_spec (by sl_simp; try exact hy0) $$ HC [Hv] HW
  · sl_simp; iexact Hv
  iintro %x' %hc #HT HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  have h2 : x' 2 = y 2 := by rw [hc 2 (by decide)]; sl_simp
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hy0
  have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; exact hgp
  have h19 : x' 19 = y 19 := by rw [hc 19 (by decide)]; sl_simp
  sl_simp
  try simp only [BitVec.reduceAnd]
  rw [← h19]
  have hal16' : (x' 19 + 16#64).toNat % 4 = 0 := by rw [h19]; exact hal16
  ihave ⟨%s, %⟨ha, h37, hsl'⟩, %h0s, HT⟩ := (show tyName pm (x' 10) ⊢ iprop(∃ s, ⌜x' 10 ≠ 0 ∧ 37 ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜0 ∉ s⌝ ∗ bytesQ (x' 10) .discard pm (s ++ [0])) from .rfl) $$ HT
  have hpa : 1073939360#64 + BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 3#6 =
      propNamesA + BitVec.ofNat 64 (8 * n) := by
    have e : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e, shl3]
  sl_step Hc with Hn
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpa
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have hv0 : v 0 = 0 := by subst hv; sl_simp; try exact h0
  have hv3 : v 3 = gpAddr := by subst hv; sl_simp; exact h3
  have hv2 : v 2 = y 2 := by subst hv; sl_simp; exact h2
  have hv10 : v 10 = 1073808552#64 := by subst hv; sl_simp
  have hv11 : v 11 = x' 10 := by subst hv; sl_simp
  have hv12 : v 12 = nm := by subst hv; sl_simp
  ihave ⟨%h0t, Htb⟩ := (show cstrQ nm .discard pn t ⊢ iprop(⌜0 ∉ t⌝ ∗ bytesQ nm .discard pn (t ++ [0]))
    from .rfl) $$ Ht
  iapply wp_cstr_len $$ Htb
  iintro %htl -
  ihave ⟨%ss2, %l2, %⟨hd, hl2⟩, H2s⟩ := gpName_str nm [v 13, v 14, v 15, v 16, v 17] hpn $$ Ht
  iapply js_error_spec (x := v) (ss := ⟨v 11, .discard, pm, s⟩ :: ss2) (fs := spErrF)
    hv0 hv3 (by rw [hv2]; exact hsp) (by rw [hv2]; exact hsl) hpm hpm
    (by decide +kernel) (by decide +kernel)
    ⟨_, spErr_fmt _ _ _ s ss2 l2 (by rw [hv11]; exact ha) hpm h0s (by rw [hv12]; exact hd), by
      simp only [seErrPre, spErrMid, geErrPost, sb]; simp; omega⟩
    $$ Hc HF HR [Hs] Hos HS [HM] [HT H2s] Hbn Hd HΦ
  · rw [hv2]; iexact Hs
  · rw [hv10]; iexact HM
  · simp only [strsAt]; rw [hv11]
    isplitl [HT]; · iexact HT
    iexact H2s

omit HG in
set_option maxHeartbeats 4000000 in
/-- `rt_set_prop`'s out-of-memory exit at `+0x28c` (as `oom_exit`). -/
theorem sp_oom {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots (x 2 - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run ⟨&rt_set_prop+0x28c#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR Hs Hos ⟨%po, %pe, %fo, %uo, %ao, %fe, %ue, %ae, %qo, %qe, Hpo, Hpe, HFo, HFe, %hout⟩ HΦ
  sl_step Hc with Hpe
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply fwrite_spec (bs := oomMsg) (fd := fe) (by sl_simp; try exact hx0) (by sl_simp; try exact hsp) hout.2.1 (by sl_simp; rfl) hpm $$ Hc [Hs] Hos [HFe] []
  · sl_simp; iexact Hs
  · sl_simp; iexact HFe
  · icases HR with ⟨#HR, -⟩; sl_simp; iexact HR
  iintro %os' %x' %pos' %⟨hc, hs⟩ Hs Hos HFe -
  sl_simp
  sl_step Hc
  sl_step Hc
  have h2 : x' 2 = x 2 := by rw [hc 2 (by decide)]; sl_simp
  ihave ⟨-, Hs⟩ := (slots_split (a := x 2 - 128) (b := x 2 - 80) 6 10 (by bv_omega)).1 $$ Hs
  iapply libc_exit_spec (by sl_simp; rw [hc 0 (by decide)]; sl_simp; try exact hx0)
    (by sl_simp; rw [h2]; exact hsp) (by sl_simp; rw [hc 3 (by decide)]; sl_simp; exact hgp) $$ Hc [Hs] Hos [Hpo Hpe HFo HFe] [HΦ]
  · sl_simp; rw [h2]; iexact Hs
  · iexists po, pe, fo, uo, ao, fe, ue, ae, qo, pos'
    iframe Hpo Hpe HFo HFe
    ipureintro; exact ⟨hout.1.of_same hs, hout.2.1.of_same hs, hout.2.2⟩
  · have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
    sl_simp; (try rw [h0]); iexact HΦ

end heap

theorem SP.step {x y z : Nat → BitVec 64} (hy : SP x y)
    (hc : Clobbers y z (1 :: 8 :: 9 :: 18 :: 21 :: callerSaved)) : SP x z :=
  ⟨hy.1.trans (hc.mono (by
    intro j hj
    simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢
    omega)), (hc 2 (by decide)).trans hy.2.1, (hc 19 (by decide)).trans hy.2.2⟩

/-- Append a word to the slots of an object. -/
theorem obj_push (vs : List (BitVec 64)) (rest : List Byte) (d : Addr) (hr : 8 ≤ rest.length) :
    bytesAt d rwPerm (wordsBytes vs ++ rest) ⊢ word8 (d + BitVec.ofNat 64 (8 * vs.length)) ∗
      ∀ w, ptsN (d + BitVec.ofNat 64 (8 * vs.length)) (.own 1) rwPerm 8 w -∗
        bytesAt d rwPerm (wordsBytes (vs ++ [w]) ++ rest.drop 8) := by
  iintro H
  ihave ⟨H1, -, H3, H4⟩ := arr_ext_open vs rest d vs.length (Nat.le_refl _) (by omega) $$ H
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add]
  iframe H3
  iintro %w Hw
  have hc := arr_ext_close vs (rest.drop 8) d 0 w
  simp only [List.replicate, List.append_nil, Nat.add_zero] at hc
  iapply hc
  iframe H1
  isplitr
  · simp [wordsBytes]; iempintro
  isplitl [Hw]; · iexact Hw
  iexact H4

theorem ic_close {a : Addr} {n : Nat} {sh nx : BitVec 64} {sl : BitVec 32} :
    ⊢ ptsN a (.own 1) rwPerm 8 sh -∗ ptsN (a + 8#64) (.own 1) rwPerm 8 nx -∗
      ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (a + 20#64) (.own 1) rwPerm 4 sl -∗
      icOk n sh nx sl -∗ icCell a n := by
  iintro H0 H1 H2 H3 Hok
  unfold icCell; iexists sh, nx, sl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  iexact Hok

set_option maxHeartbeats 4000000 in
/-- The inlined `shape_slot(s, name)` of `rt_set_prop` (`+0xa8`, `s` in `a5`): it ends at `+0xb4`
(not found) or at `+0x130` with the slot in `a4` and `a5`. -/
theorem sp_slot_loop {f : Nat → BitVec 64} {Φ : Byte → IP} {n : Nat} (hn : n < 4096) :
    ∀ (ms : List Nat) (y : Nat → BitVec 64), ms.length ≤ 8192 → y 0 = 0 → y 18 = BitVec.ofNat 64 n →
    ⊢ textCode -∗ □ shapeAt (y 15) ms -∗
      ((∀ y', ⌜Clobbers y y' [13, 14, 15] ∧ n ∉ ms⌝ -∗
          WP (AExpr.run ⟨&rt_set_prop+0xb4#64, y', f⟩) {{ Φ }}) ∧
       (∀ y' m, ⌜Clobbers y y' [13, 14, 15] ∧ m < ms.length ∧ y' 14 = BitVec.ofNat 64 m ∧
          y' 15 = BitVec.ofNat 64 m⌝ -∗ WP (AExpr.run ⟨&rt_set_prop+0x130#64, y', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨&rt_set_prop+0xa8#64, y, f⟩) {{ Φ }} := by
  intro ms
  induction ms with
  | nil =>
    intro y _ hy0 h18
    iintro #Hc #Hs K
    simp only [shapeAt]
    icases Hs with ⟨%hr, -, #Hp, -⟩
    have hal : (y 15).toNat % 8 = 0 := by rw [hr]; decide
    sl_step Hc
    sl_step Hc with Hp
    sl_step Hc
    rw [if_neg (by simp)]
    sl_regs y' hy'
    icases K with ⟨K, -⟩
    iapply K; ipureintro; subst hy'; exact ⟨by clobbers, by simp⟩
  | cons m ms ih =>
    intro y hl hy0 h18
    iintro #Hc #Hs K
    simp only [shapeAt]
    icases Hs with ⟨%par, %⟨hs0, hal, hm⟩, -, #Hpn, #Hpar, #Hname, #Hnp, #Hrest⟩
    ihave %hp0 := shapeAt_ne0 $$ Hrest
    ihave %hm4 := propName_lt $$ Hpn
    have hal8 := al8 hal
    have hal12 := al12 hal
    sl_step Hc
    sl_step Hc with Hpar
    sl_step Hc
    sl_cases hb
    rotate_left
    · exfalso; exact hb hp0
    sl_step Hc with Hname
    sl_step Hc
    rw [se_sext m (by omega), h18]
    sl_cases hb2
    · sl_step Hc with Hnp
      sl_step Hc; sl_step Hc; sl_step Hc
      sl_cases hb3
      · exfalso; simp at hl; rw [addiw_dec (by omega)] at hb3; revert hb3; simp [BitVec.slt, BitVec.toInt]; omega
      · sl_regs y' hy'
        icases K with ⟨-, K⟩
        iapply K $$ %y' %ms.length
        ipureintro
        refine ⟨by subst hy'; clobbers, by simp, ?_, ?_⟩ <;>
          (subst hy'; sl_simp; simp at hl; exact addiw_dec (by omega))
    · have hmn : m ≠ n := fun h => hb2 (by rw [h])
      sl_regs w hw
      have hw15 : w 15 = par := by subst hw; sl_simp
      have hcw : Clobbers y w [13, 14, 15] := by subst hw; clobbers
      iapply ih w (by simp at hl; omega) (by rw [← hy0]; exact hcw 0 (by decide))
        (by rw [← h18]; exact hcw 18 (by decide)) $$ Hc [] [K]
      · rw [hw15]; iexact Hrest
      isplit
      · icases K with ⟨K, -⟩
        iintro %y' %⟨h, hn'⟩; iapply K; ipureintro; refine ⟨hcw.trans h, ?_⟩
        simp only [List.mem_cons, not_or]; exact ⟨fun h => hmn h.symm, hn'⟩
      · icases K with ⟨-, K⟩
        iintro %y' %m' %⟨h, hm', h14, h15⟩; iapply K; ipureintro
        exact ⟨hcw.trans h, by simp; omega, h14, h15⟩

omit G in
theorem sp_dbl {c : Nat} (h : c < 2 ^ 30) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 c) <<< 1#5) = BitVec.ofNat 64 (2 * c) := by
  rw [se_sw]
  have e : BitVec.ofNat 32 c <<< 1#5 = BitVec.ofNat 32 (2 * c) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [e, se_sext _ (by omega)]

omit G in
theorem sp_zext {c : Nat} (h : c < 2 ^ 32) : BitVec.ofNat 64 c <<< 32#6 >>> 32#6 = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega

omit G in
theorem sp_pack (v w : BitVec 64) : v <<< 32#6 >>> 32#6 ||| w <<< 32#6 =
    ((w.extractLsb' 0 32 ++ v.extractLsb' 0 32).cast (by decide) : BitVec (8 * 8)) := by
  bv_decide

omit G in
theorem sp_lo (v : BitVec 32) : BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by bv_decide

omit G in
theorem sp_inc (l : Nat) (h : l + 1 < 2 ^ 32) :
    BitVec.extractLsb' 0 32 (BitVec.ofNat 64 l + 1#64) = BitVec.ofNat 32 (l + 1) := by
  apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem shape_blk {p : Addr} :
    bytesAt p rwPerm (List.replicate 32 0) ⊢
      ptsN p (.own 1) rwPerm 8 0 ∗ ptsN (p + 8#64) (.own 1) rwPerm 8 0 ∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 0 ∗ ptsN (p + 24#64) (.own 1) rwPerm 8 0 := by
  have hr : List.replicate 32 (0 : Byte) = bytesOf 8 0 ++ (bytesOf 8 0 ++ (bytesOf 8 0 ++ bytesOf 8 0)) := rfl
  rw [hr]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp [bytesOf_length]
  refine (bytesQ_append _ _ _).1.trans (sep_mono ?_ ?_)
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length]
    rw [show p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = p + 16#64 by bv_omega]
  · rw [ptsN_eq_bytes]; simp only [bytesOf_length]
    rw [show p + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = p + 24#64 by bv_omega]

set_option maxHeartbeats 4000000 in
/-- The walk of `rt_set_prop` over the transitions of a shape with properties `ns` (`+0xc8`, the
kid in `s0`, `n` in `s2`): it ends at `+0xd0` with the kid adding `n` in `s0`, or at `+0x1c8`. -/
theorem sp_kloop {f : Nat → BitVec 64} {Φ : Byte → IP} {n : Nat} {ns : List Nat} (hn : n < 4096) :
    ∀ (m : Nat) (y : Nat → BitVec 64), y 8 ≠ 0 → y 0 = 0 → y 18 = BitVec.ofNat 64 n →
    ⊢ textCode -∗ □ kidChain m (y 8) ns -∗
      ((∀ y', ⌜Clobbers y y' [8, 15]⌝ -∗ □ shapeAt (y' 8) (n :: ns) -∗
          WP (AExpr.run ⟨&rt_set_prop+0xd0#64, y', f⟩) {{ Φ }}) ∧
       (∀ y', ⌜Clobbers y y' [8, 15]⌝ -∗ WP (AExpr.run ⟨&rt_set_prop+0x1c8#64, y', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨&rt_set_prop+0xc8#64, y, f⟩) {{ Φ }} := by
  intro m
  induction m with
  | zero =>
    intro y hk _ _
    iintro #Hc #Hch K
    simp only [kidChain]
    icases Hch with %h
    exact absurd h hk
  | succ m ih =>
    intro y hk hy0 h18
    iintro #Hc #Hch K
    simp only [kidChain]
    icases Hch with (%h | ⟨%n', %sb, #Hs, #Hsb, #Hr⟩)
    · exact absurd h hk
    ihave %hns := shapeAt_nodup $$ Hs
    ihave %hal := shapeAt_al $$ Hs
    have hn' : n' < 4096 := hns.2 n' (List.mem_cons_self ..)
    ihave ⟨%par, -, -, -, -, #H8, -, -⟩ := (show shapeAt (y 8) (n' :: ns) ⊢ iprop(∃ par : Addr,
      ⌜y 8 ≠ 0 ∧ (y 8).toNat % 8 = 0 ∧ n' ∉ ns⌝ ∗ (G.γs ↪◯MAP[y 8]{.discard} (n' :: ns)) ∗ propName n' ∗
      ptsN (y 8) .discard rwPerm 8 par ∗ ptsN (y 8 + 8#64) .discard rwPerm 4 (BitVec.ofNat 32 n') ∗
      ptsN (y 8 + 12#64) .discard rwPerm 4 (BitVec.ofNat 32 (ns.length + 1)) ∗ shapeAt par ns) from .rfl) $$ Hs
    have hal8 := al8 hal
    have hal24 : (y 8 + 24#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
    sl_step Hc with H8
    sl_step Hc
    rw [se_sext _ (by omega), h18]
    sl_cases hb
    · sl_step Hc with Hsb
      sl_step Hc
      sl_cases hb2
      · sl_regs y' hy'
        icases K with ⟨-, K⟩
        iapply K; ipureintro; subst hy'; clobbers
      · sl_regs w hw
        have hcw : Clobbers y w [8, 15] := by subst hw; clobbers
        iapply ih w (by subst hw; sl_simp; exact hb2) ((hcw 0 (by decide)).trans hy0)
          ((hcw 18 (by decide)).trans h18) $$ Hc [] [K]
        · have : w 8 = sb := by subst hw; sl_simp
          rw [this]; iexact Hr
        isplit
        · icases K with ⟨K, -⟩
          iintro %y' %h; iapply K; ipureintro; exact hcw.trans h
        · icases K with ⟨-, K⟩
          iintro %y' %h; iapply K; ipureintro; exact hcw.trans h
    · have e : n' = n := by
        have := congrArg BitVec.toNat (Classical.not_not.1 hb); simp at this; omega
      subst e
      sl_regs y' hy'
      icases K with ⟨K, -⟩
      iapply K $$ [] []
      · ipureintro; subst hy'; clobbers
      · have : y' 8 = y 8 := by subst hy'; sl_simp
        rw [this]; iexact Hs

section heap2
variable [HG : HeapGS]

theorem objO_close {p sh d : Addr} {cap : Nat} {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      shapeAt sh ns -∗ ([∗list] v ∈ vs, valOk v) -∗ objBodyO p := by
  iintro Hcap Hsh Hdp Hm Hsa Hvs
  unfold objBodyO objRaw
  iexists sh, ns, vs
  isplitl [Hcap Hsh Hdp Hm]
  · iexists cap, d, rest
    isplitr; · ipureintro; exact hc
    isplitl [Hcap]; · iexact Hcap
    isplitl [Hsh]; · iexact Hsh
    isplitl [Hdp]; · iexact Hdp
    iexact Hm
  isplitl [Hsa]; · iexact Hsa
  iexact Hvs

/-- What `rt_set_prop`'s paths hand back. -/
abbrev spKo (x f : Nat → BitVec 64) (Φ : Byte → IP) (p : Addr) (n : Nat) (os : OS) : IP :=
  iprop(objBodyO p -∗ icCell (x 11) n -∗ shapesInv -∗ spW os -∗ spR x f Φ)

theorem spM_intro (x : Nat → BitVec 64) :
    ⊢ slots (x 2 - 1424) 170 -∗ word8 (x 2 - 64) -∗ word8 (x 2 - 56) -∗ sv (x 2 - 48) (x 21) -∗
      sv (x 2 - 40) (x 19) -∗ sv (x 2 - 32) (x 18) -∗ sv (x 2 - 24) (x 9) -∗ sv (x 2 - 16) (x 8) -∗
      sv (x 2 - 8) (x 1) -∗ spM x := by
  iintro Hl H0 H1 H2 H3 H4 H5 H6 H7
  isplitl [Hl]; · iexact Hl
  isplitl [H0]; · iexact H0
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  isplitl [H3]; · iexact H3
  isplitl [H4]; · iexact H4
  isplitl [H5]; · iexact H5
  isplitl [H6]; · iexact H6
  iexact H7

section sp2
variable {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
  (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hstk : 1424 ≤ (x 2).toNat)
include hx0 hgp hsp hstk

set_option maxHeartbeats 8000000 in
/-- The inline-cache hit of `rt_set_prop` (`+0x194`). -/
theorem sp_fast {y : Nat → BitVec 64} {os : OS} {n cap : Nat} {p sh d nx : Addr} {sl : BitVec 32}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hy : SP x y) (h12 : y 12 = x 12) (h9 : y 9 = p) (h11 : y 11 = x 11) (h21 : y 21 = sh)
    (hal : (x 11).toNat % 8 = 0) (hp : p.toNat % 16 = 0)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ textCode -∗ □ valOk (x 12) -∗ □ shapeAt sh ns -∗ □ ([∗list] v ∈ vs, valOk v) -∗ □ icOk n sh nx sl -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      ptsN (x 11) (.own 1) rwPerm 8 sh -∗ ptsN (x 11 + 8#64) (.own 1) rwPerm 8 nx -∗
      ptsN (x 11 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (x 11 + 20#64) (.own 1) rwPerm 4 sl -∗
      spM x -∗ shapesInv -∗ spW os -∗ spKo x f Φ p n os -∗
      WP (AExpr.run ⟨&rt_set_prop+0x194#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #Hx #Hsa #Hvs #Hok Hcap Hsh Hdp Hm Hi0 Hi1 Hi2 Hi3 HM HS HW K
  ihave %hs0 := shapeAt_ne0 $$ Hsa
  ihave ⟨%ns', #Hsa', #Hc'⟩ := (show icOk n sh nx sl ⊢ iprop(∃ ns', shapeAt sh ns' ∗
      (⌜nx = 0 ∧ sl.toNat < ns'.length⌝ ∨ ⌜nx ≠ 0 ∧ sl.toNat = ns'.length ∧ ns'.length < 4⌝ ∗
        shapeAt nx (n :: ns'))) by
    unfold icOk; iintro (%h | H)
    · exact absurd h hs0
    · iexact H) $$ Hok
  ihave %he := shapeAt_agree $$ Hsa Hsa'
  subst he
  have hal20 : (x 11 + 20#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hal8 : (x 11 + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hp8 : (p + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hp16 : (p + 16#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have e : BitVec.setWidth 64 sl <<< 3#6 = BitVec.ofNat 64 (8 * sl.toNat) := by
    rw [← shl3]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  have hd16 : d.toNat % 16 = 0 := hmb.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy2 : y 2 = x 2 - 64 := hy.2.1
  have hlen := hmb.2.2.2
  simp only [List.length_append, wordsBytes_length] at hlen
  icases Hc' with (%⟨hnx, hsl⟩ | ⟨%⟨hnx, hsl, h4⟩, #Hnx⟩)
  · subst hnx
    have hmv : sl.toNat < vs.length := by omega
    ihave ⟨He, Hbc⟩ := arr_set vs rest sl.toNat d hmv $$ Hb
    sl_step Hc with Hi3
    sl_step Hc with Hdp
    sl_step Hc with Hi1
    sl_step Hc
    rw [e]
    sl_step Hc
    sl_step Hc with He
    sl_step Hc
    rw [if_pos trivial]
    sl_regs z hz
    rw [h12]
    ihave Hb := Hbc $$ He
    iapply sp_ret hx0 hgp hsp hstk (y := z) (SP.step hy (by subst hz; clobbers))
      (by subst hz; sl_simp; exact h12) $$ Hc HM
    iapply K $$ [Hcap Hsh Hdp Hbh Hbp Hb] [Hi0 Hi1 Hi2 Hi3] HS HW
    · iapply objO_close (rest := rest) (vs := vs.set sl.toNat (x 12)) (ns := ns)
        ⟨by simp; omega, hc.2⟩ $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hsa
      · unfold mblock
        isplitr
        · ipureintro
          refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
          simp only [List.length_append, wordsBytes_length, List.length_set]; omega
        isplitl [Hbh]; · iexact Hbh
        isplitl [Hbp]; · iexact Hbp
        iexact Hb
      · iapply valOks_set vs _ _ hmv
        isplitl; · iexact Hvs
        iexact Hx
    · iapply ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok
  · have hr8 : 8 ≤ rest.length := by omega
    ihave ⟨⟨%w, He⟩, Hbc⟩ := obj_push vs rest d hr8 $$ Hb
    have esl : BitVec.ofNat 64 (8 * sl.toNat) = BitVec.ofNat 64 (8 * vs.length) := by rw [hsl, hc.1]
    sl_step Hc with Hi3
    sl_step Hc with Hdp
    sl_step Hc with Hi1
    sl_step Hc
    rw [e, esl]
    sl_step Hc
    sl_step Hc with He
    sl_step Hc
    rw [if_neg hnx]
    sl_step Hc with Hsh
    icases HM with ⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩
    sl_step Hc with H6
    sl_step Hc with H5
    sl_step Hc with H4
    sl_step Hc with H2
    sl_step Hc
    sl_regs z hz
    rw [h12]
    ihave Hb := Hbc $$ He
    iapply sp_ret38 hx0 hgp hsp hstk (y := z) (SP.step hy (by subst hz; clobbers))
      (by subst hz; sl_simp; exact h12) (by subst hz; sl_simp) (by subst hz; sl_simp)
      (by subst hz; sl_simp) (by subst hz; sl_simp) $$ Hc [Hl H0 H1 H2 H3 H4 H5 H6 H7]
    · iapply spM_intro $$ Hl H0 H1 H2 H3 H4 H5 H6 H7
    iapply K $$ [Hcap Hsh Hdp Hbh Hbp Hb] [Hi0 Hi1 Hi2 Hi3] HS HW
    · iapply objO_close (rest := rest.drop 8) (vs := vs ++ [x 12]) (ns := n :: ns)
        ⟨by simp; omega, by simp; omega, hc.2.2⟩ $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hnx
      · unfold mblock
        isplitr
        · ipureintro
          refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
          simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_cons,
            List.length_nil]; omega
        isplitl [Hbh]; · iexact Hbh
        isplitl [Hbp]; · iexact Hbp
        iexact Hb
      · iapply BigSepL.bigSepL_snoc.2
        isplitl; · iexact Hvs
        iexact Hx
    · iapply ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok

set_option maxHeartbeats 8000000 in
/-- `rt_set_prop` with the property found in the shape (`+0x130`, slot `m` in `a4` and `a5`):
store it, fill the inline cache, and return. -/
theorem sp_found {y : Nat → BitVec 64} {os : OS} {n cap m : Nat} {p sh d w0 w1 : Addr} {w3 : BitVec 32}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hy : SP x y) (h12 : y 12 = x 12) (h9 : y 9 = p) (h21 : y 21 = sh)
    (h14 : y 14 = BitVec.ofNat 64 m) (h15 : y 15 = BitVec.ofNat 64 m) (hm : m < ns.length)
    (hal : (x 11).toNat % 8 = 0) (hp : p.toNat % 16 = 0)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ textCode -∗ □ valOk (x 12) -∗ □ shapeAt sh ns -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      ptsN (x 11) (.own 1) rwPerm 8 w0 -∗ ptsN (x 11 + 8#64) (.own 1) rwPerm 8 w1 -∗
      ptsN (x 11 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (x 11 + 20#64) (.own 1) rwPerm 4 w3 -∗
      spM x -∗ shapesInv -∗ spW os -∗ spKo x f Φ p n os -∗
      WP (AExpr.run ⟨&rt_set_prop+0x130#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #Hx #Hsa #Hvs Hcap Hsh Hdp Hm Hi0 Hi1 Hi2 Hi3 HM HS HW K
  obtain ⟨hyA, hy2, hy19⟩ := hy
  have hal20 : (x 11 + 20#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hal8 : (x 11 + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hp16 : (p + 16#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  have hd16 : d.toNat % 16 = 0 := hmb.1
  have hlen := hmb.2.2.2
  simp only [List.length_append, wordsBytes_length] at hlen
  have hmv : m < vs.length := by omega
  ihave ⟨He, Hbc⟩ := arr_set vs rest m d hmv $$ Hb
  icases HM with ⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩
  sl_step Hc with Hdp
  sl_step Hc
  rw [h14, shl3]
  sl_step Hc with H6
  sl_step Hc with H7
  sl_step Hc
  sl_step Hc with He
  sl_step Hc with Hi0
  sl_step Hc with Hi3
  sl_step Hc with Hi1
  sl_step Hc with H5
  sl_step Hc with H4
  sl_step Hc with H2
  sl_step Hc with H3
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  rw [h12]
  ihave Hb := Hbc $$ He
  ihave Hob := objO_close (rest := rest) (vs := vs.set m (x 12)) (ns := ns)
      ⟨by simp; omega, hc.2⟩ $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hsa [Hvs]
  · unfold mblock
    isplitr
    · ipureintro
      refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
      simp only [List.length_append, wordsBytes_length, List.length_set]; omega
    isplitl [Hbh]; · iexact Hbh
    isplitl [Hbp]; · iexact Hbp
    iexact Hb
  · iapply valOks_set vs _ _ hmv
    isplitl; · iexact Hvs
    iexact Hx
  ihave Hic := ic_close (sl := BitVec.ofNat 32 m) $$ Hi0 Hi1 Hi2 [Hi3] []
  · rw [h15, se_sw]; iexact Hi3
  · unfold icOk; iright; iexists ns; rw [h21]; isplit
    · iexact Hsa
    · ileft; ipureintro; refine ⟨(hyA 0 (by decide)).trans hx0, ?_⟩; simp; omega
  ihave HR := K $$ Hob Hic HS HW
  iapply HR $$ %z [] [Hl H0 H1 H2 H3 H4 H5 H6 H7]
  · ipureintro; refine ⟨by subst hz; restore_clob hyA, by subst hz; sl_simp; exact h12⟩
  iapply sp_close x hstk
  iframe Hl H0 H1
  isplitl [H2]; · iexists _; iexact H2
  isplitl [H3]; · iexists _; iexact H3
  isplitl [H4]; · iexists _; iexact H4
  isplitl [H5]; · iexists _; iexact H5
  isplitl [H6]; · iexists _; iexact H6
  iexists _; iexact H7

set_option maxHeartbeats 8000000 in
/-- `rt_set_prop` adding the property `n` as slot `ns.length` (`+0xe0`, the new shape `t` in `s0`,
the slots in `a0` and the slot in `a5`): store it, switch to `t`, fill the inline cache if the
slot is below `4`, and return. -/
theorem sp_tail {y : Nat → BitVec 64} {os : OS} {n cap : Nat} {p sh t d w : Addr}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hy : SP x y) (h12 : y 12 = x 12) (h9 : y 9 = p) (h21 : y 21 = sh) (h8 : y 8 = t)
    (h10 : y 10 = d) (h15 : y 15 = BitVec.ofNat 64 ns.length)
    (hal : (x 11).toNat % 8 = 0) (hp : p.toNat % 16 = 0)
    (hc : vs.length = ns.length ∧ ns.length < cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ textCode -∗ □ valOk (x 12) -∗ □ shapeAt sh ns -∗ □ shapeAt t (n :: ns) -∗
      □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 w -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell (x 11) n -∗ spM x -∗ shapesInv -∗ spW os -∗ spKo x f Φ p n os -∗
      WP (AExpr.run ⟨&rt_set_prop+0xe0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #Hx #Hsa #Hst #Hvs Hcap Hsh Hdp Hm HI HM HS HW K
  ihave %hns := shapeAt_nodup $$ Hst
  have hl4 : ns.length < 4096 := by
    have := nodup_len_le hns.1 hns.2; simp at this; omega
  ihave ⟨%par, %⟨ht0, htal, -⟩, -, -, -, -, #Ht12, -⟩ := (show shapeAt t (n :: ns) ⊢ iprop(∃ par : Addr,
      ⌜t ≠ 0 ∧ t.toNat % 8 = 0 ∧ n ∉ ns⌝ ∗ (G.γs ↪◯MAP[t]{.discard} (n :: ns)) ∗ propName n ∗
      ptsN t .discard rwPerm 8 par ∗ ptsN (t + 8#64) .discard rwPerm 4 (BitVec.ofNat 32 n) ∗
      ptsN (t + 12#64) .discard rwPerm 4 (BitVec.ofNat 32 (ns.length + 1)) ∗ shapeAt par ns) from .rfl) $$ Hst
  have htal12 := al12 htal
  subst h8
  have hp8 : (p + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  unfold mblock
  icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
  have hd16 : d.toNat % 16 = 0 := hmb.1
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy2 : y 2 = x 2 - 64 := hy.2.1
  have hy19 : y 19 = x 11 := hy.2.2
  have hlen := hmb.2.2.2
  simp only [List.length_append, wordsBytes_length] at hlen
  have hr8 : 8 ≤ rest.length := by omega
  ihave ⟨⟨%w', He⟩, Hbc⟩ := obj_push vs rest d hr8 $$ Hb
  rw [hc.1]
  sl_step Hc
  sl_step Hc
  rw [h15, se_x8 _ (by omega)]
  sl_step Hc
  sl_step Hc with Ht12
  rw [se_sext _ (by omega)]
  sl_step Hc with He
  sl_step Hc with Hsh
  sl_step Hc
  sl_step Hc
  ihave Hb := Hbc $$ He
  have hob : vs.length + 1 = ns.length + 1 ∧ ns.length + 1 ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192 := by omega
  sl_cases hb
  · sl_regs z hz
    rw [h12]
    iapply sp_ret hx0 hgp hsp hstk (y := z) (SP.step hy (by subst hz; clobbers))
      (by subst hz; sl_simp; exact h12) $$ Hc HM
    iapply K $$ [Hcap Hsh Hdp Hbh Hbp Hb] HI HS HW
    iapply objO_close (rest := rest.drop 8) (vs := vs ++ [x 12]) (ns := n :: ns)
      ⟨by simp; omega, by simp; omega, hc.2.2⟩ $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hst
    · unfold mblock
      isplitr
      · ipureintro
        refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
        simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_cons,
          List.length_nil]; omega
      isplitl [Hbh]; · iexact Hbh
      isplitl [Hbp]; · iexact Hbp
      iexact Hb
    · iapply BigSepL.bigSepL_snoc.2
      isplitl; · iexact Hvs
      iexact Hx
  · have h4 : ns.length < 4 := by
      revert hb; simp; omega
    unfold icCell
    icases HI with ⟨%w0, %w1, %w3, Hi0, Hi1, Hi2, Hi3, -⟩
    have hal20 : (x 11 + 20#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
    have hal8 : (x 11 + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
    icases HM with ⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩
    sl_step Hc with Hi0
    sl_step Hc with Hi1
    sl_step Hc with H5
    sl_step Hc with H6
    sl_step Hc with H4
    sl_step Hc with H2
    sl_step Hc with Hi3
    rw [h15, se_sw]
    sl_step Hc
    sl_regs z hz
    rw [h12]
    iapply sp_ret38 hx0 hgp hsp hstk (y := z) (SP.step hy (by subst hz; clobbers))
      (by subst hz; sl_simp; exact h12) (by subst hz; sl_simp) (by subst hz; sl_simp)
      (by subst hz; sl_simp) (by subst hz; sl_simp) $$ Hc [Hl H0 H1 H2 H3 H4 H5 H6 H7]
    · iapply spM_intro $$ Hl H0 H1 H2 H3 H4 H5 H6 H7
    iapply K $$ [Hcap Hsh Hdp Hbh Hbp Hb] [Hi0 Hi1 Hi2 Hi3] HS HW
    · iapply objO_close (rest := rest.drop 8) (vs := vs ++ [x 12]) (ns := n :: ns)
        ⟨by simp; omega, by simp; omega, hc.2.2⟩ $$ Hcap Hsh Hdp [Hbh Hbp Hb] Hst
      · unfold mblock
        isplitr
        · ipureintro
          refine ⟨hmb.1, hmb.2.1, hmb.2.2.1, ?_⟩
          simp only [List.length_append, wordsBytes_length, List.length_drop, List.length_cons,
            List.length_nil]; omega
        isplitl [Hbh]; · iexact Hbh
        isplitl [Hbp]; · iexact Hbp
        iexact Hb
      · iapply BigSepL.bigSepL_snoc.2
        isplitl; · iexact Hvs
        iexact Hx
    · iapply ic_close $$ Hi0 Hi1 Hi2 Hi3 []
      unfold icOk; iright; iexists ns; rw [h21]; isplit
      · iexact Hsa
      · iright; isplit
        · ipureintro; refine ⟨ht0, by simp; omega, h4⟩
        · iexact Hst

set_option maxHeartbeats 16000000 in
/-- `rt_set_prop` adding the property `n` (`+0xd0`, the new shape `t` in `s0`): grow the slots
(doubling `cap`) if they are full, then store it (`sp_tail`). -/
theorem sp_add {y : Nat → BitVec 64} {os : OS} {n cap : Nat} {p sh t d w : Addr}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hy : SP x y) (h12 : y 12 = x 12) (h9 : y 9 = p) (h21 : y 21 = sh) (h8 : y 8 = t)
    (hal : (x 11).toNat % 8 = 0) (hp : p.toNat % 16 = 0)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 12) -∗ □ shapeAt sh ns -∗ □ shapeAt t (n :: ns) -∗
      □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 w -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell (x 11) n -∗ spM x -∗ shapesInv -∗ spW os -∗ spKo x f Φ p n os -∗ Φ 1 -∗
      WP (AExpr.run ⟨&rt_set_prop+0xd0#64, y, f⟩) {{ Φ }} := by
  iintro #HC #Hx #Hsa #Hst #Hvs Hcap Hsh Hdp Hm HI HM HS ⟨Hos, HSt, He, HA⟩ K HΦ
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, #HR, -⟩ := rtCtx_open $$ HC
  ihave %hns := shapeAt_nodup $$ Hst
  have hl4 : ns.length < 4096 := by
    have := nodup_len_le hns.1 hns.2; simp at this; omega
  ihave #Hn12 := shapeAt_nprops rfl $$ Hsa
  ihave %hsal := shapeAt_al $$ Hsa
  have hsal12 := al12 hsal
  have hp4 : (p + 4#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hp16 : (p + 16#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  have hy2 : y 2 = x 2 - 64 := hy.2.1
  sl_step Hc with Hn12
  rw [se_sext _ (by omega)]
  sl_step Hc with Hcap
  rw [se_sext _ (by omega)]
  sl_step Hc with Hdp
  sl_step Hc
  sl_cases hb
  · have hcl : ns.length = cap := by revert hb; simp; omega
    icases HM with ⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hcap
    sl_step Hc
    sl_step Hc
    sl_cases hb2
    · exfalso; rw [sp_dbl (by omega), sp_zext (by omega)] at hb2
      have := congrArg BitVec.toNat hb2; simp at this; omega
    icases H1 with ⟨%w1, H1⟩
    sl_step Hc with H1
    sl_step Hc
    ihave ⟨Hl, Hs⟩ := (slots_split (a := x 2 - 1424) (b := x 2 - 144) 160 10 (by bv_omega)).1 $$ Hl
    sl_regs z hz
    rw [sp_dbl (by omega), sp_zext (by omega), shl3] at hz
    rw [sp_dbl (by omega), se_sw]
    have hyz : Clobbers y z (1 :: 8 :: 9 :: 18 :: 21 :: callerSaved) := by subst hz; clobbers
    have hz11 : z 11 = BitVec.ofNat 64 (8 * (2 * cap)) := by subst hz; sl_simp
    have hz2 : z 2 = x 2 - 64 := by subst hz; sl_simp; exact hy2
    unfold mblock
    icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
    have hlen := hmb.2.2.2
    iapply realloc_spec z f os (by subst hz; sl_simp; try exact hy0) (by subst hz; sl_simp; try exact hy3)
      (by rw [hz2]; bv_omega) (wordsBytes vs ++ rest) Φ $$ Hc Hos He HA [Hs] [Hbh Hbp Hb]
    · rw [hz2, show x 2 - 64 - 80 = x 2 - 144 by bv_omega]; iexact Hs
    · iright; subst hz; sl_simp; unfold mblock; rw [hlen]; iframe
      ipureintro; exact ⟨hmb.1, hmb.2.1, hmb.2.2.1, rfl⟩
    iintro %z' %hcr Hm HA Hs Hos He
    sl_ret hz
    have hyz' : Clobbers y z' (1 :: 8 :: 9 :: 18 :: 21 :: callerSaved) := hyz.trans (hcr.mono (by
      intro j hj; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega))
    have hz'2 : z' 2 = x 2 - 64 := (hcr 2 (by decide)).trans hz2
    have hz'0 : z' 0 = 0 := (hyz' 0 (by decide)).trans hy0
    have hz'3 : z' 3 = gpAddr := (hyz' 3 (by decide)).trans hy3
    sl_step Hc with H1
    sl_step Hc
    ihave Hl := (slots_split (a := x 2 - 1424) (b := x 2 - 144) 160 10 (by bv_omega)).2 $$ [Hl Hs]
    · iframe Hl; rw [hz2, show x 2 - 64 - 80 = x 2 - 144 by bv_omega]; iexact Hs
    sl_cases hb3
    · sl_step Hc
      ihave ⟨-, Hl⟩ := (slots_split (a := x 2 - 1424) (b := x 2 - 208) 152 18 (by bv_omega)).1 $$ Hl
      iapply oom_part (Φ := Φ) (by sl_simp; try exact hz'0) (by sl_simp; exact hz'3)
        (by sl_simp; rw [hz'2]; bv_omega) hpm $$ Hc HR [Hl] Hos HSt HΦ
      sl_simp; rw [hz'2, show x 2 - 64 - 144 = x 2 - 208 by bv_omega]; iexact Hl
    icases Hm with (⟨(%hm | %hm), -⟩ | Hm)
    · exact absurd hm hb3
    · exfalso; have hm := hm.2; rw [hz11, BitVec.toNat_ofNat, hlen] at hm; omega
    rw [hz11] at *
    simp only [BitVec.toNat_ofNat] at *
    have e8 : 8 * (2 * cap) % 2 ^ 64 = 8 * (2 * cap) := by omega
    rw [e8, List.append_assoc]
    have hz'9 : z' 9 = p := by rw [hcr 9 (by decide)]; subst hz; sl_simp; exact h9
    have hz'21 : z' 21 = sh := by rw [hcr 21 (by decide)]; subst hz; sl_simp; exact h21
    sl_step Hc with Hn12
    rw [se_sext _ (by omega)]
    sl_step Hc with Hdp
    sl_step Hc
    sl_regs u hu
    iapply sp_tail hx0 hgp hsp hstk (y := u) (cap := 2 * cap) (SP.step (SP.step hy hyz') (by subst hu; clobbers))
      (by subst hu; sl_simp; first | exact h12 | (subst hz; sl_simp; exact h12))
      (by subst hu; sl_simp; rw [hcr 9 (by decide)]; subst hz; sl_simp; exact h9)
      (by subst hu; sl_simp; rw [hcr 21 (by decide)]; subst hz; sl_simp; exact h21)
      (by subst hu; sl_simp; rw [hcr 8 (by decide)]; subst hz; sl_simp; exact h8)
      (by subst hu; sl_simp) (by subst hu; sl_simp) hal hp ⟨hc.1, by omega, by omega, by omega⟩
      $$ Hc Hx Hsa Hst Hvs Hcap Hsh Hdp Hm HI [Hl H0 H1 H2 H3 H4 H5 H6 H7] HS [Hos HSt He HA] K
    · iapply spM_intro $$ Hl H0 [H1] H2 H3 H4 H5 H6 H7
      iexists _; iexact H1
    · isplitl [Hos]; · iexact Hos
      isplitl [HSt]; · iexact HSt
      isplitl [He]; · iexact He
      iexact HA
  · sl_regs u hu
    iapply sp_tail hx0 hgp hsp hstk (y := u) (SP.step hy (by subst hu; clobbers))
      (by subst hu; sl_simp; exact h12) (by subst hu; sl_simp; exact h9) (by subst hu; sl_simp; exact h21)
      (by subst hu; sl_simp; exact h8) (by subst hu; sl_simp) (by subst hu; sl_simp) hal hp
      ⟨hc.1, by revert hb; simp; omega, hc.2.2⟩
      $$ Hc Hx Hsa Hst Hvs Hcap Hsh Hdp Hm HI HM HS [Hos HSt He HA] K
    isplitl [Hos]; · iexact Hos
    isplitl [HSt]; · iexact HSt
    isplitl [He]; · iexact He
    iexact HA

set_option maxHeartbeats 16000000 in
/-- `rt_set_prop` with no transition for `n` out of `sh` (`+0x1c8`, `n` in `s2`): allocate the
new shape and link it as the first child of `sh`, then add the property (`sp_add`). -/
theorem sp_new {y : Nat → BitVec 64} {os : OS} {n cap : Nat} {p sh d w : Addr}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hy : SP x y) (h12 : y 12 = x 12) (h9 : y 9 = p) (h21 : y 21 = sh) (h18 : y 18 = BitVec.ofNat 64 n)
    (hnn : n ∉ ns) (hal : (x 11).toNat % 8 = 0) (hp : p.toNat % 16 = 0)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 12) -∗ □ shapeAt sh ns -∗ □ propName n -∗
      □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 w -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell (x 11) n -∗ spM x -∗ shapesInv -∗ spW os -∗ spKo x f Φ p n os -∗ Φ 1 -∗
      WP (AExpr.run ⟨&rt_set_prop+0x1c8#64, y, f⟩) {{ Φ }} := by
  iintro #HC #Hx #Hsa #Hpn #Hvs Hcap Hsh Hdp Hm HI ⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩ HS
    ⟨Hos, HSt, He, HA⟩ K HΦ
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, -, #HR, -⟩ := rtCtx_open $$ HC
  ihave %hn4 := propName_lt $$ Hpn
  ihave %hns := shapeAt_nodup $$ Hsa
  have hl4 : ns.length ≤ 4096 := nodup_len_le hns.1 hns.2
  ihave #Hn12 := shapeAt_nprops rfl $$ Hsa
  ihave %hsal := shapeAt_al $$ Hsa
  have hsal12 := al12 hsal
  have hs16 : (sh + 16#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy3 : y 3 = gpAddr := (hy.1 3 (by decide)).trans hgp
  have hy2 : y 2 = x 2 - 64 := hy.2.1
  icases H1 with ⟨%w1, H1⟩
  sl_step Hc
  sl_step Hc with H1
  sl_step Hc
  ihave ⟨Hl, Hs⟩ := (slots_split (a := x 2 - 1424) (b := x 2 - 112) 164 6 (by bv_omega)).1 $$ Hl
  sl_regs z hz
  have hz2 : z 2 = x 2 - 64 := by subst hz; sl_simp; exact hy2
  iapply malloc_spec z f os (by subst hz; sl_simp; try exact hy0) (by subst hz; sl_simp; try exact hy3)
    (by rw [hz2]; bv_omega) $$ Hc Hos He HA [Hs]
  · rw [hz2, show x 2 - 64 - 48 = x 2 - 112 by bv_omega]; iexact Hs
  iintro %z' %hcr Hm2 HA Hs Hos He
  have hz10 : z 10 = 32#64 := by subst hz; sl_simp
  rw [hz10, show (32#64 : BitVec 64).toNat = 32 from rfl]
  have hyz' : Clobbers y z' (1 :: 8 :: 9 :: 18 :: 21 :: callerSaved) := ((show Clobbers y z
      [1, 10] by subst hz; clobbers).mono (by
      intro j hj; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)).trans (hcr.mono (by
      intro j hj; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega))
  have hz'2 : z' 2 = x 2 - 64 := (hcr 2 (by decide)).trans hz2
  have hz'0 : z' 0 = 0 := (hyz' 0 (by decide)).trans hy0
  have hz'3 : z' 3 = gpAddr := (hyz' 3 (by decide)).trans hy3
  have hz'9 : z' 9 = p := by rw [hcr 9 (by decide)]; subst hz; sl_simp; exact h9
  have hz'21 : z' 21 = sh := by rw [hcr 21 (by decide)]; subst hz; sl_simp; exact h21
  have hz'18 : z' 18 = BitVec.ofNat 64 n := by rw [hcr 18 (by decide)]; subst hz; sl_simp; exact h18
  have hz'12 : z 12 = x 12 := by subst hz; sl_simp; exact h12
  sl_ret hz
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc
  ihave Hl := (slots_split (a := x 2 - 1424) (b := x 2 - 112) 164 6 (by bv_omega)).2 $$ [Hl Hs]
  · iframe Hl; rw [hz2, show x 2 - 64 - 48 = x 2 - 112 by bv_omega]; iexact Hs
  sl_cases hb
  · ihave ⟨-, Hl⟩ := (slots_split (a := x 2 - 1424) (b := x 2 - 192) 154 16 (by bv_omega)).1 $$ Hl
    iapply sp_oom (Φ := Φ) (by sl_simp; try exact hz'0) (by sl_simp; exact hz'3)
      (by sl_simp; rw [hz'2]; bv_omega) hpm $$ Hc HR [Hl] Hos HSt HΦ
    sl_simp; rw [hz'2, show x 2 - 64 - 128 = x 2 - 192 by bv_omega]; iexact Hl
  icases Hm2 with (%hm | Hm2)
  · exact absurd hm hb
  ihave Hm2 := mblock_eq.1 $$ Hm2
  icases Hm2 with ⟨%hmb, -, -, Hm2⟩
  ihave ⟨Ht0, Ht8, Ht16, Ht24⟩ := shape_blk $$ Hm2
  have ht : z' 10 ≠ 0 ∧ (z' 10).toNat % 8 = 0 := ⟨hb, by omega⟩
  have ht8 : (z' 10 + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have ht16 : (z' 10 + 16#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have ht24 : (z' 10 + 24#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  ihave ⟨%k, Hk, Hadd⟩ := shapes_add hnn ht $$ Hsa Hpn HS
  sl_step Hc with Hn12
  rw [se_sext _ (by omega)]
  sl_step Hc with Ht16
  sl_step Hc with Hk
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Ht0
  sl_step Hc with Ht8
  sl_step Hc with Ht24
  sl_step Hc with Hk
  sl_step Hc
  rw [hz'18, hz'21, sp_pack, se_sw, sp_lo, sp_inc _ (by omega)]
  ihave ⟨H8a, H8b⟩ := (spec_join _ _ _).2 $$ Ht8
  ihave H8b := ptsN_mv (b := z' 10 + 12#64) (by bv_omega) $$ H8b
  imod Hadd $$ Hk Ht0 H8a H8b Ht16 Ht24 with ⟨HS, #Hst⟩
  sl_regs u hu
  iapply sp_add hx0 hgp hsp hstk (y := u) (t := z' 10) (SP.step (SP.step hy hyz') (by subst hu; clobbers))
    (by subst hu; sl_simp; exact h12) (by subst hu; sl_simp; exact hz'9) (by subst hu; sl_simp; exact hz'21)
    (by subst hu; sl_simp) hal hp hc
    $$ HC Hx Hsa Hst Hvs Hcap Hsh Hdp Hm HI [Hl H0 H1 H2 H3 H4 H5 H6 H7] HS [Hos HSt He HA] K HΦ
  · iapply spM_intro $$ Hl H0 [H1] H2 H3 H4 H5 H6 H7
    iexists _; iexact H1
  isplitl [Hos]; · iexact Hos
  isplitl [HSt]; · iexact HSt
  isplitl [He]; · iexact He
  iexact HA

set_option maxHeartbeats 16000000 in
/-- The inline-cache miss of `rt_set_prop` (`+0x94`): look `n` up in the shape, then among its
transitions, and else add a new one. -/
theorem sp_slow {y : Nat → BitVec 64} {os : OS} {n cap : Nat} {p sh d : Addr}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hy : SP x y) (h12 : y 12 = x 12) (h9 : y 9 = p) (h11 : y 11 = x 11) (h21 : y 21 = sh)
    (hal : (x 11).toNat % 8 = 0) (hp : p.toNat % 16 = 0)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 12) -∗ □ shapeAt sh ns -∗ □ propName n -∗
      □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell (x 11) n -∗ spM x -∗ shapesInv -∗ spW os -∗ spKo x f Φ p n os -∗ Φ 1 -∗
      WP (AExpr.run ⟨&rt_set_prop+0x94#64, y, f⟩) {{ Φ }} := by
  iintro #HC #Hx #Hsa #Hpn #Hvs Hcap Hsh Hdp Hm HI HM HS HW K HΦ
  ihave #Hc := rtCtx_text $$ HC
  ihave %hn4 := propName_lt $$ Hpn
  ihave %hns := shapeAt_nodup $$ Hsa
  ihave %hsal := shapeAt_al $$ Hsa
  have hs16 : (sh + 16#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hal16 : (x 11 + 16#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  unfold icCell
  icases HI with ⟨%w0, %w1, %w3, Hi0, Hi1, Hi2, Hi3, Hok⟩
  sl_step Hc with Hi2
  rw [se_sext _ (by omega)]
  sl_step Hc
  sl_step Hc
  sl_regs w hw
  have hyw : Clobbers y w [8, 13, 14, 15, 18] := by subst hw; clobbers
  have hL : ∀ {a b : Nat → BitVec 64}, Clobbers a b [8, 13, 14, 15, 18] →
      Clobbers a b (1 :: 8 :: 9 :: 18 :: 21 :: callerSaved) := fun h => h.mono (by
    intro j hj; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  have hL3 : ∀ {a b : Nat → BitVec 64}, Clobbers a b [13, 14, 15] → Clobbers a b [8, 13, 14, 15, 18] :=
    fun h => h.mono (by intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
  have hw15 : w 15 = sh := by subst hw; sl_simp; exact h21
  iapply sp_slot_loop hn4 ns w (by omega) ((hyw 0 (by decide)).trans hy0) (by subst hw; sl_simp)
    $$ Hc [] [HC Hx Hsa Hpn Hvs Hcap Hsh Hdp Hm Hi0 Hi1 Hi2 Hi3 Hok HM HS HW K HΦ]
  · rw [hw15]; iexact Hsa
  isplit
  · iintro %y' %⟨hc', hnn⟩
    have hyy : Clobbers y y' [8, 13, 14, 15, 18] := hyw.trans (hL3 hc')
    ihave ⟨%k, %m, Hk, #Hch, Hcl⟩ := shapes_kids $$ Hsa HS
    have hy'21 : y' 21 = sh := (hyy 21 (by decide)).trans h21
    have hy'9 : y' 9 = p := (hyy 9 (by decide)).trans h9
    have hy'12 : y' 12 = x 12 := (hyy 12 (by decide)).trans h12
    have hy'18 : y' 18 = BitVec.ofNat 64 n := by rw [hc' 18 (by decide)]; subst hw; sl_simp
    have hy'0 : y' 0 = 0 := (hyy 0 (by decide)).trans hy0
    sl_step Hc with Hk
    ihave HS := Hcl $$ Hk
    ihave HI := ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok
    sl_step Hc
    sl_cases hb
    · sl_regs v hv
      have hyv : Clobbers y v [8, 13, 14, 15, 18] := hyy.trans (by subst hv; clobbers)
      have hv8 : v 8 = k := by subst hv; sl_simp
      iapply sp_kloop hn4 m v (by rw [hv8]; exact hb) ((hyv 0 (by decide)).trans hy0)
        (by subst hv; sl_simp; exact hy'18) $$ Hc [] [HC Hx Hsa Hpn Hvs Hcap Hsh Hdp Hm HI HM HS HW K HΦ]
      · rw [hv8]; iexact Hch
      isplit
      · iintro %u %hu #Hst
        have hyu : Clobbers y u [8, 13, 14, 15, 18] := hyv.trans (hu.mono (by
          intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega))
        iapply sp_add hx0 hgp hsp hstk (y := u) (t := u 8) (SP.step hy (hL hyu))
          ((hyu 12 (by decide)).trans h12) ((hyu 9 (by decide)).trans h9) ((hyu 21 (by decide)).trans h21)
          rfl hal hp hc $$ HC Hx Hsa Hst Hvs Hcap Hsh Hdp Hm HI HM HS HW K HΦ
      · iintro %u %hu
        have hyu : Clobbers y u [8, 13, 14, 15, 18] := hyv.trans (hu.mono (by
          intro j hj; simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega))
        iapply sp_new hx0 hgp hsp hstk (y := u) (SP.step hy (hL hyu))
          ((hyu 12 (by decide)).trans h12) ((hyu 9 (by decide)).trans h9) ((hyu 21 (by decide)).trans h21)
          (by rw [hu 18 (by decide)]; subst hv; sl_simp; exact hy'18) hnn hal hp hc
          $$ HC Hx Hsa Hpn Hvs Hcap Hsh Hdp Hm HI HM HS HW K HΦ
    · sl_step Hc
      sl_regs u hu
      have hyu : Clobbers y u [8, 13, 14, 15, 18] := hyy.trans (by subst hu; clobbers)
      iapply sp_new hx0 hgp hsp hstk (y := u) (SP.step hy (hL hyu))
        ((hyu 12 (by decide)).trans h12) ((hyu 9 (by decide)).trans h9) ((hyu 21 (by decide)).trans h21)
        (by subst hu; sl_simp; exact hy'18) hnn hal hp hc
        $$ HC Hx Hsa Hpn Hvs Hcap Hsh Hdp Hm HI HM HS HW K HΦ
  · iintro %y' %m %⟨hc', hm, h14, h15⟩
    have hyy : Clobbers y y' [8, 13, 14, 15, 18] := hyw.trans (hL3 hc')
    iapply sp_found hx0 hgp hsp hstk (y := y') (SP.step hy (hL hyy))
      ((hyy 12 (by decide)).trans h12) ((hyy 9 (by decide)).trans h9) ((hyy 21 (by decide)).trans h21)
      h14 h15 hm hal hp hc $$ Hc Hx Hsa Hvs Hcap Hsh Hdp Hm Hi0 Hi1 Hi2 Hi3 HM HS HW K

set_option maxHeartbeats 8000000 in
/-- `rt_set_prop` on an object (`+0x7c`): save the remaining registers and check the inline cache. -/
theorem sp_obj {y : Nat → BitVec 64} {os : OS} {n cap : Nat} {p sh d : Addr}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hy : SP x y) (h12 : y 12 = x 12) (h9 : y 9 = p) (h11 : y 11 = x 11) (h8 : y 8 = x 8)
    (h18 : y 18 = x 18) (h21 : y 21 = x 21)
    (hal : (x 11).toNat % 8 = 0) (hp : p.toNat % 16 = 0)
    (hc : vs.length = ns.length ∧ ns.length ≤ cap ∧ 4 ≤ cap ∧ cap ≤ 8192) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 12) -∗ □ shapeAt sh ns -∗ □ propName n -∗
      □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell (x 11) n -∗ slots (x 2 - 1424) 170 -∗ word8 (x 2 - 64) -∗ word8 (x 2 - 56) -∗
      word8 (x 2 - 48) -∗ sv (x 2 - 40) (x 19) -∗ word8 (x 2 - 32) -∗ sv (x 2 - 24) (x 9) -∗
      word8 (x 2 - 16) -∗ sv (x 2 - 8) (x 1) -∗
      shapesInv -∗ spW os -∗ spKo x f Φ p n os -∗ Φ 1 -∗
      WP (AExpr.run ⟨&rt_set_prop+0x7c#64, y, f⟩) {{ Φ }} := by
  iintro #HC #Hx #Hsa #Hpn #Hvs Hcap Hsh Hdp Hm HI Hl H0 H1 ⟨%w2, H2⟩ H3 ⟨%w4, H4⟩ H5 ⟨%w6, H6⟩ H7
    HS HW K HΦ
  ihave #Hc := rtCtx_text $$ HC
  unfold icCell
  icases HI with ⟨%w0, %w1, %w3, Hi0, Hi1, Hi2, Hi3, #Hok⟩
  have hy0 : y 0 = 0 := (hy.1 0 (by decide)).trans hx0
  have hy2 : y 2 = x 2 - 64 := hy.2.1
  have hp8 : (p + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  sl_step Hc with H2
  sl_step Hc with Hi0
  sl_step Hc with Hsh
  sl_step Hc with H6
  sl_step Hc with H4
  sl_step Hc
  ihave HM : spM x $$ [Hl H0 H1 H2 H3 H4 H5 H6 H7]
  · iapply spM_intro $$ Hl H0 H1 [H2] H3 [H4] H5 [H6] H7
    · rw [← h21]; iexact H2
    · rw [← h18]; iexact H4
    · rw [← h8]; iexact H6
  sl_cases hb
  · subst w0
    sl_regs z hz
    iapply sp_fast hx0 hgp hsp hstk (y := z) (SP.step hy ((show Clobbers y z [15, 21] by subst hz; clobbers).mono (by
      intro j hj; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)))
      (by subst hz; sl_simp; exact h12) (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h11)
      (by subst hz; sl_simp) hal hp hc $$ Hc Hx Hsa Hvs Hok Hcap Hsh Hdp Hm Hi0 Hi1 Hi2 Hi3 HM HS HW K
  · sl_regs z hz
    ihave HI := ic_close $$ Hi0 Hi1 Hi2 Hi3 Hok
    iapply sp_slow hx0 hgp hsp hstk (y := z) (SP.step hy ((show Clobbers y z [15, 21] by subst hz; clobbers).mono (by
      intro j hj; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)))
      (by subst hz; sl_simp; exact h12) (by subst hz; sl_simp; exact h9) (by subst hz; sl_simp; exact h11)
      (by subst hz; sl_simp) hal hp hc $$ HC Hx Hsa Hpn Hvs Hcap Hsh Hdp Hm HI HM HS HW K HΦ

end sp2

set_option hygiene false in
/-- `Clobbers x z callerSaved` after `rt_set_prop`'s early returns. -/
macro "sp_rclob" : tactic => `(tactic| (
  intro j hj
  simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at hj
  simp only [updX]
  rcases (show j = 1 ∨ j = 2 ∨ j = 9 ∨ j = 19 ∨ (j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 9 ∧ j ≠ 19) by omega)
    with rfl | rfl | rfl | rfl | h
  · simp
  · simp <;> bv_omega
  · simp
  · simp
  · have : j ≠ 10 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15 := by omega
    simp [h, this]))

set_option maxHeartbeats 8000000 in
/-- `rt_set_prop(v, ic, w)` (`4000ac08`): set property `n` of `v` to `w` through the inline cache
`ic` (a no-op unless `v` is an object), returning `w`; throws on `null` and `undefined`. -/
theorem rt_set_prop_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {n : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1424 ≤ (x 2).toNat)
    (hal : (x 11).toNat % 8 = 0) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ □ valOk (x 12) -∗ □ propName n -∗ icCell (x 11) n -∗
      slots (x 2 - 1424) 178 -∗ rtWorld -∗ shapesInv -∗ □ Φ 1 -∗
      (∀ x', ⌜Clobbers x x' callerSaved ∧ x' 10 = x 12⌝ -∗ icCell (x 11) n -∗ slots (x 2 - 1424) 178 -∗
        rtWorld -∗ shapesInv -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_set_prop#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hv #Hx #Hpn HI Hs HW HS #HΦ K
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨Hl, H0, H1, H2, ⟨%w3, H3⟩, H4, H5, H6, ⟨%w7, H7⟩⟩ := sp_open x hsl $$ Hs
  sl_step Hc; sl_step Hc; sl_step Hc with H3; sl_step Hc with H7
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_cases ho
  · ihave Hv' := (show valOk (x 10) ⊢ iprop(⌜IsNum (x 10)⌝ ∨ ⌜IsSpecial (x 10)⌝ ∨
      ∃ k, ⌜x 10 >>> 48 = 0xFFFC#64⌝ ∗ objAt (x 10 &&& ptrMask) k) from .rfl) $$ Hv
    icases Hv' with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
    · exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide
    · exfalso; obtain ⟨h1, -⟩ := hs; bv_decide
    have t5 : x 10 <<< 16#6 >>> 16#6 = x 10 &&& ptrMask := by unfold ptrMask; bv_decide
    ihave ⟨%hp, #Hty, -⟩ := (show objAt (x 10 &&& ptrMask) k ⊢ iprop(⌜_⌝ ∗ tyIs _ k ∗
      objRo _ k) from .rfl) $$ Ho
    ihave %hpa := objAt_pure $$ Ho
    icases H5 with ⟨%w5, H5⟩
    cases k
    case obj =>
      ihave ⟨%os, Hos, HSt, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗
        stdStreams os ∗ errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
      ihave ⟨HH, Ht⟩ := heap_borrow (LS := []) $$ HH Hty
      simp only [objMem]
      ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
      ihave Hb := (show objBody (x 10 &&& ptrMask) Kind.obj ⊢ objBodyO (x 10 &&& ptrMask) from .rfl) $$ Hb
      unfold objBodyO objRaw
      icases Hb with ⟨%sh, %ns, %vs, ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hdp, Hm⟩, #Hsa, #Hvs⟩
      sl_step Hc; sl_step Hc with H5; sl_step Hc; rw [t5]; sl_step Hc with Ht
      sl_step Hc; sl_step Hc; sl_cases hb
      rotate_left
      · exfalso; simp at hb
      sl_regs w hw
      have hxw : Clobbers x w (1 :: 2 :: 8 :: 9 :: 18 :: 19 :: 21 :: callerSaved) :=
        (show Clobbers x w [2, 9, 13, 14, 15, 19] by subst hw; clobbers).mono (by
          intro j hj; simp only [callerSaved, List.mem_cons, List.not_mem_nil, _root_.or_false] at hj ⊢; omega)
      have hw2 : w 2 = x 2 - 64 := by subst hw; sl_simp; bv_omega
      have hw19 : w 19 = x 11 := by subst hw; sl_simp
      iapply sp_obj hx0 hgp hsp hsl (y := w) (os := os) ⟨hxw, hw2, hw19⟩ (by subst hw; sl_simp)
        (by subst hw; sl_simp) (by subst hw; sl_simp) (by subst hw; sl_simp) (by subst hw; sl_simp)
        (by subst hw; sl_simp) hal hpa.1 hc
        $$ HC Hx Hsa Hpn Hvs Hcap Hsh Hdp Hm HI Hl H0 H1 H2 H3 H4 H5 H6 H7 HS [Hos HSt He HA]
          [Ht Hcl Hbn Hd Hsd K] HΦ
      · isplitl [Hos]; · iexact Hos
        isplitl [HSt]; · iexact HSt
        isplitl [He]; · iexact He
        iexact HA
      iintro Hb HI HS ⟨Hos, HSt, He, HA⟩ %x' %hx' Hs
      ihave HH := Hcl $$ [Hb]
      · iapply (show objBodyO (x 10 &&& ptrMask) ⊢ objBody (x 10 &&& ptrMask) Kind.obj from .rfl) $$ Hb
      ihave HH := heap_return $$ HH Hty [Ht]
      · simp only [objMem]; iexact Ht
      ihave HW : rtWorld $$ [Hos HSt He HA HH Hbn Hd Hsd]
      · unfold rtWorld; iexists os; iframe
      iapply K $$ %x' %hx' HI Hs HW HS
    all_goals
      ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
      sl_step Hc; sl_step Hc with H5; sl_step Hc; rw [t5]; sl_step Hc with Ht
      sl_step Hc; sl_step Hc; sl_cases hb
      · exfalso; simp [Kind.code] at hb
      sl_step Hc with H7; sl_step Hc with H5; sl_step Hc with H3; sl_step Hc; sl_step Hc; sl_step Hc
      ihave HW := Hret $$ Ht
      sl_regs z hz
      iapply K $$ %z [] HI [Hl H0 H1 H2 H3 H4 H5 H6 H7] HW HS
      · ipureintro; exact ⟨by subst hz; sp_rclob, by subst hz; sl_simp⟩
      iapply sp_close x hsl
      iframe Hl H0 H1 H2
      isplitl [H3]; · iexists _; iexact H3
      iframe H4
      isplitl [H5]; · iexists _; iexact H5
      iframe H6
      iexists _; iexact H7
  · sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_cases hb
    · sl_regs y hy
      unfold icCell
      icases HI with ⟨%w0, %w1, %w3, -, -, Hi2, -, -⟩
      have hy2 : y 2 = x 2 - 64 := by subst hy; sl_simp; bv_omega
      have hy10 : y 10 = x 10 := by subst hy; sl_simp
      have hy19 : y 19 = x 11 := by subst hy; sl_simp
      iapply sp_err (y := y) (n := n) (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; exact hgp)
        (by rw [hy2]; bv_omega) (by rw [hy2]; bv_omega) (by rw [hy19]; exact hal) rfl
        $$ HC [Hv] Hpn [Hi2] [Hl] [H2] [H4] [H5] [H6] HW HΦ
      · rw [hy10]; iexact Hv
      · rw [hy19]; iexact Hi2
      · rw [hy2, show x 2 - 64 - 1360 = x 2 - 1424 by bv_omega]; iexact Hl
      · rw [hy2, show x 2 - 64 + 16#64 = x 2 - 48 by bv_omega]; iexact H2
      · rw [hy2, show x 2 - 64 + 32#64 = x 2 - 32 by bv_omega]; iexact H4
      · rw [hy2, show x 2 - 64 + 40#64 = x 2 - 24 by bv_omega]; iexact H5
      · rw [hy2, show x 2 - 64 + 48#64 = x 2 - 16 by bv_omega]; iexact H6
    · sl_step Hc with H7; sl_step Hc with H3; sl_step Hc; sl_step Hc; sl_step Hc
      sl_regs z hz
      iapply K $$ %z [] HI [Hl H0 H1 H2 H3 H4 H5 H6 H7] HW HS
      · ipureintro; exact ⟨by subst hz; sp_rclob, by subst hz; sl_simp⟩
      iapply sp_close x hsl
      iframe Hl H0 H1 H2
      isplitl [H3]; · iexists _; iexact H3
      iframe H4 H5 H6
      iexists _; iexact H7

end heap2

end JuicySteak.Sep
