import JuicySteak.Sep.GetElem
import JuicySteak.Sep.Object

/-! `rt_get_prop` (`4000aafc`): `v.name` through an inline cache. -/

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

theorem shapeAt_frag {s : Addr} {ns : List Nat} : shapeAt s ns ⊢ G.γs ↪◯MAP[s]{.discard} ns := by
  cases ns with
  | nil => simp only [shapeAt]; iintro ⟨-, H, -⟩; iexact H
  | cons m ns => simp only [shapeAt]; iintro ⟨%par, -, H, -⟩; iexact H

/-- A shape has one list of properties. -/
theorem shapeAt_agree {s : Addr} {ns ns' : List Nat} : ⊢ shapeAt s ns -∗ shapeAt s ns' -∗ ⌜ns = ns'⌝ := by
  iintro H1 H2
  ihave H1 := shapeAt_frag $$ H1
  ihave H2 := shapeAt_frag $$ H2
  iapply ghost_map_elem_agree G.γs s _ _ ns ns'; iframe

/-- A C string in memory is shorter than the user address space. -/
theorem wp_cstr_len {r : ARegs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {p : Perm} {s : List Byte} :
    ⊢ bytesQ a dq p (s ++ [0]) -∗ (⌜s.length < 2 ^ 38⌝ -∗ bytesQ a dq p (s ++ [0]) -∗
      WP (AExpr.run r) {{ Φ }}) -∗ WP (AExpr.run r) {{ Φ }} := by
  iintro Hb K
  by_cases hl : s.length < 2 ^ 38
  · iapply K $$ %hl Hb
  · have hi : 2 ^ 38 - a.toNat < (s ++ [0]).length := by simp; omega
    ihave ⟨-, Hc, -⟩ := (bytesQ_get _ _ a hi).1 $$ Hb
    iapply wp_cell_user $$ Hc
    iintro %hu -
    exfalso
    obtain ⟨hu, -⟩ := hu
    have ha := a.isLt
    simp only [Sys.userTop, BitVec.toNat_add, BitVec.toNat_ofNat] at hu
    rw [Nat.mod_eq_of_lt (a := 2 ^ 38 - a.toNat) (by omega), Nat.mod_eq_of_lt (by omega)] at hu
    omega

omit G in
/-- `geErrF` with a `%s` for a property name, which may be null. -/
theorem gpErr_fmt (a b : Addr) (args : List (BitVec 64)) (s : List Byte) (ss2 : List StrR) (l2 : Nat)
    {dq : DFrac} {pm : Perm} (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s)
    (hd : DirS (115#8 :: geErrPost) (b :: args) ss2 l2) :
    FmtS geErrF (a :: b :: args) (⟨a, dq, pm, s⟩ :: ss2)
      (geErrPre.length + (s.length + (geErrMid.length + (l2 + (geErrPost.length + 0))))) := by
  have hp : parseDir ((115 : Byte) :: geErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrT } := by rfl
  have hq : parseDir (115#8 :: geErrT) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrT } := by rfl
  have hp' : parseDir (115#8 :: geErrPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrPost } := by rfl
  unfold geErrF
  refine FmtS.lits geErrPre (by decide +kernel) ?_
  refine (show (⟨a, dq, pm, s⟩ :: ss2 : List StrR) = [⟨a, dq, pm, s⟩] ++ ss2
    from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hq, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  simp only [hp, Dir.hasArg, Dir.isInt, Dir.nargs]
  unfold geErrT
  refine FmtS.lits geErrMid (by decide +kernel) ?_
  rw [show ss2 = ss2 ++ [] by simp]
  refine FmtS.dir _ _ _ _ _ _ (by simpa using hd) ?_
  simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
  exact FmtS.lits geErrPost (by decide +kernel) (FmtS.nil _)

/-- The `%s` of a (possibly null) property name. -/
theorem gpName_str (b : Addr) (args : List (BitVec 64)) {pn : Perm} {t : List Byte} (hpn : pn.r = true) :
    cstrQ b .discard pn t ⊢ ∃ (ss2 : List StrR) (l2 : Nat),
      ⌜DirS (115#8 :: geErrPost) (b :: args) ss2 l2 ∧ l2 ≤ 6 + t.length⌝ ∗ strsAt ss2 := by
  have hp' : parseDir (115#8 :: geErrPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := geErrPost } := by rfl
  unfold cstrQ
  iintro ⟨%h0, H⟩
  by_cases hb : b = 0
  · iexists [], 6
    isplitl []
    · ipureintro
      refine ⟨?_, by omega⟩
      simp [DirS, hp', Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hb]
    · simp only [strsAt]; iempintro
  · iexists [⟨b, .discard, pn, t⟩], t.length
    isplitl []
    · ipureintro
      refine ⟨?_, by omega⟩
      simp [DirS, hp', Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpn]
      exact ⟨hb, fun _ => h0⟩
    · simp only [strsAt]; isplitl; · iexact H
      iempintro

section heap
variable [HG : HeapGS]

set_option maxHeartbeats 4000000 in
/-- The error tail of `rt_get_prop` (`+0xd0`, `null`/`undefined` receiver): never returns. -/
theorem gp_err {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {n : Nat} {w : BitVec 32}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1392 ≤ (x 2).toNat)
    (hal : (x 11).toNat % 8 = 0) (hw : w = BitVec.ofNat 32 n) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ □ propName n -∗ ptsN (x 11 + 16#64) (.own 1) rwPerm 4 w -∗
      slots (x 2 - 1392) 174 -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run ⟨&rt_get_prop+0xd0#64, x, f⟩) {{ Φ }} := by
  subst hw
  iintro #HC #Hv #Hpn Hn Hs HW HΦ
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HF, #HR, HI⟩ := rtCtx_open $$ HC
  ihave HM := roImg_str (pm := pm) 3324 _ geErr_img (by decide) $$ HI
  ihave ⟨%nm, %hn, #Hpa, #Hg⟩ := (show propName n ⊢ iprop(∃ a : Addr, ⌜n < 4096⌝ ∗
    ptsN (propNamesA + BitVec.ofNat 64 (8 * n)) .discard rwPerm 8 a ∗ gName a) from .rfl) $$ Hpn
  ihave ⟨%pn, %t, %hpn, #Ht⟩ := (show gName nm ⊢ iprop(∃ (pn : Perm) (s : List Byte), ⌜pn.r = true⌝ ∗
    cstrQ nm .discard pn s) from .rfl) $$ Hg
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 1392) (b := x 2 - 32) 170 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, H2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, H3⟩, -⟩ := slots_succ.1 $$ Hf
  have hal16 : (x 11 + 16#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply type_name_spec (by sl_simp; try exact hx0) $$ HC [Hv] HW
  · sl_simp; iexact Hv
  iintro %x' %hc #HT HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  have h2 : x' 2 = x 2 - 32 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
  have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; exact hgp
  sl_simp
  try simp only [BitVec.reduceAnd]
  ihave ⟨%s, %⟨ha, h37, hsl⟩, %h0s, HT⟩ := (show tyName pm (x' 10) ⊢ iprop(∃ s, ⌜x' 10 ≠ 0 ∧ 37 ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜0 ∉ s⌝ ∗ bytesQ (x' 10) .discard pm (s ++ [0])) from .rfl) $$ HT
  have hpa : 1073935264#64 + BitVec.setWidth 64 (BitVec.ofNat 32 n) <<< 3#6 =
      propNamesA + BitVec.ofNat 64 (8 * n) := by
    have e : BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e, shl3]
  sl_step Hc with H1
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hn
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hpa
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have hv0 : v 0 = 0 := by subst hv; sl_simp; try exact h0
  have hv3 : v 3 = gpAddr := by subst hv; sl_simp; exact h3
  have hv2 : v 2 = x 2 - 32 := by subst hv; sl_simp; exact h2
  have hv10 : v 10 = 1073806768#64 := by subst hv; sl_simp
  have hv11 : v 11 = x' 10 := by subst hv; sl_simp
  have hv12 : v 12 = nm := by subst hv; sl_simp
  ihave ⟨%h0t, Htb⟩ := (show cstrQ nm .discard pn t ⊢ iprop(⌜0 ∉ t⌝ ∗ bytesQ nm .discard pn (t ++ [0]))
    from .rfl) $$ Ht
  iapply wp_cstr_len $$ Htb
  iintro %htl -
  ihave ⟨%ss2, %l2, %⟨hd, hl2⟩, H2s⟩ := gpName_str nm [v 13, v 14, v 15, v 16, v 17] hpn $$ Ht
  iapply js_error_spec (x := v) (ss := ⟨v 11, .discard, pm, s⟩ :: ss2) (fs := geErrF)
    hv0 hv3 (by rw [hv2]; bv_omega) (by rw [hv2]; bv_omega) hpm hpm
    (by decide +kernel) (by decide +kernel)
    ⟨_, gpErr_fmt _ _ _ s ss2 l2 (by rw [hv11]; exact ha) hpm h0s (by rw [hv12]; exact hd), by
      simp only [geErrPre, geErrMid, geErrPost, sb]; simp; omega⟩
    $$ Hc HF HR [Hs] Hos HS [HM] [HT H2s] Hbn Hd HΦ
  · rw [hv2]; iapply slots_mv (by bv_omega) $$ Hs
  · rw [hv10]; iexact HM
  · simp only [strsAt]; rw [hv11]
    isplitl [HT]; · iexact HT
    iexact H2s

set_option maxHeartbeats 4000000 in
/-- The loop of the inlined `shape_slot(s, name)` of `rt_get_prop` (`+0x6c`), with `s` in `a4`: it
ends at `+0x28` (not found) or at `+0x90` with the slot in `a3` and `a4`. -/
theorem gp_slot_loop {f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} :
    ∀ (ns : List Nat) (x : Nat → BitVec 64), ns.length ≤ 8192 → x 0 = 0 →
    ⊢ □ rtCtx pm -∗ □ shapeAt (x 14) ns -∗
      ((∀ x', ⌜Clobbers x x' [12, 13, 14]⌝ -∗ WP (AExpr.run ⟨&rt_get_prop+0x28#64, x', f⟩) {{ Φ }}) ∧
       (∀ x' m, ⌜Clobbers x x' [12, 13, 14] ∧ m < ns.length ∧ x' 13 = BitVec.ofNat 64 m ∧
          x' 14 = BitVec.ofNat 64 m⌝ -∗
          WP (AExpr.run ⟨&rt_get_prop+0x90#64, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨&rt_get_prop+0x6c#64, x, f⟩) {{ Φ }} := by
  intro ns
  induction ns with
  | nil =>
    intro x _ hx0
    iintro #HC #Hs K
    ihave #Hc := rtCtx_text $$ HC
    simp only [shapeAt]
    icases Hs with ⟨%hr, -, #Hp, -⟩
    have hal : (x 14).toNat % 8 = 0 := by rw [hr]; decide
    sl_step Hc
    sl_step Hc with Hp
    sl_step Hc
    sl_cases hb
    · sl_regs y hy
      icases K with ⟨K, -⟩
      iapply K; ipureintro; subst hy; clobbers
    · exfalso; exact hb trivial
  | cons n ns ih =>
    intro x hl hx0
    iintro #HC #Hs K
    ihave #Hc := rtCtx_text $$ HC
    simp only [shapeAt]
    icases Hs with ⟨%par, %⟨hs0, hal, hn⟩, -, -, #Hpar, #Hname, #Hnp, #Hrest⟩
    ihave %hp0 := shapeAt_ne0 $$ Hrest
    have hal8 := al8 hal
    have hal12 := al12 hal
    sl_step Hc
    sl_step Hc with Hpar
    sl_step Hc
    sl_cases hb
    · exfalso; exact hp0 hb
    sl_step Hc with Hname
    sl_step Hc
    sl_cases hb2
    · sl_regs y hy
      have hy14 : y 14 = par := by subst hy; sl_simp
      have hcy : Clobbers x y [12, 13, 14] := by subst hy; clobbers
      iapply ih y (by simp at hl; omega) (by rw [← hx0]; exact hcy 0 (by decide)) $$ HC [] [K]
      · rw [hy14]; iexact Hrest
      isplit
      · icases K with ⟨K, -⟩
        iintro %x' %h; iapply K; ipureintro; exact hcy.trans h
      · icases K with ⟨-, K⟩
        iintro %x' %m %⟨h, hm, h13, h14⟩; iapply K; ipureintro
        exact ⟨hcy.trans h, by simp; omega, h13, h14⟩
    · sl_step Hc with Hnp
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_cases hb3
      · exfalso; simp at hl; rw [addiw_dec (by omega)] at hb3; revert hb3; simp [BitVec.slt, BitVec.toInt]; omega
      · sl_regs y hy
        icases K with ⟨-, K⟩
        iapply K $$ %y %ns.length
        ipureintro
        refine ⟨by subst hy; clobbers, by simp, ?_, ?_⟩ <;>
          (subst hy; sl_simp; simp at hl; exact addiw_dec (by omega))

instance {n sh nx sl} : Persistent (icOk n sh nx sl) := by unfold icOk; infer_instance

set_option maxHeartbeats 4000000 in
/-- The slow path of `rt_get_prop` (`+0x64`, `a5` the object, `a6` its shape): look the property
up in the shape, and on success fill the inline cache. -/
theorem gp_slow {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {n cap : Nat} {p sh d w0 w1 : Addr}
    {w3 : BitVec 32} {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hx0 : x 0 = 0) (h15 : x 15 = p) (h16 : x 16 = sh) (hal : (x 11).toNat % 8 = 0)
    (hp : p.toNat % 16 = 0) (hvs : vs.length = ns.length) (hns : ns.length ≤ 8192) :
    ⊢ □ rtCtx pm -∗ □ shapeAt sh ns -∗ □ ([∗list] v ∈ vs, valOk v) -∗ □ icOk n w0 w1 w3 -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      ptsN (x 11) (.own 1) rwPerm 8 w0 -∗ ptsN (x 11 + 8#64) (.own 1) rwPerm 8 w1 -∗
      ptsN (x 11 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) -∗ ptsN (x 11 + 20#64) (.own 1) rwPerm 4 w3 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ valOk (x' 10) -∗ ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗
        mblock d (8 * cap) (wordsBytes vs ++ rest) -∗ icCell (x 11) n -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_get_prop+0x64#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hsa #Hvs #Hok Hdp Hm Hi0 Hi1 Hi2 Hi3 K
  ihave #Hc := rtCtx_text $$ HC
  have hal16 : (x 11 + 16#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hal20 : (x 11 + 20#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hal8 : (x 11 + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hp16 : (p + 16#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  sl_step Hc with Hi2
  sl_step Hc
  sl_regs w hw
  have hw0 : w 0 = 0 := by subst hw; sl_simp; try exact hx0
  have hw14 : w 14 = sh := by subst hw; sl_simp; exact h16
  have hxw : Clobbers x w callerSaved := by subst hw; unfold callerSaved; clobbers
  iapply gp_slot_loop ns w (by omega) hw0 $$ HC [] [Hdp Hm Hi0 Hi1 Hi2 Hi3 K]
  · rw [hw14]; iexact Hsa
  isplit
  · iintro %x' %hcl
    have hx'0 : x' 0 = 0 := (hcl 0 (by decide)).trans hw0
    iterate 4 sl_step Hc
    sl_regs y hy
    have hcz : Clobbers x y callerSaved :=
      hxw.trans ((hcl.mono (by intro j hj; simp [callerSaved] at hj ⊢; omega)).trans
        (by subst hy; unfold callerSaved; clobbers))
    have h1 : x' 1 = x 1 := (hcl 1 (by decide)).trans (hxw 1 (by decide))
    have h11 : x' 11 = x 11 := (hcl 11 (by decide)).trans (by subst hw; sl_simp)
    rw [h1]
    iapply K $$ %y %hcz [] Hdp Hm [Hi0 Hi1 Hi2 Hi3]
    · subst hy; sl_simp; try simp only [hx'0]
      unfold valOk
      iright; ileft; ipureintro; unfold IsSpecial ptrMask; constructor <;> decide
    · unfold icCell; iexists w0, w1, w3; iframe; iexact Hok
  · iintro %x' %m %⟨hcl, hm, h13, h14⟩
    have hxx : Clobbers x x' callerSaved :=
      hxw.trans (hcl.mono (by intro j hj; simp [callerSaved] at hj ⊢; omega))
    have hx15 : x' 15 = p := (hcl 15 (by decide)).trans (by subst hw; sl_simp; exact h15)
    have hx16 : x' 16 = sh := (hcl 16 (by decide)).trans (by subst hw; sl_simp; exact h16)
    have hx11 : x' 11 = x 11 := (hcl 11 (by decide)).trans (by subst hw; sl_simp)
    have h1 : x' 1 = x 1 := hxx 1 (by decide)
    have hx'0 : x' 0 = 0 := (hcl 0 (by decide)).trans hw0
    have hmv : m < vs.length := by omega
    unfold mblock
    icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
    ihave ⟨He, Hbc⟩ := arr_elem vs rest m d hmv $$ Hb
    have hd16 : d.toNat % 16 = 0 := hmb.1
    sl_step Hc with Hdp
    sl_step Hc
    rw [h13, shl3]
    sl_step Hc with Hi0
    sl_step Hc
    sl_step Hc with He
    sl_step Hc with Hi3
    sl_step Hc with Hi1
    ihave Hb := Hbc $$ He
    sl_step Hc
    sl_regs y hy
    have hcz : Clobbers x y callerSaved := hxx.trans (by subst hy; unfold callerSaved; clobbers)
    rw [h1]
    iapply K $$ %y %hcz [] Hdp [Hbh Hbp Hb] [Hi0 Hi1 Hi2 Hi3]
    · have hy10 : y 10 = vs[m] := by subst hy; sl_simp
      rw [hy10]
      iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hmv)) $$ Hvs
    · iframe; ipureintro; exact hmb
    · unfold icCell
      iexists x' 16, 0, BitVec.extractLsb' 0 32 (x' 14)
      isplitl [Hi0]; · iexact Hi0
      isplitl [Hi1]; · iexact Hi1
      isplitl [Hi2]; · iexact Hi2
      isplitl [Hi3]; · iexact Hi3
      unfold icOk
      iright; iexists ns; rw [hx16]; isplit
      · iexact Hsa
      · ileft; ipureintro; refine ⟨rfl, ?_⟩
        rw [h14]; simp; omega

set_option maxHeartbeats 4000000 in
/-- `rt_get_prop` on an object (`+0x58`, `a5` the object of shape `sh`): the inline-cache hit, or
the slow path. -/
theorem gp_obj {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {n cap : Nat} {p sh d : Addr}
    {ns : List Nat} {vs : List (BitVec 64)} {rest : List Byte}
    (hx0 : x 0 = 0) (h15 : x 15 = p) (hal : (x 11).toNat % 8 = 0)
    (hp : p.toNat % 16 = 0) (hvs : vs.length = ns.length) (hns : ns.length ≤ 8192) :
    ⊢ □ rtCtx pm -∗ □ shapeAt sh ns -∗ □ ([∗list] v ∈ vs, valOk v) -∗
      ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
      ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗ mblock d (8 * cap) (wordsBytes vs ++ rest) -∗
      icCell (x 11) n -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ valOk (x' 10) -∗ ptsN (p + 8#64) (.own 1) rwPerm 8 sh -∗
        ptsN (p + 16#64) (.own 1) rwPerm 8 d -∗
        mblock d (8 * cap) (wordsBytes vs ++ rest) -∗ icCell (x 11) n -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_get_prop+0x58#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hsa #Hvs Hsh Hdp Hm Hi K
  ihave #Hc := rtCtx_text $$ HC
  icases (show icCell (x 11) n ⊢ iprop(∃ (sh nx : BitVec 64) (sl : BitVec 32),
    ptsN (x 11) (.own 1) rwPerm 8 sh ∗ ptsN (x 11 + 8#64) (.own 1) rwPerm 8 nx ∗
    ptsN (x 11 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗ ptsN (x 11 + 20#64) (.own 1) rwPerm 4 sl ∗
    icOk n sh nx sl) from .rfl) $$ Hi with ⟨%w0, %w1, %w3, Hi0, Hi1, Hi2, Hi3, #Hok⟩
  have hal20 : (x 11 + 20#64).toNat % 4 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hal8 : (x 11 + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hp8 : (p + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  have hp16 : (p + 16#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; simp; omega
  sl_step Hc with Hsh
  sl_step Hc with Hi0
  sl_step Hc
  sl_cases hb
  · -- the cached shape
    sl_step Hc with Hi1
    sl_step Hc
    sl_cases hb2
    · sl_regs y hy
      have hy0 : y 0 = 0 := by subst hy; sl_simp; try exact hx0
      have hxy : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
      iapply gp_slow (sh := sh) hy0 (by subst hy; sl_simp; exact h15) (by subst hy; sl_simp)
        (by subst hy; sl_simp; exact hal) hp hvs hns $$ HC Hsa Hvs Hok Hdp Hm [Hi0] [Hi1] [Hi2] [Hi3] [K Hsh]
      · subst hy; sl_simp; iexact Hi0
      · subst hy; sl_simp; iexact Hi1
      · subst hy; sl_simp; iexact Hi2
      · subst hy; sl_simp; iexact Hi3
      · iintro %x' %hc Hv Hdp Hm Hi
        have h1 : y 1 = x 1 := by subst hy; sl_simp
        have h11 : y 11 = x 11 := by subst hy; sl_simp
        rw [h1, h11] at *
        iapply K $$ %x' %(hxy.trans hc) Hv Hsh Hdp Hm Hi
    · have hw1 : w1 = 0 := by simpa using hb2
      subst hb hw1
      ihave %hs0 := shapeAt_ne0 $$ Hsa
      ihave ⟨%ns', Hsa', Hc'⟩ := (show icOk n sh 0 w3 ⊢ iprop(∃ ns', shapeAt sh ns' ∗
          (⌜(0 : Addr) = 0 ∧ w3.toNat < ns'.length⌝ ∨ ⌜(0 : Addr) ≠ 0 ∧ w3.toNat = ns'.length ∧ ns'.length < 4⌝ ∗
            shapeAt 0 (n :: ns'))) by
        unfold icOk; iintro (%h | H)
        · exact absurd h hs0
        · iexact H) $$ Hok
      ihave %he := shapeAt_agree $$ Hsa Hsa'
      subst he
      icases Hc' with (%⟨-, hsl⟩ | ⟨%⟨h, -⟩, -⟩)
      rotate_left
      · exact absurd rfl h
      have hmv : w3.toNat < vs.length := by omega
      unfold mblock
      icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
      ihave ⟨He, Hbc⟩ := arr_elem vs rest w3.toNat d hmv $$ Hb
      have hd16 : d.toNat % 16 = 0 := hmb.1
      have e : BitVec.setWidth 64 w3 <<< 3#6 = BitVec.ofNat 64 (8 * w3.toNat) := by
        rw [← shl3]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      sl_step Hc with Hi3
      sl_step Hc with Hdp
      sl_step Hc
      rw [e]
      sl_step Hc
      sl_step Hc with He
      ihave Hb := Hbc $$ He
      sl_step Hc
      sl_regs y hy
      have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
      iapply K $$ %y %hcz [] Hsh Hdp [Hbh Hbp Hb] [Hi0 Hi1 Hi2 Hi3]
      · have hy10 : y 10 = vs[w3.toNat] := by subst hy; sl_simp
        rw [hy10]
        iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hmv)) $$ Hvs
      · iframe; ipureintro; exact hmb
      · unfold icCell
        iexists sh, 0, w3
        isplitl [Hi0]; · iexact Hi0
        isplitl [Hi1]; · iexact Hi1
        isplitl [Hi2]; · iexact Hi2
        isplitl [Hi3]; · iexact Hi3
        iexact Hok
  · sl_regs y hy
    have hy0 : y 0 = 0 := by subst hy; sl_simp; try exact hx0
    have hxy : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
    iapply gp_slow (sh := sh) hy0 (by subst hy; sl_simp; exact h15) (by subst hy; sl_simp)
      (by subst hy; sl_simp; exact hal) hp hvs hns $$ HC Hsa Hvs Hok Hdp Hm [Hi0] [Hi1] [Hi2] [Hi3] [K Hsh]
    · subst hy; sl_simp; iexact Hi0
    · subst hy; sl_simp; iexact Hi1
    · subst hy; sl_simp; iexact Hi2
    · subst hy; sl_simp; iexact Hi3
    · iintro %x' %hc Hv Hdp Hm Hi
      have h1 : y 1 = x 1 := by subst hy; sl_simp
      have h11 : y 11 = x 11 := by subst hy; sl_simp
      rw [h1, h11] at *
      iapply K $$ %x' %(hxy.trans hc) Hv Hsh Hdp Hm Hi

set_option hygiene false in
/-- Close an `rt_get_prop` exit returning `undefined`. -/
macro "gp_undef " k:ident : tactic => `(tactic| (
  sl_regs y hy
  have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
  iapply $k:ident $$ %y %hcz [] Hi Hs HW
  subst hy; sl_simp
  unfold valOk
  iright; ileft; ipureintro; unfold IsSpecial ptrMask; constructor <;> decide))

set_option maxHeartbeats 4000000 in
/-- `rt_get_prop(v, ic)` (`4000aafc`): property `n` of `v` through the inline cache `ic`; `undefined`
if `v` is not an object or lacks it; throws on `null` and `undefined`. -/
theorem rt_get_prop_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {n : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1392 ≤ (x 2).toNat)
    (hal : (x 11).toNat % 8 = 0) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ □ propName n -∗ icCell (x 11) n -∗ slots (x 2 - 1392) 174 -∗
      rtWorld -∗ □ Φ 1 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ valOk (x' 10) -∗ icCell (x 11) n -∗ slots (x 2 - 1392) 174 -∗
        rtWorld -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_get_prop#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hv #Hpn Hi Hs HW #HΦ K
  ihave #Hc := rtCtx_text $$ HC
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
    cases k
    case obj =>
      ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
        errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
      ihave ⟨HH, Ht⟩ := heap_borrow (LS := []) $$ HH Hty
      simp only [objMem]
      ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
      ihave Hb := (show objBody (x 10 &&& ptrMask) Kind.obj ⊢ objBodyO (x 10 &&& ptrMask) from .rfl) $$ Hb
      unfold objBodyO objRaw
      icases Hb with ⟨%sh, %ns, %vs, ⟨%cap, %d, %rest, %hc, Hcap, Hsh, Hdp, Hm⟩, #Hsa, #Hvs⟩
      sl_step Hc; sl_step Hc; rw [t5]; sl_step Hc with Ht
      sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_cases hb
      · exfalso; simp at hb
      sl_regs w hw
      have hw0 : w 0 = 0 := by subst hw; sl_simp; try exact hx0
      have hxw : Clobbers x w callerSaved := by subst hw; unfold callerSaved; clobbers
      iapply gp_obj (n := n) hw0 (by subst hw; sl_simp) (by subst hw; sl_simp; exact hal) hpa.1 hc.1
        (by omega) $$ HC Hsa Hvs Hsh Hdp Hm [Hi] [Hs Ht Hcap Hcl Hos HS He HA Hbn Hd Hsd K]
      · subst hw; sl_simp; iexact Hi
      iintro %x' %hcl Hv Hsh Hdp Hm Hi
      ihave HH := Hcl $$ [Hcap Hsh Hdp Hm]
      · simp only [objBody, objBodyO, objRaw]
        iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hm]
        · iexists cap, d, rest; iframe; ipureintro; exact hc
        isplit
        · iexact Hsa
        · iexact Hvs
      ihave HH := heap_return $$ HH Hty [Ht]
      · simp only [objMem]; iexact Ht
      ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hd Hsd]
      · unfold rtWorld; iexists os; iframe
      have h1 : w 1 = x 1 := by subst hw; sl_simp
      have h11 : w 11 = x 11 := by subst hw; sl_simp
      rw [h1, h11]
      iapply K $$ %x' %(hxw.trans hcl) Hv Hi Hs HW
    all_goals
      ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
      sl_step Hc; sl_step Hc; rw [t5]; sl_step Hc with Ht
      sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_cases hb
      rotate_left
      · exfalso; simp [Kind.code] at hb
      sl_step Hc
      ihave HW := Hret $$ Ht
      gp_undef K
  · sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_cases hb
    · sl_regs y hy
      icases (show icCell (x 11) n ⊢ iprop(∃ (sh nx : BitVec 64) (sl : BitVec 32),
        ptsN (x 11) (.own 1) rwPerm 8 sh ∗ ptsN (x 11 + 8#64) (.own 1) rwPerm 8 nx ∗
        ptsN (x 11 + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 n) ∗ ptsN (x 11 + 20#64) (.own 1) rwPerm 4 sl ∗
        icOk n sh nx sl) from .rfl) $$ Hi with ⟨%w0, %w1, %w3, -, -, Hi2, -, -⟩
      have hy2 : y 2 = x 2 := by subst hy; sl_simp
      have hy10 : y 10 = x 10 := by subst hy; sl_simp
      have hy11 : y 11 = x 11 := by subst hy; sl_simp
      iapply gp_err (x := y) (n := n) (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; exact hgp)
        (by rw [hy2]; exact hsp) (by rw [hy2]; exact hsl) (by rw [hy11]; exact hal) rfl
        $$ HC [Hv] Hpn [Hi2] [Hs] HW HΦ
      · rw [hy10]; iexact Hv
      · rw [hy11]; iexact Hi2
      · rw [hy2]; iexact Hs
    · sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
      gp_undef K

end heap

end JuicySteak.Sep
