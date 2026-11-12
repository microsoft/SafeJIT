import JuicySteak.Sep.Object

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS]

/-- The bytes of an ASCII string. -/
def sb (s : String) : List Byte := s.toList.map fun ch => BitVec.ofNat 8 ch.toNat

/-- A name `type_name` returns: a constant C string without `%`. -/
def tyName (pm : Perm) (a : Addr) : IP :=
  iprop(∃ s, ⌜a ≠ 0 ∧ 37 ∉ s ∧ s.length < 2 ^ 32⌝ ∗ cstrQ a .discard pm s)

instance {pm a} : Persistent (tyName pm a) := by unfold tyName; infer_instance

theorem rtCtx_ro {pm : Perm} : rtCtx pm ⊢ roImg pm := by
  unfold rtCtx; iintro ⟨-, -, -, -, -, H⟩; iexact H

theorem tyName_ro {pm : Perm} {a : Addr} (j : Nat) (s : String) (ha : a = &_etext#64 + BitVec.ofNat 64 j)
    (h : (postText.drop j).take ((sb s).length + 1) = sb s ++ [0] ∧ 0 ∉ sb s ∧ 37 ∉ sb s ∧ j ≤ postTextLen) :
    rtCtx pm ⊢ tyName pm a := by
  refine rtCtx_ro.trans ((roImg_str j _ h.1 h.2.2.2).trans ?_)
  have hpl : postTextLen < 2 ^ 20 := postTextLen_lt
  have hj : j ≤ postTextLen := h.2.2.2
  subst ha
  unfold tyName cstrQ
  iintro #H
  iexists sb s
  isplitr
  · ipureintro
    refine ⟨by bv_omega, h.2.2.1, ?_⟩
    have := congrArg List.length h.1
    have hl := postText_length
    simp at this; omega
  isplitr; · ipureintro; exact h.2.1
  iexact H

theorem rtCtx_fmt {pm : Perm} : rtCtx pm ⊢ fmtRo pm := by
  unfold rtCtx; iintro ⟨-, -, H, -⟩; iexact H

theorem rtCtx_rt {pm : Perm} : rtCtx pm ⊢ rtRo pm := by
  unfold rtCtx; iintro ⟨-, -, -, H, -⟩; iexact H

def lenErrPre : List Byte := sb "TypeError: Cannot read properties of "
def lenErrPost : List Byte := sb " (reading 'length')"

theorem lenErr_ro {pm : Perm} :
    rtCtx pm ⊢ bytesQ &"TypeError: Cannot read properties of %s (reading 'length')"#64 .discard pm (lenErrPre ++ 37 :: 115 :: lenErrPost ++ [0]) :=
  rtCtx_ro.trans (roImg_str 0xdcc _ (by decide +kernel) (by decide))

omit G in
theorem lenErr_fmt (a : Addr) (args : List (BitVec 64)) (s : List Byte) {dq : DFrac} {pm : Perm}
    (ha : a ≠ 0) (hpm : pm.r = true) (h0 : 0 ∉ s) :
    FmtS (lenErrPre ++ 37 :: 115 :: lenErrPost) (a :: args) [⟨a, dq, pm, s⟩]
      (lenErrPre.length + (s.length + (lenErrPost.length + 0))) := by
  have hp : parseDir (115#8 :: lenErrPost) =
      { wstar := false, wlit := 0, prec := none, len := 0, conv := 115, rest := lenErrPost } := by rfl
  refine FmtS.lits _ (by decide +kernel) ?_
  refine (show [(⟨a, dq, pm, s⟩ : StrR)] = [⟨a, dq, pm, s⟩] ++ [] from rfl) ▸ FmtS.dir _ _ _ _ _ _ ?_ ?_
  · simp [DirS, hp, Dir.isInt, Dir.hasArg, Dir.widthA, Dir.precVA, Dir.nargs, Dir.valSlot, hpm]
    exact ⟨ha, fun _ => h0⟩
  · simp only [Dir.hasArg, Dir.isInt, Dir.nargs]
    exact FmtS.lits lenErrPost (by decide +kernel) (FmtS.nil _)

section heap
variable [HG : HeapGS]

set_option maxHeartbeats 4000000 in
/-- `type_name(v)` (`40008df4`). -/
theorem type_name_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hx0 : x 0 = 0) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ rtWorld -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ tyName pm (x' 10) -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&type_name#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hv HW K
  ihave #Hc := rtCtx_text $$ HC
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  unfold valOk
  icases Hv with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · rw [if_pos (by unfold IsNum at hn; rcases hn with h | h <;> bv_decide)]
    sl_step Hc; sl_step Hc; sl_step Hc
    sl_regs y hy
    have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
    iapply K $$ %y %hcz [] HW
    subst hy
    iapply tyName_ro 0xc74 "number" (by sl_simp <;> decide) (by decide +kernel) $$ HC
  · have hc : x 10 = 0xFFFA000000000000#64 ∨ x 10 = 0xFFFA000000000001#64 ∨
        x 10 = 0xFFFA000000000002#64 ∨ x 10 = 0xFFFA000000000003#64 := by
      obtain ⟨h1, h2⟩ := hs
      have h2' : x 10 &&& ptrMask ≤ 3#64 := by bv_omega
      unfold ptrMask at h2'
      bv_decide
    rcases hc with h | h | h | h
    · repeat (first | sl_step Hc | rw [if_neg (by simp only [h]; decide)] |
        rw [if_pos (by simp only [h]; decide)])
      sl_regs y hy
      have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
      iapply K $$ %y %hcz [] HW
      subst hy
      iapply tyName_ro 0xc7c "boolean" (by sl_simp <;> decide) (by decide +kernel) $$ HC
    · repeat (first | sl_step Hc | rw [if_neg (by simp only [h]; decide)] |
        rw [if_pos (by simp only [h]; decide)])
      sl_regs y hy
      have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
      iapply K $$ %y %hcz [] HW
      subst hy
      iapply tyName_ro 0xc7c "boolean" (by sl_simp <;> decide) (by decide +kernel) $$ HC
    · repeat (first | sl_step Hc | rw [if_neg (by simp only [h]; decide)] |
        rw [if_pos (by simp only [h]; decide)])
      sl_regs y hy
      have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
      iapply K $$ %y %hcz [] HW
      subst hy
      iapply tyName_ro 0x1d4 "null" (by sl_simp <;> decide) (by decide +kernel) $$ HC
    · repeat (first | sl_step Hc | rw [if_neg (by simp only [h]; decide)] |
        rw [if_pos (by simp only [h]; decide)])
      sl_regs y hy
      have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
      iapply K $$ %y %hcz [] HW
      subst hy
      iapply tyName_ro 0x1dc "undefined" (by sl_simp <;> decide) (by decide +kernel) $$ HC
  · have t : ¬ ¬ 65529#64 < x 10 >>> 48#6 ∧ 1#64 < x 10 + 3#64 <<< 49#6 ∧
        x 10 ≠ 18446744073709551613#64 <<< 49#6 + 2#64 ∧
        x 10 ≠ 18446744073709551613#64 <<< 49#6 + 3#64 ∧ x 10 <<< 16#6 >>> 16#6 = x 10 &&& ptrMask := by
      unfold ptrMask; bv_decide
    obtain ⟨t1, t2, t3, t4, t5⟩ := t
    ihave %hp := objAt_pure $$ Ho
    ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
    rw [if_neg t1]
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    rw [if_neg (fun h => h t2)]
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    rw [if_neg t3]
    sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    rw [if_neg t4]
    sl_step Hc; sl_step Hc
    rw [t5]
    sl_step Hc with Ht
    cases k <;> simp only [Kind.code] <;>
      (repeat (first | sl_step Hc | rw [if_neg (by decide)] | rw [if_pos (by decide)]))
    · sl_regs y hy
      have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
      ihave HW := Hret $$ Ht
      iapply K $$ %y %hcz [] HW
      subst hy
      iapply tyName_ro 0xc84 "string" (by sl_simp <;> decide) (by decide +kernel) $$ HC
    · sl_regs y hy
      have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
      ihave HW := Hret $$ Ht
      iapply K $$ %y %hcz [] HW
      subst hy
      iapply tyName_ro 0xdc4 "array" (by sl_simp <;> decide) (by decide +kernel) $$ HC
    rotate_right
    · sl_regs y hy
      have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
      ihave HW := Hret $$ Ht
      iapply K $$ %y %hcz [] HW
      subst hy
      iapply tyName_ro 0xc8c "object" (by sl_simp <;> decide) (by decide +kernel) $$ HC
    all_goals
      sl_regs y hy
      have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
      ihave HW := Hret $$ Ht
      iapply K $$ %y %hcz [] HW
      subst hy
      iapply tyName_ro 0x234 "function" (by sl_simp <;> decide) (by decide +kernel) $$ HC


set_option hygiene false in
/-- Close a `rt_truthy` exit. -/
macro "truthy_fin " k:ident : tactic => `(tactic| (
  iapply $k:ident $$ [] HW; ipureintro
  refine ⟨by unfold callerSaved; clobbers, fun r h1 h2 h3 => by simp [updF, h2, h3], ?_⟩
  simp only [updX]; simp
  try exact Classical.em _
  try (split <;> simp_all)))

set_option maxHeartbeats 4000000 in
/-- `rt_truthy(v)` (`40009330`): `0` or `1`. -/
theorem rt_truthy_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} (hx0 : x 0 = 0) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ rtWorld -∗
      (∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f' ∧ (x' 10 = 0 ∨ x' 10 = 1)⌝ -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_truthy#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hv HW K
  ihave #Hc := rtCtx_text $$ HC
  unfold valOk
  icases Hv with (%hn | %hs | ⟨%k, %ht, #Ho⟩)
  · repeat' (first | sl_step Hc | sl_cases hb)
    all_goals first
      | (exfalso; unfold IsNum at hn; rcases hn with h | h <;> bv_decide)
      | truthy_fin K
  · repeat' (first | sl_step Hc | sl_cases hb)
    all_goals first
      | (exfalso; obtain ⟨h1, -⟩ := hs; bv_decide)
      | truthy_fin K
  · have t5 : x 10 <<< 16#6 >>> 16#6 = x 10 &&& ptrMask := by unfold ptrMask; bv_decide
    ihave %hp := objAt_pure $$ Ho
    cases k
    · ihave ⟨%dq, Ht, Hl, Hb, Hret⟩ := rtWorld_str $$ HW Ho
      repeat' (first | sl_step Hc | sl_cases hb | (rw [t5]; sl_step Hc with Ht) | sl_step Hc with Hl)
      all_goals first
        | (exfalso; bv_decide)
        | (ihave HW := Hret $$ Ht Hl Hb; truthy_fin K)
    all_goals
      ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
      simp only [Kind.code]
      repeat' (first | sl_step Hc | sl_cases hb | (rw [t5]; sl_step Hc with Ht))
      all_goals first
        | (exfalso; bv_decide)
        | (ihave HW := Hret $$ Ht; truthy_fin K)

set_option maxHeartbeats 4000000 in
/-- The error tail of `rt_get_length` (`40009f2c`, `null`/`undefined` receiver): never returns. -/
theorem len_err {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1376 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ slots (x 2 - 1376) 172 -∗ rtWorld -∗ Φ 1 -∗
      WP (AExpr.run ⟨&rt_get_length+0xa4#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hv Hs HW HΦ
  ihave #Hc := rtCtx_text $$ HC
  ihave %hpm := rtCtx_pm $$ HC
  ihave #HF := rtCtx_fmt $$ HC
  ihave #HR := rtCtx_rt $$ HC
  ihave #HB := lenErr_ro $$ HC
  ihave ⟨Hs, Hf⟩ := (slots_split (a := x 2 - 1376) (b := x 2 - 16) 170 2 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, H1⟩, -⟩ := slots_succ.1 $$ Hf
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply type_name_spec (by sl_simp; try exact hx0) $$ HC [Hv] HW
  · sl_simp; iexact Hv
  iintro %x' %hc #HT HW
  ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
    errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
  have h2 : x' 2 = x 2 - 16 := by rw [hc 2 (by decide)]; sl_simp; bv_omega
  have h0 : x' 0 = 0 := by rw [hc 0 (by decide)]; sl_simp; try exact hx0
  have h3 : x' 3 = gpAddr := by rw [hc 3 (by decide)]; sl_simp; exact hgp
  sl_simp
  try simp only [BitVec.reduceAnd]
  ihave ⟨%s, %⟨ha, h37, hsl⟩, %h0s, HT⟩ := (show tyName pm (x' 10) ⊢ iprop(∃ s, ⌜x' 10 ≠ 0 ∧ 37 ∉ s ∧
    s.length < 2 ^ 32⌝ ∗ ⌜0 ∉ s⌝ ∗ bytesQ (x' 10) .discard pm (s ++ [0])) from .rfl) $$ HT
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  iapply js_error_spec (ss := [⟨x' 10, .discard, pm, s⟩]) (fs := lenErrPre ++ 37 :: 115 :: lenErrPost) (by sl_simp; try exact h0) (by sl_simp; exact h3)
    (by sl_simp; rw [h2]; bv_omega) (by sl_simp; rw [h2]; bv_omega) hpm hpm (by decide +kernel)
    (by decide +kernel) ⟨_, by sl_simp; exact lenErr_fmt _ _ s ha hpm h0s, by
      simp only [lenErrPre, lenErrPost, sb]; simp; omega⟩
    $$ Hc HF HR [Hs] Hos HS [HB] [HT] Hbn Hd HΦ
  · sl_simp; rw [h2]; iapply slots_mv (by bv_omega) $$ Hs
  · sl_simp; iexact HB
  · simp only [strsAt]; isplitl; · iexact HT
    iempintro

set_option maxHeartbeats 4000000 in
/-- The loop of `shape_slot(s, PROP_LENGTH)` inlined in `rt_get_length` (`+0x70`), with `s` in
`a4`: it ends at `+0x28` (not found) or at `+0x90` with the slot in `a4`. -/
theorem len_slot_loop {f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} :
    ∀ (ns : List Nat) (x : Nat → BitVec 64), ns.length ≤ 8192 → x 0 = 0 →
    ⊢ □ rtCtx pm -∗ □ shapeAt (x 14) ns -∗
      ((∀ x', ⌜Clobbers x x' [12, 13, 14]⌝ -∗ WP (AExpr.run ⟨&rt_get_length+0x28#64, x', f⟩) {{ Φ }}) ∧
       (∀ x' m, ⌜Clobbers x x' [12, 13, 14] ∧ m < ns.length ∧ x' 14 = BitVec.ofNat 64 m⌝ -∗
          WP (AExpr.run ⟨&rt_get_length+0x90#64, x', f⟩) {{ Φ }})) -∗
      WP (AExpr.run ⟨&rt_get_length+0x70#64, x, f⟩) {{ Φ }} := by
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
        iintro %x' %m %⟨h, hm, h14⟩; iapply K; ipureintro
        exact ⟨hcy.trans h, by simp; omega, h14⟩
    · sl_step Hc with Hnp
      sl_step Hc
      sl_step Hc
      sl_cases hb3
      · exfalso; simp at hl; rw [addiw_dec (by omega)] at hb3; revert hb3; simp [BitVec.slt, BitVec.toInt]; omega
      · sl_regs y hy
        icases K with ⟨-, K⟩
        iapply K $$ %y %ns.length
        ipureintro
        refine ⟨by subst hy; clobbers, by simp, ?_⟩
        subst hy; sl_simp; simp at hl; exact addiw_dec (by omega)

set_option hygiene false in
/-- Close an `rt_get_length` exit returning the number or special value in `a0`. -/
macro "len_fin " k:ident : tactic => `(tactic| (
  sl_regs y hy
  have hcz : Clobbers x y callerSaved := by subst hy; unfold callerSaved; clobbers
  iapply $k:ident $$ %y %hcz [] Hs HW
  subst hy; sl_simp
  unfold valOk
  first
    | (ileft; ipureintro; unfold IsNum; right; bv_decide)
    | (iright; ileft; ipureintro; unfold IsSpecial ptrMask; constructor <;> decide)))

set_option maxHeartbeats 4000000 in
/-- `rt_get_length(v)` (`40009ec8`): the length of a string or array, `undefined` for other
values; throws on `null` and `undefined`. -/
theorem rt_get_length_spec {x f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 1376 ≤ (x 2).toNat) :
    ⊢ □ rtCtx pm -∗ □ valOk (x 10) -∗ slots (x 2 - 1376) 172 -∗ rtWorld -∗ □ Φ 1 -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ valOk (x' 10) -∗ slots (x 2 - 1376) 172 -∗ rtWorld -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&rt_get_length#64, x, f⟩) {{ Φ }} := by
  iintro #HC #Hv Hs HW #HΦ K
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
    cases k
    · ihave ⟨%dq, Ht, Hl, Hb, Hret⟩ := rtWorld_str $$ HW Ho
      sl_step Hc; sl_step Hc; rw [t5]; sl_step Hc with Ht
      sl_step Hc; sl_step Hc; sl_cases hb
      · exfalso; bv_decide
      sl_step Hc; sl_step Hc; sl_cases hb2
      · exfalso; bv_decide
      sl_step Hc; sl_cases hb3
      · exfalso; bv_decide
      sl_step Hc with Hl; iterate 4 sl_step Hc
      ihave HW := Hret $$ Ht Hl Hb; len_fin K
    · ihave ⟨%os, Hos, HS, He, HA, HH, Hbn, Hd, Hsd⟩ := (show rtWorld ⊢ iprop(∃ os, osIs os ∗ stdStreams os ∗
        errno ∗ allocInv ∗ heapInv ∗ bnAt eBn ∗ anyBytes eDig 780 ∗ sdWorld) from .rfl) $$ HW
      ihave ⟨HH, Ht⟩ := heap_borrow (LS := []) $$ HH Hty
      simp only [objMem, Kind.code]
      ihave ⟨Hb, Hcl⟩ := heap_open $$ HH Hty
      ihave ⟨%vs, ⟨%cap, %d, %rest, %hcap, Hl, Hcap, Hpad, Hdp, Hm⟩, Hvs⟩ :=
        (show objBody (x 10 &&& ptrMask) Kind.arr ⊢ iprop(∃ vs, (∃ (cap : Nat) (d : Addr) (rest : List Byte),
          ⌜vs.length ≤ cap ∧ 0 < cap ∧ cap < 2 ^ 28⌝ ∗
          ptsN ((x 10 &&& ptrMask) + 4#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 vs.length) ∗
          ptsN ((x 10 &&& ptrMask) + 8#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗
          anyBytes ((x 10 &&& ptrMask) + 12#64) 4 ∗ ptsN ((x 10 &&& ptrMask) + 16#64) (.own 1) rwPerm 8 d ∗
          mblock d (8 * cap) (wordsBytes vs ++ rest)) ∗ [∗list] v ∈ vs, valOk v) from .rfl) $$ Hb
      sl_step Hc; sl_step Hc; rw [t5]; sl_step Hc with Ht
      sl_step Hc; sl_step Hc; sl_cases hb
      rotate_left
      · exfalso; bv_decide
      sl_step Hc with Hl; iterate 4 sl_step Hc
      ihave HH := Hcl $$ [Hl Hcap Hpad Hdp Hm Hvs]
      · simp only [objBody, arrBody, arrRaw]
        iexists vs; isplitr [Hvs]
        · iexists cap, d, rest; iframe; ipureintro; exact hcap
        · iexact Hvs
      ihave HH := heap_return $$ HH Hty [Ht]
      · simp only [objMem, Kind.code]; iexact Ht
      ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hd Hsd]
      · unfold rtWorld; iexists os; iframe
      len_fin K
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
      sl_step Hc; sl_step Hc; sl_cases hb
      · exfalso; bv_decide
      sl_step Hc; sl_step Hc; sl_cases hb2
      rotate_left
      · exfalso; bv_decide
      sl_step Hc with Hsh
      sl_regs w hw
      have hw0 : w 0 = 0 := by subst hw; sl_simp; try exact hx0
      have hw14 : w 14 = sh := by subst hw; sl_simp
      have hxw : Clobbers x w callerSaved := by subst hw; unfold callerSaved; clobbers
      iapply len_slot_loop ns w (by omega) hw0 $$ HC [] [Hs Ht Hcap Hsh Hdp Hm Hcl Hos HS He HA Hbn Hd Hsd K]
      · rw [hw14]; iexact Hsa
      isplit
      · iintro %x' %hcl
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
        have hx'0 : x' 0 = 0 := (hcl 0 (by decide)).trans hw0
        iterate 4 sl_step Hc
        sl_regs y hy
        have hcz : Clobbers x y callerSaved :=
          hxw.trans ((hcl.mono (by intro j hj; simp [callerSaved] at hj ⊢; omega)).trans
            (by subst hy; unfold callerSaved; clobbers))
        have h1 : x' 1 = x 1 := (hcl 1 (by decide)).trans (hxw 1 (by decide))
        rw [h1]
        iapply K $$ %y %hcz [] Hs HW
        subst hy; sl_simp; try simp only [hx'0]
        unfold valOk
        iright; ileft; ipureintro; unfold IsSpecial ptrMask; constructor <;> decide
      · iintro %x' %m %⟨hcl, hm, h14⟩
        have hxx : Clobbers x x' callerSaved :=
          hxw.trans (hcl.mono (by intro j hj; simp [callerSaved] at hj ⊢; omega))
        have h15 : x' 15 = x 10 &&& ptrMask := by
          rw [hcl 15 (by decide), ← hw]; sl_simp
        unfold mblock
        icases Hm with ⟨%hmb, Hbh, Hbp, Hb⟩
        have hmv : m < vs.length := by omega
        ihave ⟨He, Hbc⟩ := arr_elem vs rest m d hmv $$ Hb
        sl_step Hc with Hdp
        sl_step Hc
        rw [h14, shl3]
        sl_step Hc
        sl_step Hc with He
        ihave Hb := Hbc $$ He
        sl_step Hc
        ihave HH := Hcl $$ [Hcap Hsh Hdp Hbh Hbp Hb]
        · simp only [objBody, objBodyO, objRaw]
          iexists sh, ns, vs; isplitl [Hcap Hsh Hdp Hbh Hbp Hb]
          · iexists cap, d, rest; iframe
            isplitl []
            · ipureintro; exact hc
            unfold mblock; iframe; ipureintro; exact hmb
          isplit
          · iexact Hsa
          · iexact Hvs
        ihave HH := heap_return $$ HH Hty [Ht]
        · simp only [objMem]; iexact Ht
        ihave HW : rtWorld $$ [Hos HS He HA HH Hbn Hd Hsd]
        · unfold rtWorld; iexists os; iframe
        sl_regs y hy
        have hcz : Clobbers x y callerSaved :=
          hxx.trans (by subst hy; unfold callerSaved; clobbers)
        have h1 : x' 1 = x 1 := hxx 1 (by decide)
        rw [h1]
        iapply K $$ %y %hcz [] Hs HW
        have hy10 : y 10 = vs[m] := by subst hy; sl_simp
        rw [hy10]
        iapply (BigSepL.bigSepL_lookup (Φ := fun _ v => valOk v) (List.getElem?_eq_getElem hmv)) $$ Hvs
    all_goals
      ihave ⟨%dq, Ht, Hret⟩ := rtWorld_ty $$ HW Ho
      simp only [Kind.code]
      sl_step Hc; sl_step Hc; rw [t5]; sl_step Hc with Ht
      sl_step Hc; sl_step Hc; sl_cases hb
      · exfalso; bv_decide
      sl_step Hc; sl_step Hc; sl_cases hb2
      · exfalso; bv_decide
      sl_step Hc; sl_cases hb3
      rotate_left
      · exfalso; bv_decide
      iterate 4 sl_step Hc
      ihave HW := Hret $$ Ht; len_fin K
  · sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
    sl_cases hb
    · sl_regs y hy
      have hy2 : y 2 = x 2 := by subst hy; sl_simp
      have hy10 : y 10 = x 10 := by subst hy; sl_simp
      iapply len_err (x := y) (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; exact hgp)
        (by rw [hy2]; exact hsp) (by rw [hy2]; exact hsl) $$ HC [Hv] [Hs] HW HΦ
      · rw [hy10]; iexact Hv
      · rw [hy2]; iexact Hs
    · sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
      len_fin K

end heap

end JuicySteak.Sep
