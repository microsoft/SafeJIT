import SafeJIT.Holds
import SafeJIT.Sep.Intf.Math
import SafeJIT.Sep.Intf.Printf

/-! The interface of `SafeJIT.Sep.StrtodTail`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# `strtod`, part 1: state, frames, and the back end

The resources and frames of `strtod` (`4000d758`) in separation logic, and the code after the
digits have been parsed: the hex-float loop, the bignum setup (`num = digits`, `den = 1`,
scaling by `10^e`), the long division, and the epilogues building the double.
-/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option linter.unusedSectionVars false

/-- `static char dig[801]`. -/
abbrev sdDig : Addr := &dig#64
/-- `static bn num`. -/
abbrev sdNum : Addr := &num#64
/-- `static bn den`. -/
abbrev sdDen : Addr := &den#64
/-- FP registers that agree except `fa0`, `fa4`, `fa5`. -/
def FAgS (f f' : Nat → BitVec 64) : Prop := ∀ r, r ≠ 10 → r ≠ 14 → r ≠ 15 → f' r = f r
omit G in
theorem FAgS.upd {f g : Nat → BitVec 64} (h : FAgS f g) (k : Nat) (hk : k = 10 ∨ k = 14 ∨ k = 15)
    (v : BitVec 64) : FAgS f (updF g k v) := fun j h1 h2 h3 => by
  have : k ≠ j := by omega
  simp only [updF]; rw [if_neg (by omega)]; exact h j h1 h2 h3
omit G in
theorem FAgS.updF {f g : Nat → BitVec 64} (h : FAgS f g) (r : BitVec 64) : FAgS f (updF g 10 r) :=
  fun j h1 h2 h3 => by simp [h1]; exact h j h1 h2 h3
/-- `strtod`'s read-only data: `"Infinity"`. -/
abbrev sdRo (pm : Perm) : IP := bytesQ &"Infinity"#64 .discard pm [73, 110, 102, 105, 110, 105, 116, 121]
/-- A saved 8-byte slot. -/
abbrev sv (a : Addr) (v : BitVec 64) : IP := ptsN a (.own 1) rwPerm 8 v
section sdk
variable (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP)

/-- What `strtod` reads and writes besides its frame, before `*end` is stored. -/
abbrev sdOutW (ds : List Byte) : IP :=
  iprop(bytesQ (x 10) dq ps (str ++ [0]) ∗ endOut (x 11) ∗ errno ∗ bytesAt sdDig rwPerm ds ∗
    bnAt sdNum ∗ bnAt sdDen)
/-- What `strtod` reads and writes besides its frame, once `*end` (if any) points into `str`. -/
abbrev sdOut (ds : List Byte) : IP :=
  iprop(bytesQ (x 10) dq ps (str ++ [0]) ∗ endIn (x 11) (x 10) str.length ∗ errno ∗
    bytesAt sdDig rwPerm ds ∗ bnAt sdNum ∗ bnAt sdDen)
/-- The continuation of `strtod`. -/
abbrev sdK : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ slots (x 2 - 112) 14 -∗
    (∃ ds, ⌜ds.length = 801⌝ ∗ sdOut x dq ps str ds) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})
/-- The frame with `ra`, `s3` saved. -/
abbrev sdF1 : IP :=
  iprop(slots (x 2 - 112) 6 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 64 + 8) ∗ word8 (x 2 - 64 + 8 + 8) ∗
    sv (x 2 - 64 + 8 + 8 + 8) (x 19) ∗ word8 (x 2 - 64 + 8 + 8 + 8 + 8) ∗
    word8 (x 2 - 64 + 8 + 8 + 8 + 8 + 8) ∗ word8 (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8) ∗
    sv (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (x 1))
/-- The frame with `ra`, `s3`, `s5`, `s1`, `s2` saved. -/
abbrev sdF2 : IP :=
  iprop(slots (x 2 - 112) 6 ∗ word8 (x 2 - 64) ∗ sv (x 2 - 64 + 8) (x 21) ∗ word8 (x 2 - 64 + 8 + 8) ∗
    sv (x 2 - 64 + 8 + 8 + 8) (x 19) ∗ sv (x 2 - 64 + 8 + 8 + 8 + 8) (x 18) ∗
    sv (x 2 - 64 + 8 + 8 + 8 + 8 + 8) (x 9) ∗ word8 (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8) ∗
    sv (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (x 1))
/-- Phase-1 state (after the prologue), before and after storing `*end`. -/
abbrev sdM1W (ds : List Byte) : IP := iprop(sdF1 x ∗ sdOutW x dq ps str ds ∗ sdK x f dq ps str Φ)
abbrev sdM1 (ds : List Byte) : IP := iprop(sdF1 x ∗ sdOut x dq ps str ds ∗ sdK x f dq ps str Φ)
abbrev sdM2 (ds : List Byte) : IP := iprop(sdF2 x ∗ sdOut x dq ps str ds ∗ sdK x f dq ps str Φ)
end sdk

theorem sd_open (x : Nat → BitVec 64) :
    slots (x 2 - 112) 14 ⊢ slots (x 2 - 112) 6 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 64 + 8) ∗
      word8 (x 2 - 64 + 8 + 8) ∗ word8 (x 2 - 64 + 8 + 8 + 8) ∗ word8 (x 2 - 64 + 8 + 8 + 8 + 8) ∗
      word8 (x 2 - 64 + 8 + 8 + 8 + 8 + 8) ∗ word8 (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8) ∗
      word8 (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) := by
  iintro H
  ihave ⟨Hl, Hh⟩ := (slots_split (a := x 2 - 112) (b := x 2 - 64) 6 8 (by bv_omega)).1 $$ H
  simp only [slots]
  icases Hh with ⟨H0, H1, H2, H3, H4, H5, H6, H7, -⟩
  iframe Hl H0 H1 H2 H3 H4 H5 H6 H7
theorem sd_close (x : Nat → BitVec 64) :
    slots (x 2 - 112) 6 ∗ word8 (x 2 - 64) ∗ word8 (x 2 - 64 + 8) ∗
      word8 (x 2 - 64 + 8 + 8) ∗ word8 (x 2 - 64 + 8 + 8 + 8) ∗ word8 (x 2 - 64 + 8 + 8 + 8 + 8) ∗
      word8 (x 2 - 64 + 8 + 8 + 8 + 8 + 8) ∗ word8 (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8) ∗
      word8 (x 2 - 64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) ⊢ slots (x 2 - 112) 14 := by
  iintro ⟨Hl, H0, H1, H2, H3, H4, H5, H6, H7⟩
  iapply (slots_split (a := x 2 - 112) (b := x 2 - 64) 6 8 (by bv_omega)).2
  simp only [slots]
  iframe Hl H0 H1 H2 H3 H4 H5 H6 H7
set_option hygiene false in
/-- Close `slots (x 2 - 112) 14` from `Hl`, `H0` … `H7`. -/
macro "sd_close" : tactic => `(tactic| (
  iapply sd_close
  isplitl [Hl]; · iexact Hl
  isplitl [H0]; · first | iexact H0 | (iexists _; iexact H0)
  isplitl [H1]; · first | iexact H1 | (iexists _; iexact H1)
  isplitl [H2]; · first | iexact H2 | (iexists _; iexact H2)
  isplitl [H3]; · first | iexact H3 | (iexists _; iexact H3)
  isplitl [H4]; · first | iexact H4 | (iexists _; iexact H4)
  isplitl [H5]; · first | iexact H5 | (iexists _; iexact H5)
  isplitl [H6]; · first | iexact H6 | (iexists _; iexact H6)
  first | iexact H7 | (iexists _; iexact H7)))
set_option hygiene false in
/-- Close `sdOut` from `HS`, `HE`, `Herr`, `HO`. -/
macro "sdo_close" : tactic => `(tactic| (
  isplitl [HS]; · iexact HS
  isplitl [HE]; · iexact HE
  isplitl [Herr]; · iexact Herr
  first
    | iexact HO
    | (isplitl [HD]; · iexact HD
       isplitl [HN]; · iexact HN
       iexact HM)))
section sdp
variable {x f : Nat → BitVec 64} {dq : DFrac} {ps : Perm} {str : List Byte} {Φ : Byte → IP}

/-- Registers in phase 1. -/
def S1 (x y : Nat → BitVec 64) : Prop := Clobbers x y (1 :: 2 :: 19 :: callerSaved) ∧ y 2 = x 2 - 64
/-- The hex digit loop's invariant at `db68`. -/
abbrev sdHexL (x f : Nat → BitVec 64) (dq : DFrac) (ps : Perm) (str : List Byte) (Φ : Byte → IP) (g : Nat → BitVec 64) (ds : List Byte) : IP :=
  iprop(∀ i y, ⌜S1 x y ∧ i ≤ str.length ∧ y 15 = x 10 + BitVec.ofNat 64 i ∧ y 11 = x 11 ∧ y 17 = 54#64⌝ -∗
    sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x410#64, y, g⟩) {{ Φ }})
variable (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0)
include hx0 hgp hsp

/-- Registers in phase 2. -/
def S2 (x y : Nat → BitVec 64) : Prop := Clobbers x y (1 :: 2 :: 19 :: 21 :: 9 :: 18 :: callerSaved) ∧ y 2 = x 2 - 64
/-- `d7e8`: restore `ra`, `s3` and tail-call `__make_double`. -/
spec_theorem sd_md {y g : Nat → BitVec 64} {ds : List Byte} (hy : S1 x y) (hg : FAgS f g) (hl : ds.length = 801) :
    ⊢ textCode -∗ sdM1 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x90#64, y, g⟩) {{ Φ }}

omit hx0 hgp hsp in
theorem ptsN_val_eq {e a b : BitVec 64} (h : a = b) :
    ptsN e (.own 1) rwPerm 8 a ⊢ ptsN e (.own 1) rwPerm 8 b := h ▸ .rfl
set_option hygiene false in
/-- Close `ptsN e … v` from `HW` when `v` is the stored value up to arithmetic. -/
macro "end_val" : tactic => `(tactic| (
  first
    | iexact HW
    | (iapply ptsN_val_eq
       all_goals try iexact HW
       all_goals (sl_simp; first | (rw [h10]; bv_omega) | (rw [h15]; bv_omega) | bv_omega))))
/-- `d86c`: no digits; store `*end = s` and return `0`. -/
spec_theorem sd_none {y g : Nat → BitVec 64} {ds : List Byte} (hy : S1 x y) (hg : FAgS f g) (hl : ds.length = 801)
    (h11 : y 11 = x 11) (h10 : y 10 = x 10) :
    ⊢ textCode -∗ sdM1W x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x114#64, y, g⟩) {{ Φ }}

/-- The hex digit loop at `db68`. -/
spec_theorem sd_hex_loop {g : Nat → BitVec 64} {ds : List Byte} (hr : ps.r = true) (hg : FAgS f g)
    (hl : ds.length = 801) :
    ⊢ textCode -∗ sdHexL x f dq ps str Φ g ds

set_option hygiene false in
/-- Close a frame `sdFk` from `Hl`, `H0` … `H7`. -/
macro "sdf_close" : tactic => `(tactic| (
  isplitl [Hl]; · iexact Hl
  isplitl [H0]; · first | iexact H0 | (iexists _; iexact H0)
  isplitl [H1]; · first | iexact H1 | (iexists _; iexact H1)
  isplitl [H2]; · first | iexact H2 | (iexists _; iexact H2)
  isplitl [H3]; · first | iexact H3 | (iexists _; iexact H3)
  isplitl [H4]; · first | iexact H4 | (iexists _; iexact H4)
  isplitl [H5]; · first | iexact H5 | (iexists _; iexact H5)
  isplitl [H6]; · first | iexact H6 | (iexists _; iexact H6)
  first | iexact H7 | (iexists _; iexact H7)))
set_option hygiene false in
/-- Close `sdMk` from `HF`, `K` and the `sdOut` parts. -/
macro "sdm_close" : tactic => `(tactic| (
  isplitl [HF]; · iexact HF
  isplitl [HS HE Herr HD HN HM]; · sdo_close
  iexact K))
set_option hygiene false in
/-- Registers after a call: `y` steps to `z` (`hz`), the callee clobbers `x1` (`hc`). -/
macro "s3_call" r:num : tactic => `(tactic|
  exact (hc $r (by decide)).trans (by subst hz; sl_simp; assumption))
set_option hygiene false in
macro "s3_clob" hy:ident : tactic => `(tactic|
  exact ⟨($hy).1.trans (Clobbers.trans (by subst hz; unfold callerSaved; clobbers)
    (hc.mono (by unfold callerSaved; decide))), (hc 2 (by decide)).trans (by subst hz; sl_simp; exact ($hy).2)⟩)
set_option hygiene false in
/-- Call a `bnK` routine `spec` on the `bn` `h` at `a`, returning to `ret`. -/
macro "sd_bn" spec:ident ret:term:max " at " a:term:max " by " t:tactic : tactic => `(tactic| (
  sl_regs z hz
  have Ps := $spec z g Φ (by subst hz; sl_simp; try assumption)
  have hz10 : z 10 = $a := by subst hz; sl_simp; $t
  have hz1 : z 1 = $ret := by subst hz; sl_simp
  rw [hz10] at Ps; simp only [bnK, hz1, BitVec.reduceAnd] at Ps
  clear hz10 hz1))
set_option hygiene false in
/-- Stay in phase 3 after straight-line code. -/
macro "s3_same" hy:ident : tactic => `(tactic|
  exact ⟨($hy).1.trans (by unfold callerSaved; clobbers), by sl_simp; exact ($hy).2⟩)
set_option hygiene false in
/-- Call `__bn_mulpow` on the `bn` at `a`, returning to `ret` (`Hl` is the callee's frame). -/
macro "sd_mp" hy:ident ret:term:max " at " a:term:max " by " t:tactic : tactic => `(tactic| (
  sl_regs z hz
  have hz2 : z 2 - 48 = x 2 - 112 := by subst hz; sl_simp; rw [($hy).2]; bv_omega
  have Ps := bn_mulpow_spec (x := z) (f := g) (Φ := Φ) (by subst hz; sl_simp; try assumption)
    (by subst hz; sl_simp; rw [($hy).2]; bv_omega)
  have hz10 : z 10 = $a := by subst hz; sl_simp; $t
  have hz1 : z 1 = $ret := by subst hz; sl_simp
  simp only [mpK, hz2, hz10, hz1, BitVec.reduceAnd] at Ps
  clear hz10 hz1 hz2))
/-- `d998`: range checks, then `num = digits`, `den = 1`, and the division. -/
spec_theorem sd_main {y g : Nat → BitVec 64} {ds : List Byte} {k : Nat} (hy : S2 x y) (hg : FAgS f g)
    (hl : ds.length = 801) (hk1 : 1 ≤ k) (hk : k ≤ 801) (h9 : y 9 = BitVec.ofNat 64 k) (h21 : y 21 = sdDig) :
    ⊢ textCode -∗ sdM2 x f dq ps str Φ ds -∗ WP (AExpr.run ⟨&strtod+0x240#64, y, g⟩) {{ Φ }}

end sdp

end SafeJIT.Sep
