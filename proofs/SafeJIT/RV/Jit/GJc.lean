import SafeJIT.RV.Jit.GJcA
import SafeJIT.RV.Jit.Intf.JcDbg

/-! # `jit_compile`: the fixups, `install_code`, the frees and the return -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [GDeps]

theorem pts_any {a : Addr} {n : Nat} {w : BitVec (8 * n)} : ptsN a (.own 1) rwPerm n w ⊢ anyBytes a n := by
  rw [ptsN_eq_bytes]; exact anyBytes_of (bytesOf_length _ _)

theorem any_app {a b : Addr} (n m : Nat) (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ anyBytes b m ⊢ anyBytes a (n + m) := by
  unfold anyBytes
  iintro ⟨⟨%bs, %h1, H1⟩, ⟨%cs, %h2, H2⟩⟩
  iexists bs ++ cs
  isplitr; · ipureintro; simp [h1, h2]
  iapply (bytesQ_append bs cs a).2
  iframe H1; rw [h1, ← hb]; iexact H2

theorem pts_app {a b : Addr} (n m : Nat) {w : BitVec (8 * m)} (hb : b = a + BitVec.ofNat 64 n) :
    anyBytes a n ∗ ptsN b (.own 1) rwPerm m w ⊢ anyBytes a (n + m) := by
  iintro ⟨H1, H2⟩
  ihave H2 := pts_any $$ H2
  iapply any_app n m hb $$ [H1 H2]; iframe H1 H2

theorem any_slots {a : Addr} {k : Nat} : anyBytes a (8 * k) ⊢ slots a k := by
  unfold anyBytes
  iintro ⟨%bs, %hbs, H⟩
  iapply bytes_slots k a bs hbs $$ H

set_option maxHeartbeats 8000000 in
/-- The `struct J` is 60 stack slots again. -/
theorem jJ_raw {j : Addr} {de ep t : Nat} {gs : List Nat} {fl : Bool} :
    (∃ w : BitVec (8 * 8), ptsN j (.own 1) rwPerm 8 w) ∗ (∃ w : BitVec (8 * 8), ptsN (j + 8#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 4), ptsN (j + 16#64) (.own 1) rwPerm 4 w) ∗
    (∃ w : BitVec (8 * 4), ptsN (j + 20#64) (.own 1) rwPerm 4 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 24#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 32#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 4), ptsN (j + 40#64) (.own 1) rwPerm 4 w) ∗
    (∃ w : BitVec (8 * 4), ptsN (j + 44#64) (.own 1) rwPerm 4 w) ∗ jDE j de ep ∗ jGuards j gs t ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 320#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 328#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 336#64) (.own 1) rwPerm 8 w) ∗ jFailed j fl ∗
    (∃ w : BitVec (8 * 1), ptsN (j + 345#64) (.own 1) rwPerm 1 w) ∗ anyBytes (j + 346#64) 2 ∗
    (∃ w : BitVec (8 * 4), ptsN (j + 348#64) (.own 1) rwPerm 4 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 352#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 360#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 4), ptsN (j + 368#64) (.own 1) rwPerm 4 w) ∗
    anyBytes (j + 372#64) 8 ∗ anyBytes (j + 380#64) 4 ∗ anyBytes (j + 384#64) 64 ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 448#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 456#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 8), ptsN (j + 464#64) (.own 1) rwPerm 8 w) ∗
    (∃ w : BitVec (8 * 1), ptsN (j + 472#64) (.own 1) rwPerm 1 w) ∗ anyBytes (j + 473#64) 7 ⊢
      slots j 60 := by
  unfold jDE jGuards jFailed
  iintro ⟨⟨%a0, H0⟩, ⟨%a8, H8⟩, ⟨%a16, H16⟩, ⟨%a20, H20⟩, ⟨%a24, H24⟩, ⟨%a32, H32⟩, ⟨%a40, H40⟩, ⟨%a44, H44⟩,
    ⟨H48, H52⟩, ⟨%vs, %hv, H56, H312, H316⟩, ⟨%a320, H320⟩, ⟨%a328, H328⟩, ⟨%a336, H336⟩, H344,
    ⟨%a345, H345⟩, H346, ⟨%a348, H348⟩, ⟨%a352, H352⟩, ⟨%a360, H360⟩, ⟨%a368, H368⟩, H372, H380, H384,
    ⟨%a448, H448⟩, ⟨%a456, H456⟩, ⟨%a464, H464⟩, ⟨%a472, H472⟩, H473⟩
  ihave H := pts_any $$ H0
  ihave H := pts_app (a := j) (b := j + 8#64) 8 8 (by bv_omega) $$ [H H8]; · iframe H H8
  ihave H := pts_app (a := j) (b := j + 16#64) 16 4 (by bv_omega) $$ [H H16]; · iframe H H16
  ihave H := pts_app (a := j) (b := j + 20#64) 20 4 (by bv_omega) $$ [H H20]; · iframe H H20
  ihave H := pts_app (a := j) (b := j + 24#64) 24 8 (by bv_omega) $$ [H H24]; · iframe H H24
  ihave H := pts_app (a := j) (b := j + 32#64) 32 8 (by bv_omega) $$ [H H32]; · iframe H H32
  ihave H := pts_app (a := j) (b := j + 40#64) 40 4 (by bv_omega) $$ [H H40]; · iframe H H40
  ihave H := pts_app (a := j) (b := j + 44#64) 44 4 (by bv_omega) $$ [H H44]; · iframe H H44
  ihave H := pts_app (a := j) (b := j + 48#64) 48 4 (by bv_omega) $$ [H H48]; · iframe H H48
  ihave H := pts_app (a := j) (b := j + 52#64) 52 4 (by bv_omega) $$ [H H52]; · iframe H H52
  ihave H56 := anyBytes_of (n := 256) (by rw [codeBytes_length, hv.2.1]) $$ H56
  ihave H := any_app (a := j) (b := j + 56#64) 56 256 (by bv_omega) $$ [H H56]; · iframe H H56
  ihave H := pts_app (a := j) (b := j + 312#64) 312 4 (by bv_omega) $$ [H H312]; · iframe H H312
  ihave H := pts_app (a := j) (b := j + 316#64) 316 4 (by bv_omega) $$ [H H316]; · iframe H H316
  ihave H := pts_app (a := j) (b := j + 320#64) 320 8 (by bv_omega) $$ [H H320]; · iframe H H320
  ihave H := pts_app (a := j) (b := j + 328#64) 328 8 (by bv_omega) $$ [H H328]; · iframe H H328
  ihave H := pts_app (a := j) (b := j + 336#64) 336 8 (by bv_omega) $$ [H H336]; · iframe H H336
  ihave H := pts_app (a := j) (b := j + 344#64) 344 1 (by bv_omega) $$ [H H344]; · iframe H H344
  ihave H := pts_app (a := j) (b := j + 345#64) 345 1 (by bv_omega) $$ [H H345]; · iframe H H345
  ihave H := any_app (a := j) (b := j + 346#64) 346 2 (by bv_omega) $$ [H H346]; · iframe H H346
  ihave H := pts_app (a := j) (b := j + 348#64) 348 4 (by bv_omega) $$ [H H348]; · iframe H H348
  ihave H := pts_app (a := j) (b := j + 352#64) 352 8 (by bv_omega) $$ [H H352]; · iframe H H352
  ihave H := pts_app (a := j) (b := j + 360#64) 360 8 (by bv_omega) $$ [H H360]; · iframe H H360
  ihave H := pts_app (a := j) (b := j + 368#64) 368 4 (by bv_omega) $$ [H H368]; · iframe H H368
  ihave H := any_app (a := j) (b := j + 372#64) 372 8 (by bv_omega) $$ [H H372]; · iframe H H372
  ihave H := any_app (a := j) (b := j + 380#64) 380 4 (by bv_omega) $$ [H H380]; · iframe H H380
  ihave H := any_app (a := j) (b := j + 384#64) 384 64 (by bv_omega) $$ [H H384]; · iframe H H384
  ihave H := pts_app (a := j) (b := j + 448#64) 448 8 (by bv_omega) $$ [H H448]; · iframe H H448
  ihave H := pts_app (a := j) (b := j + 456#64) 456 8 (by bv_omega) $$ [H H456]; · iframe H H456
  ihave H := pts_app (a := j) (b := j + 464#64) 464 8 (by bv_omega) $$ [H H464]; · iframe H H464
  ihave H := pts_app (a := j) (b := j + 472#64) 472 1 (by bv_omega) $$ [H H472]; · iframe H H472
  ihave H := any_app (a := j) (b := j + 473#64) 473 7 (by bv_omega) $$ [H H473]; · iframe H H473
  unfold anyBytes
  icases H with ⟨%bs, %hbs, H⟩
  iapply bytes_slots 60 j bs (by simp at hbs; omega) $$ H

theorem ex_ptsF {a : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64} :
    ptsN a dq p 8 w ∗ freeable w ⊢ ∃ w : BitVec (8 * 8), ptsN a dq p 8 w ∗ freeable w := by
  iintro ⟨H, F⟩; iexists w; isplitl [H]; iexact H; iexact F

theorem ex_pts {a : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w : BitVec (8 * n)} :
    ptsN a dq p n w ⊢ ∃ w : BitVec (8 * n), ptsN a dq p n w := by
  iintro H; iexists w; iexact H

/-- The parts of `struct J` that are not freed at the end. -/
abbrev jRest (j fp pl pn : Addr) (de ep t : Nat) (gs : List Nat) (fl : Bool)
    (a16 a20 a40 a44 a348 a368 : BitVec (8 * 4)) (a345 a472 : BitVec (8 * 1)) : IP :=
  iprop(ptsN j (.own 1) rwPerm 8 fp ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 a16 ∗
    ptsN (j + 20#64) (.own 1) rwPerm 4 a20 ∗ ptsN (j + 40#64) (.own 1) rwPerm 4 a40 ∗
    ptsN (j + 44#64) (.own 1) rwPerm 4 a44 ∗ jDE j de ep ∗ jGuards j gs t ∗ jFailed j fl ∗
    ptsN (j + 345#64) (.own 1) rwPerm 1 a345 ∗ anyBytes (j + 346#64) 2 ∗
    ptsN (j + 348#64) (.own 1) rwPerm 4 a348 ∗ ptsN (j + 368#64) (.own 1) rwPerm 4 a368 ∗
    anyBytes (j + 372#64) 8 ∗ anyBytes (j + 380#64) 4 ∗ anyBytes (j + 384#64) 64 ∗
    ptsN (j + 448#64) (.own 1) rwPerm 8 pl ∗ ptsN (j + 456#64) (.own 1) rwPerm 8 pn ∗
    ptsN (j + 472#64) (.own 1) rwPerm 1 a472 ∗ anyBytes (j + 473#64) 7)

theorem jJ_wand {j fp pl pn : Addr} {de ep t : Nat} {gs : List Nat} {fl : Bool}
    {a16 a20 a40 a44 a348 a368 : BitVec (8 * 4)} {a345 a472 : BitVec (8 * 1)} :
    jRest j fp pl pn de ep t gs fl a16 a20 a40 a44 a348 a368 a345 a472 ⊢
      (slots (j + 24#64) 1 -∗ slots (j + 464#64) 1 -∗ slots (j + 8#64) 1 -∗ slots (j + 32#64) 1 -∗ slots (j + 320#64) 1 -∗
        slots (j + 328#64) 1 -∗ slots (j + 336#64) 1 -∗ slots (j + 352#64) 1 -∗ slots (j + 360#64) 1 -∗
        slots j 60) := by
  iintro ⟨H0, H16, H20, H40, H44, HD, HG, HF, H345, H346, H348, H368, H372, H380, H384, H448, H456, H472, H473⟩
    S24 S464 S8 S32 S320 S328 S336 S352 S360
  ihave ⟨S24, -⟩ := slots_succ.1 $$ S24
  ihave ⟨S464, -⟩ := slots_succ.1 $$ S464
  ihave ⟨S8, -⟩ := slots_succ.1 $$ S8
  ihave ⟨S32, -⟩ := slots_succ.1 $$ S32
  ihave ⟨S320, -⟩ := slots_succ.1 $$ S320
  ihave ⟨S328, -⟩ := slots_succ.1 $$ S328
  ihave ⟨S336, -⟩ := slots_succ.1 $$ S336
  ihave ⟨S352, -⟩ := slots_succ.1 $$ S352
  ihave ⟨S360, -⟩ := slots_succ.1 $$ S360
  iapply jJ_raw (de := de) (ep := ep) (t := t) (gs := gs) (fl := fl)
  isplitl [H0]; · iexists _; iexact H0
  isplitl [S8]; · iexact S8
  isplitl [H16]; · iexists _; iexact H16
  isplitl [H20]; · iexists _; iexact H20
  isplitl [S24]; · iexact S24
  isplitl [S32]; · iexact S32
  isplitl [H40]; · iexists _; iexact H40
  isplitl [H44]; · iexists _; iexact H44
  isplitl [HD]; · iexact HD
  isplitl [HG]; · iexact HG
  isplitl [S320]; · iexact S320
  isplitl [S328]; · iexact S328
  isplitl [S336]; · iexact S336
  isplitl [HF]; · iexact HF
  isplitl [H345]; · iexists _; iexact H345
  isplitl [H346]; · iexact H346
  isplitl [H348]; · iexists _; iexact H348
  isplitl [S352]; · iexact S352
  isplitl [S360]; · iexact S360
  isplitl [H368]; · iexists _; iexact H368
  iframe H372 H380 H384 S464 H473
  isplitl [H448]; · iexists _; iexact H448
  isplitl [H456]; · iexists _; iexact H456
  iexists _; iexact H472

theorem jc_frame {S : Addr} {n : Nat} (hn' : n < 2 ^ 60) (hsl : 8 * n ≤ S.toNat) {a b c d g h : BitVec 64} :
    slots (S - BitVec.ofNat 64 (8 * n)) n ∗ slots S 4 ∗ slots (S + 32#64) 60 ∗ slots (S + 512#64) 6 ∗
      ptsN (S + 560#64) (.own 1) rwPerm 8 a ∗ slots (S + 568#64) 2 ∗ ptsN (S + 584#64) (.own 1) rwPerm 8 b ∗
      ptsN (S + 592#64) (.own 1) rwPerm 8 c ∗ ptsN (S + 600#64) (.own 1) rwPerm 8 d ∗
      ptsN (S + 608#64) (.own 1) rwPerm 8 g ∗ ptsN (S + 616#64) (.own 1) rwPerm 8 h ⊢
      slots (S - BitVec.ofNat 64 (8 * n)) (n + 78) := by
  iintro ⟨Hs, H0, H32, H512, H560, H568, H584, H592, H600, H608, H616⟩
  iapply (slots_split (a := S - BitVec.ofNat 64 (8 * n)) (b := S) n 78 (by bv_omega)).2
  iframe Hs
  iapply (slots_split (a := S) (b := S + 32#64) 4 74 (by bv_omega)).2
  iframe H0
  iapply (slots_split (a := S + 32#64) (b := S + 512#64) 60 14 (by bv_omega)).2
  iframe H32
  iapply (slots_split (a := S + 512#64) (b := S + 560#64) 6 8 (by bv_omega)).2
  iframe H512
  iapply slots_succ.2; isplitl [H560]; · iexists _; iexact H560
  iapply (slots_split (a := S + 560#64 + 8) (b := S + 584#64) 2 5 (by bv_omega)).2
  isplitl [H568]; · iapply slots_mv (by bv_omega) $$ H568
  iapply slots_succ.2; isplitl [H584]; · iexists _; iexact H584
  iapply slots_succ.2; isplitl [H592]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H592
  iapply slots_succ.2; isplitl [H600]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H600
  iapply slots_succ.2; isplitl [H608]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H608
  iapply slots_succ.2; isplitl [H616]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H616
  simp only [slots]; iempintro

/-- The registers `compile_pass` may have changed after its entry sequence. -/
abbrev jcL1 : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 28, 29, 30, 31]

/-- The registers `compile_pass` may have changed before its exit sequence. -/
abbrev jcL2 : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 28, 29, 30, 31]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `compile_pass+0x3f4` to the return: the frees, the restores and the return of `s6`. -/
theorem gjc_out {Φ : Byte → IP} {n : Nat} {x y f : Nat → BitVec 64} {S j : Addr} (R : Addr → IP)
    (hn' : n < 2 ^ 60) (hj : j = S + 32#64) (hS : S.toNat % 16 = 0)
    (hSx : S = x 2 - 624#64) (hsl : 8 * n ≤ S.toNat) (hn : 2 ≤ n)
    (y0 : y 0 = 0) (y2 : y 2 = S) (hclT : Clobbers x y jcL2) :
    ⊢ textCode -∗ R (y 22) -∗ allocInv -∗ slots (S - BitVec.ofNat 64 (8 * n)) n -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 24#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 464#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 8#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 32#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 320#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 328#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 336#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 352#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 360#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (slots (j + 24#64) 1 -∗ slots (j + 464#64) 1 -∗ slots (j + 8#64) 1 -∗ slots (j + 32#64) 1 -∗
        slots (j + 320#64) 1 -∗ slots (j + 328#64) 1 -∗ slots (j + 336#64) 1 -∗ slots (j + 352#64) 1 -∗
        slots (j + 360#64) 1 -∗ slots j 60) -∗
      slots S 4 -∗ slots (S + 512#64) 6 -∗ ptsN (S + 560#64) (.own 1) rwPerm 8 (x 22) -∗ slots (S + 568#64) 2 -∗
      ptsN (S + 584#64) (.own 1) rwPerm 8 (x 19) -∗ ptsN (S + 592#64) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (S + 600#64) (.own 1) rwPerm 8 (x 9) -∗ ptsN (S + 608#64) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (S + 616#64) (.own 1) rwPerm 8 (x 1) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ R (x' 10) -∗
        slots (S - BitVec.ofNat 64 (8 * n)) (n + 78) -∗ allocInv -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x3f4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HRr HA Hs ⟨%w1, H1, F1⟩ ⟨%w9, H9, F9⟩ ⟨%w2, H2, F2⟩ ⟨%w3, H3, F3⟩ ⟨%w4, H4, F4⟩ ⟨%w5, H5, F5⟩ ⟨%w6, H6, F6⟩ ⟨%w7, H7, F7⟩ ⟨%w8, H8, F8⟩
    HJ Fs0 Fs512 F560 Fs568 F584 F592 F600 F608 F616 K
  generalize hr : y 22 = r at *
  sl_step Hc with H1
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  sl_regs z1 hz1
  rcarry hz1
  iapply free_any (by rfacts) $$ Hc HA [F1]
  · rfacts; iexact F1
  iintro %u1 %hc1 HA
  rcarry hc1
  try simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc with H9
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  sl_regs z9 hz9
  rcarry hz9
  iapply free_any (by rfacts) $$ Hc HA [F9]
  · rfacts; iexact F9
  iintro %u9 %hc9 HA
  rcarry hc9
  try simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc with H2
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  iapply free_any (by rfacts) $$ Hc HA [F2]
  · rfacts; iexact F2
  iintro %u2 %hc2 HA
  rcarry hc2
  try simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc with H3
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  iapply free_any (by rfacts) $$ Hc HA [F3]
  · rfacts; iexact F3
  iintro %u3 %hc3 HA
  rcarry hc3
  try simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc with H4
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  sl_regs z4 hz4
  rcarry hz4
  iapply free_any (by rfacts) $$ Hc HA [F4]
  · rfacts; iexact F4
  iintro %u4 %hc4 HA
  rcarry hc4
  try simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc with H5
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  sl_regs z5 hz5
  rcarry hz5
  iapply free_any (by rfacts) $$ Hc HA [F5]
  · rfacts; iexact F5
  iintro %u5 %hc5 HA
  rcarry hc5
  try simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc with H6
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  sl_regs z6 hz6
  rcarry hz6
  iapply free_any (by rfacts) $$ Hc HA [F6]
  · rfacts; iexact F6
  iintro %u6 %hc6 HA
  rcarry hc6
  try simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc with H7
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  sl_regs z7 hz7
  rcarry hz7
  iapply free_any (by rfacts) $$ Hc HA [F7]
  · rfacts; iexact F7
  iintro %u7 %hc7 HA
  rcarry hc7
  try simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_step Hc with H8
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  sl_regs z8 hz8
  rcarry hz8
  iapply free_any (by rfacts) $$ Hc HA [F8]
  · rfacts; iexact F8
  iintro %u8 %hc8 HA
  rcarry hc8
  try simp only [BitVec.reduceNot, BitVec.reduceAnd]
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have h2 : z 2 = x 2 := by rfacts; rw [hSx]; bv_omega
  have hret : Clobbers x z callerSaved := by rret
  iapply K $$ %z %hret [HRr] [Hs Fs0 Fs512 F560 Fs568 F584 F592 F600 F608 F616 HJ H1 H9 H2 H3 H4 H5 H6 H7 H8] HA
  · rfacts; try rw [← hr]
    iexact HRr
  iapply jc_frame hn' hsl
  iframe Hs Fs0 Fs512 F560 Fs568 F584 F592 F600 F608 F616
  rw [← hj]
  iapply HJ $$ [H1] [H9] [H2] [H3] [H4] [H5] [H6] [H7] [H8]
  all_goals (iapply slots_succ.2; simp only [slots]; isplitl; · iexists _; iassumption)
  all_goals iempintro

variable [HG : HeapGS] [Holds SafeJIT.Jit.jc_dbg.Stmt] [Holds SafeJIT.Jit.jc_fail.Stmt]

/-- What `jit_compile`'s debugging output needs beyond the generator's world: the runtime context, the
function object, the closing of the world, the globals, the join state and the native stack
`slots (S - 8 (n + k)) k` below the generator's `n` slots. -/
def jcD (e : GEnv) (S : Addr) (n k nj : Nat) : IP :=
  iprop(□ rtCtx e.pm ∗ □ objAt e.fp (.fn e.fi) ∗
    (osIs e.os -∗ stdStreams e.os -∗ errno -∗ allocInv -∗ bytesQ e.fbp (.own 1) rwPerm e.i.fb -∗ rtWorld) ∗
    globalsInv ∗ joinSt nj ∗ slots (S - BitVec.ofNat 64 (8 * (n + k))) k)

/-- The continuation of `compile_pass` (`S` its stack pointer, `n` the slots below its frame, `k` the
slots below those): the loop facts `lf` and the next facts `nf` are given back. -/
abbrev jcK (e : GEnv) (Φ : Byte → IP) (x f : Nat → BitVec 64) (p S : Addr) (n k nj : Nat) : IP :=
  iprop(∀ x' f', ⌜Clobbers x x' callerSaved ∧ FAgS f f'⌝ -∗ jitOk p e.fi (x' 10) -∗
    mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) -∗
    (∃ nf : List (BitVec 64), ⌜nf.length = e.i.fc.len⌝ ∗ mblock e.nfp (8 * nf.length) (wordsBytes nf)) -∗
    slots (S - BitVec.ofNat 64 (8 * n)) (n + 78) -∗ slots (S - BitVec.ofNat 64 (8 * (n + k))) k -∗
    rtWorld -∗ globalsInv -∗ joinSt nj -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f'⟩) {{ Φ }})

omit HG in
theorem jd_genFixups_len (fs : List (Nat × Nat)) (i : JIn) (s : JS) :
    (exec (genFixups fs) i s).2.buf.length = s.buf.length := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨a, t⟩ := f
    rw [gf_genFixups_cons, ih]
    split
    · rfl
    · simp only [patchTo_len]

omit HG in
/-- A `pc_map` entry that is set is the start of the code of a reachable instruction. -/
theorem jd_compile_pcMap_le (i : JIn) {t : Nat} (ht : t < i.fc.len) {v : Int}
    (hv : (compile i).pcMap[t]? = some v) (h0 : 0 ≤ v) :
    v ≤ (compile i).buf.length ∧ 0 ≤ i.fc.depthAt t := by
  obtain ⟨bb, fl, hge⟩ := gf_genFixups_eq (loopEnd i).fix i (loopEnd i)
  have hPM : (compile i).pcMap = (loopEnd i).pcMap := by rw [compile_eq, hge]
  have hB : (compile i).buf.length = (loopEnd i).buf.length := by rw [compile_eq, jd_genFixups_len]
  rw [hPM] at hv
  obtain ⟨v', hv', -, hm⟩ := loopEnd_pcMap i ht
  rw [hv] at hv'; cases hv'
  obtain ⟨m, -, hd, hvm⟩ := hm h0
  refine ⟨?_, hd⟩
  rw [hB, hvm]
  exact_mod_cast (loopEnd_fixC i m).2.1.length_le

omit HG in
theorem jd_regs {x y y' : Nat → BitVec 64} (h : Clobbers x y jcL1) (hd : JdK y y') :
    Clobbers x y' jcL2 ∧ y' 0 = y 0 ∧ y' 2 = y 2 := by
  refine ⟨fun r hr => ?_, hd 0 (by decide) (by decide), hd 2 (by decide) (by decide)⟩
  simp only [jcL2, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true, and_true] at hr
  rw [hd r (by simp only [callerSaved, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true,
      and_true]; omega)
    (by simp only [List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true, and_true]; omega)]
  exact h r (by
    simp only [jcL1, List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true, and_true]; omega)

theorem jd_alloc : rtWorld ⊢ allocInv ∗ (allocInv -∗ rtWorld) := by
  unfold rtWorld
  iintro ⟨%os, Hos, HS, He, HA, HR⟩
  isplitl [HA]; · iexact HA
  iintro HA; iexists os; iframe

omit HG in
theorem jd_join {S : Addr} {n k : Nat} (h : 8 * (n + k) ≤ S.toNat) :
    slots (S - BitVec.ofNat 64 (8 * (n + k))) (n + k) ⊣⊢
      slots (S - BitVec.ofNat 64 (8 * (n + k))) k ∗ slots (S - BitVec.ofNat 64 (8 * n)) n := by
  have := slots_split (a := S - BitVec.ofNat 64 (8 * (n + k))) (b := S - BitVec.ofNat 64 (8 * n)) k n
    (by first | bv_omega | (apply BitVec.eq_of_toNat_eq; simp; omega))
  rwa [Nat.add_comm k n] at this

set_option hygiene false in
/-- `gjc_fin`: the parts of the world that are freed or kept, without `install_code`. -/
macro "jc_prep" fl:term:max : tactic => `(tactic| (
  unfold jFix jTypes jPcMap jBuf
  icases HX with ⟨%fxP, %fcap, %frest, -, Hf32, Hf40, Hf44, Hfo⟩
  icases HT with ⟨%ps, %pq, %pl, -, H320, H328, H336, Hm1, Hm2, Hm3⟩
  icases HPm with ⟨%pmA, Hp24, Hpmb⟩
  icases HJ with ⟨%b, %cap, %rest, -, Hb8, Hb16, Hb20, Hbob⟩
  ihave F1 := mblock_freeable $$ Hpmb
  ihave F2 := oldBlk_freeable $$ Hbob
  ihave F3 := oldBlk_freeable $$ Hfo
  ihave F4 := mblock_freeable $$ Hm1
  ihave F5 := mblock_freeable $$ Hm2
  ihave F6 := mblock_freeable $$ Hm3
  ihave HJw := jJ_wand (j := e.j) (fp := e.fp) (fl := $fl) $$
    [Hfn Hb16 Hb20 Hf40 Hf44 HD HGd HF H345 HP1 H348 H368 H372 HP2 H384 Hpl Hpn Hfl HP3]
  · unfold jRest; iframe Hfn Hb16 Hb20 Hf40 Hf44 HD HGd H345 HP1 H348 H368 H372 HP2 H384 Hpl Hpn Hfl HP3
    unfold jFailed; first | iexact HF | (simp only [Bool.false_eq_true, if_false, if_true, ↓reduceIte]; iexact HF)))

set_option hygiene false in
/-- `gjc_fin` from `+0x3f0` after `jc_prep`: `s6 = NULL`, the frees and the return. -/
macro "jc_noins" : tactic => `(tactic| (
  sl_step Hc
  sl_regs z0 hz0
  rcarry hz0
  iapply gjc_out (R := fun a => iprop(jitOk p e.fi a)) (j := e.j) (Φ := Φ) (f := f) hn' hj hS hSx (by omega)
    (by omega) (by rfacts) (by rfacts) (Clobbers.mono hclT (by decide)) $$ Hc [] HA Hs [Hp24 F1] [Hph F9]
    [Hb8 F2] [Hf32 F3] [H320 F4] [H328 F5] [H336 F6] [H352 F7] [H360 F8]
    HJw Fs0 Fs512 F560 Fs568 F584 F592 F600 F608 F616
  · unfold jitOk; ileft; ipureintro; rfacts
  · iexists _; iframe Hp24 F1
  · iexists _; iframe Hph F9
  · iexists _; iframe Hb8 F2
  · iexists _; iframe Hf32 F3
  · iexists _; iframe H320 F4
  · iexists _; iframe H328 F5
  · iexists _; iframe H336 F6
  · iexists _; iframe H352 F7
  · iexists _; iframe H360 F8
  iintro %x' %hc HR' Hsl HA
  unfold jcK
  iapply K $$ %x' %f %⟨hc, fun _ _ _ _ => rfl⟩ HR' Ml HNF Hsl Hk [Hcl Hos HS He HA HB] Hg Hjn
  iapply Hcl $$ Hos HS He HA HB))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `compile_pass+0x14c` to the return (`s2 = ins`, the `install` flag). -/
theorem gjc_fin {e : GEnv} {Φ : Byte → IP} {n k nj : Nat} {x y f : Nat → BitVec 64} {S p : Addr}
    {b12 b13 : BitVec 8} {ins : BitVec 64}
    (hn : 90 ≤ n) (hn' : n < 2 ^ 60) (hj : e.j = S + 32#64) (hS : S.toNat % 16 = 0)
    (hSx : S = x 2 - 624#64) (hsl : 8 * (n + k) ≤ S.toNat) (hkd : diW nj ≤ n + k)
    (y0 : y 0 = 0) (y3 : y 3 = gpAddr) (y2 : y 2 = S) (y9 : y 9 = e.fp) (y18 : y 18 = ins)
    (hclT : Clobbers x y jcL1)
    (hwf : e.fi.fc.CodeWF)
    (hji : (compile e.i).failed = false → 4 * (compile e.i).buf.length < 2 ^ 31 → jitIn e.fi e.i) :
    ⊢ gP e Φ -∗ □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, b12⟩) -∗
      □ ((&opt#64 + 13#64) ↦ₘ{.discard} ⟨rwPerm, b13⟩) -∗ jcD e S n k nj -∗ gW e n S (loopEnd e.i) -∗
      slots S 4 -∗ anyBytes (e.j + 346#64) 2 -∗ anyBytes (e.j + 380#64) 4 -∗ anyBytes (e.j + 473#64) 7 -∗
      slots (S + 512#64) 6 -∗ ptsN (S + 560#64) (.own 1) rwPerm 8 (x 22) -∗ slots (S + 568#64) 2 -∗
      ptsN (S + 584#64) (.own 1) rwPerm 8 (x 19) -∗ ptsN (S + 592#64) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (S + 600#64) (.own 1) rwPerm 8 (x 9) -∗ ptsN (S + 608#64) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (S + 616#64) (.own 1) rwPerm 8 (x 1) -∗ jcK e Φ x f p S n k nj -∗
      WP (AExpr.run ⟨&compile_pass+0x14c#64, y, f⟩) {{ Φ }} := by
  unfold jcD
  iintro #HP #O12 #O13 ⟨#HC, #Ho, Hcl, Hg, Hjn, Hk⟩ HW Fs0 HP1 HP2 HP3 Fs512 F560 Fs568 F584 F592 F600 F608 F616 K
  have hk166 : 166 ≤ n + k := by unfold diW tsW at hkd; omega
  ihave #HP' := HP
  unfold gP
  icases HP' with ⟨Hc, HR, HΦ, Hfi⟩
  ihave #Hl := gRo_len $$ Hfi
  have hfc := e.hfc
  have hwf' : e.i.fc.CodeWF := hfc ▸ hwf
  obtain ⟨hx1, hx2, hx3, hx4⟩ := loopEnd_exit hwf'
  sl_steps Hc
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have hc : GC e z := ⟨by assumption, by assumption, by rfacts; exact hS, by rfacts; exact hj.symm⟩
  have W := w_applyFixups (Φ := Φ) (f := f) (s := loopEnd e.i) (by omega) hn' hc hx1 hx2 hx3 hx4
  unfold GSpec at W
  iapply W $$ [] [HW]
  · unfold gP; iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [← compile_eq]
  unfold gW gR jCore
  icases HW with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HGd, HT, HV⟩, HX, Hfn, HM, HD, HB, %hTL⟩
  unfold jMaps jLoop
  icases HM with ⟨HPm, %ph, %nf, %fl9, %hL, Hpl, Ml, Hpn, Mn, Hph, Mh, Hfl⟩
  ihave F9 := mblock_freeable $$ Mh
  ihave HNF : (∃ nf : List (BitVec 64), ⌜nf.length = e.i.fc.len⌝ ∗ mblock e.nfp (8 * nf.length) (wordsBytes nf))
    $$ [Mn]
  · iexists nf; iframe Mn; ipureintro; exact hL.2.1
  unfold jVirt
  icases HV with ⟨%pk, %pa, %hvi, H345, H348, H352, H360, Mk, Ma, H368, H372, H384⟩
  generalize (if (compile e.i).virt = true then 1 else 0 : BitVec (8 * 1)) = v345
  ihave F7 := mblock_freeable $$ Mk
  ihave F8 := mblock_freeable $$ Ma
  ihave H372 := anyBytes_of (n := 8) (by simp [hvi.2.2.1]) $$ H372
  ihave H384 := anyBytes_of (n := 64) (by rw [wordsBytes_length, hvi.2.2.2.1]) $$ H384
  unfold jFailed
  sl_step Hc with HF
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  cases hfl : (compile e.i).failed
  · simp only [Bool.false_eq_true, if_false]
    split
    · rename_i hh; exact absurd (by decide) hh
    sl_step Hc
    sl_cases c
    · jc_prep false
      jc_noins
    ihave #Hfr := (show gRo e ⊢ fnRo e.fp e.fi by unfold gRo; iintro ⟨H, -⟩; iexact H) $$ Hfi
    ihave %hbnd := fnRo_bnd $$ Hfr
    unfold jFix jTypes jPcMap jBuf
    icases HX with ⟨%fxP, %fcap, %frest, -, Hf32, Hf40, Hf44, Hfo⟩
    icases HT with ⟨%ps, %pq, %pl, -, H320, H328, H336, Hm1, Hm2, Hm3⟩
    icases HPm with ⟨%pmA, Hp24, Hpmb⟩
    icases HJ with ⟨%b, %cap, %rest, %hbuf, Hb8, Hb16, Hb20, Hbob⟩
    have hC := compile_buf_pos e.i
    icases Hbob with (%hb0 | Hbob)
    · obtain ⟨-, h0⟩ := hb0
      have := hbuf.2.2.2; rw [h0] at this; simp at this; omega
    icases mblock_eq.1 $$ Hbob with ⟨%hbm, Hbh, Hbp, Hbytes⟩
    icases mblock_eq.1 $$ Hpmb with ⟨%hpm, Hph, Hpp, Hpmbytes⟩
    obtain ⟨bb, fl, hge⟩ := gf_genFixups_eq (loopEnd e.i).fix e.i (loopEnd e.i)
    have hPM : (compile e.i).pcMap = (loopEnd e.i).pcMap := by rw [compile_eq, hge]
    have hlen : (loopEnd e.i).pcMap.length = e.i.fc.len := by rw [loopEnd_eq]; exact (traj_pcMapOK e.i _).1
    have hP : (compile e.i).pcMap.length = e.fi.fc.len := by rw [hPM, hlen, hfc]
    ihave ⟨Hs, Hs24⟩ := (slots_split_top (a := S - BitVec.ofNat 64 (8 * n)) (b := S - 192#64) (k := n) 24 (by omega)
      (by apply BitVec.eq_of_toNat_eq; simp; omega)).1 $$ Hs
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    iapply w_installCode (Φ := Φ) (f := f) (os := e.os) (pr := e.pm) (j := e.j) (fp := e.fp)
      (C := (compile e.i).buf) (rest := rest) (P := (compile e.i).pcMap) (n := e.fi.fc.len)
      (by rfacts) (by rfacts) (by rfacts; exact hS) (by rfacts; omega) (by rfacts; exact hj.symm) e.hj e.hpm
      (by have := e.hfp; omega) (by omega) hC hbuf.2.2.1 hP hbnd.1 (by omega) (by rw [hPM]; exact hx1)
      $$ Hc HR HΦ Hl [Hs24] Hos HS He HA Hfn Hb8 Hb16 Hp24 Hbytes Hpmbytes
    · rfacts; iexact Hs24
    iintro %y' %hcl' HIc Hs24 Hos HS He HA Hfn Hb8 Hb16 Hp24 Hbytes Hpmbytes
    rcarry hcl'
    generalize hr : y' 10 = r at *
    simp only [BitVec.reduceNot, BitVec.reduceAnd]
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    have hsz := compile_size_lt e.i (by rw [hfc]; omega) (by rw [hfc]; omega)
    ihave #HIr : (jcRes r (compile e.i).buf ∗ jitOk p e.fi r) $$ [HIc]
    · unfold icRes
      icases HIc with (%hz0 | ⟨%mem, %tab, %⟨hm8, ht4, hm4⟩, #Hj, #Htab, #Hcode, #Hrd, #Hpc⟩)
      · isplitl []
        · unfold jcRes; ileft; ipureintro; exact hz0
        · unfold jitOk; ileft; ipureintro; exact hz0
      isplitl []
      · unfold jcRes; iright; iexists mem
        isplitr; · ipureintro; exact ⟨hm8, hm4⟩
        isplitr; · iexact Hj
        iexact Hrd
      unfold jitOk; iright; rw [jitCode_rv]; iexists e.i, mem, tab
      isplitr; · ipureintro; exact ⟨hji hfl hsz, hm8, ht4⟩
      isplitr; · iexact Hj
      isplitr; · iexact Htab
      isplitr; · iexact Hcode
      imodintro; iintro %pc %hpc
      unfold jcMap
      ihave H := Hpc $$ %pc %hpc
      unfold icOff at *; iexact H
    icases HIr with ⟨#HJR, #RR⟩
    ihave Hs24 := slots_mv (b := S - 192#64) (by rfacts) $$ Hs24
    ihave Hs := (slots_split_top (a := S - BitVec.ofNat 64 (8 * n)) (b := S - 192#64) (k := n) 24 (by omega)
      (by apply BitVec.eq_of_toNat_eq; simp; omega)).2 $$ [Hs Hs24]
    · iframe Hs Hs24
    ihave Hst := (jd_join hsl).2 $$ [Hk Hs]
    · iframe Hk Hs
    ihave HWr := Hcl $$ Hos HS He HA HB
    unfold jGuards
    icases HGd with ⟨%vs, %hv, Hg56, Hg312, Hg316⟩
    ihave Hfn := ptsN_mv (b := S + 32#64) hj $$ Hfn
    ihave Hb16 := ptsN_mv (b := S + 48#64) (by rw [hj]; bv_omega) $$ Hb16
    ihave Hp24 := ptsN_mv (b := S + 56#64) (by rw [hj]; bv_omega) $$ Hp24
    ihave Hg316 := ptsN_mv (b := S + 348#64) (by rw [hj]; bv_omega) $$ Hg316
    have hPv : ∀ (t : Nat) (v : Int), (compile e.i).pcMap[t]? = some v → 0 ≤ v →
        v ≤ (compile e.i).buf.length ∧ 0 ≤ e.fi.fc.depthAt t := fun t v ht h0 => by
      have htl : t < e.i.fc.len := by rw [hfc, ← hP]; exact (List.getElem?_eq_some_iff.1 ht).1
      rw [← hfc]; exact jd_compile_pcMap_le e.i htl ht h0
    ihave #O12' : □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, b12⟩) $$ []
    · rw [show (&opt#64 + 12#64 : BitVec 64) = 1073873268#64 by bv_omega]; iexact O12
    ihave #O13' : □ ((&opt#64 + 13#64) ↦ₘ{.discard} ⟨rwPerm, b13⟩) $$ []
    · rw [show (&opt#64 + 13#64 : BitVec 64) = 1073873269#64 by bv_omega]; iexact O13
    iapply jc_dbg (y := z2) (f := f) (Φ := Φ) (pr := e.pm) (S := S) (fp := e.fp) (pmA := pmA) (fi := e.fi) (C := (compile e.i).buf) (P := (compile e.i).pcMap) (K := n + k) (nj := nj)
      (r := r) (by rfacts) (by rfacts) (by rfacts) (by rfacts <;> rfl) (by rfacts) (by rfacts) hS hsl hkd e.hpm
      hbuf.2.2.1 (by omega) hP hPv (by rw [hPM]; exact hx1)
      $$ Hc HC HΦ Ho O12' O13' HJR Fs0 Hfn Hb16 Hp24 Hpmbytes Hg316 Fs512 Fs568 Hst HWr Hg Hjn
    iintro %w3 %f3 %⟨hjd, h22, hfa⟩ Fs0 Hfn Hb16 Hp24 Hpmbytes Hg316 Fs512 Fs568 Hst HWr Hg Hjn
    obtain ⟨hcl2, h30, h32⟩ := jd_regs hclT hjd
    ihave Hfn := ptsN_mv (b := e.j) hj.symm $$ Hfn
    ihave Hb16 := ptsN_mv (b := e.j + 16#64) (by rw [hj]; bv_omega) $$ Hb16
    ihave Hp24 := ptsN_mv (b := e.j + 24#64) (by rw [hj]; bv_omega) $$ Hp24
    ihave Hg316 := ptsN_mv (b := e.j + 316#64) (by rw [hj]; bv_omega) $$ Hg316
    ihave F1 := mblock_freeable $$ [Hph Hpp Hpmbytes]
    · iapply mblock_eq.2; isplitr; · ipureintro; exact hpm
      isplitl [Hph]; iexact Hph; isplitl [Hpp]; iexact Hpp; iexact Hpmbytes
    ihave F2 := mblock_freeable $$ [Hbh Hbp Hbytes]
    · iapply mblock_eq.2; isplitr; · ipureintro; exact hbm
      isplitl [Hbh]; iexact Hbh; isplitl [Hbp]; iexact Hbp; iexact Hbytes
    ihave F3 := oldBlk_freeable $$ Hfo
    ihave F4 := mblock_freeable $$ Hm1
    ihave F5 := mblock_freeable $$ Hm2
    ihave F6 := mblock_freeable $$ Hm3
    ihave HJw := jJ_wand (j := e.j) (fp := e.fp) (fl := false) $$ [Hfn Hb16 Hb20 Hf40 Hf44 HD Hg56 Hg312 Hg316 HF H345 HP1 H348 H368 H372 HP2 H384 Hpl Hpn Hfl HP3]
    · unfold jRest
      isplitl [Hfn]; · iexact Hfn
      isplitl [Hb16]; · iexact Hb16
      isplitl [Hb20]; · iexact Hb20
      isplitl [Hf40]; · iexact Hf40
      isplitl [Hf44]; · iexact Hf44
      isplitl [HD]; · iexact HD
      isplitl [Hg56 Hg312 Hg316]
      · unfold jGuards; iexists vs; isplitr; · ipureintro; exact hv
        isplitl [Hg56]; · iexact Hg56
        isplitl [Hg312]; · iexact Hg312
        iexact Hg316
      isplitl [HF]
      · unfold jFailed; simp only [Bool.false_eq_true, if_false]; iexact HF
      iframe H345 HP1 H348 H368 H372 HP2 H384 Hpl Hpn Hfl HP3
    ihave ⟨Hk, Hs⟩ := (jd_join hsl).1 $$ Hst
    ihave ⟨HA, HAc⟩ := jd_alloc $$ HWr
    iapply gjc_out (R := fun a => iprop(jitOk p e.fi a)) (j := e.j) (Φ := Φ) (f := f3) hn' hj hS hSx (by omega)
      (by omega) (by rw [h30]; rfacts) (by rw [h32]; rfacts) hcl2 $$ Hc [RR] HA Hs [Hp24 F1] [Hph F9] [Hb8 F2]
      [Hf32 F3] [H320 F4] [H328 F5] [H336 F6] [H352 F7] [H360 F8] HJw Fs0 Fs512 F560 Fs568 F584 F592 F600 F608 F616
    · rw [h22]; iexact RR
    · iexists _; iframe Hp24 F1
    · iexists _; iframe Hph F9
    · iexists _; iframe Hb8 F2
    · iexists _; iframe Hf32 F3
    · iexists _; iframe H320 F4
    · iexists _; iframe H328 F5
    · iexists _; iframe H336 F6
    · iexists _; iframe H352 F7
    · iexists _; iframe H360 F8
    iintro %x' %hc HR' Hsl HA
    unfold jcK
    iapply K $$ %x' %f3 %⟨hc, hfa⟩ HR' Ml HNF Hsl Hk [HAc HA] Hg Hjn
    iapply HAc $$ HA
  · simp only [if_true]
    try rw [if_pos (by decide)]
    jc_prep true
    sl_step Hc
    sl_cases c2
    · sl_regs z hz
      rcarry hz
      ihave HWr := Hcl $$ Hos HS He HA HB
      ihave Hst := (jd_join hsl).2 $$ [Hk Hs]
      · iframe Hk Hs
      ihave #O12' : □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, b12⟩) $$ []
      · rw [show (&opt#64 + 12#64 : BitVec 64) = 1073873268#64 by bv_omega]; iexact O12
      iapply jc_fail (y := z) (f := f) (Φ := Φ) (pr := e.pm) (S := S) (fp := e.fp) (fi := e.fi) (K := n + k) (by rfacts) (by rfacts) (by rfacts) (by rfacts) hS hsl
        (by omega) e.hpm $$ Hc HC Ho O12' Hst HWr
      iintro %w3 %f3 %⟨hjd, h22, hfa⟩ Hst HWr
      obtain ⟨hcl2, h30, h32⟩ := jd_regs hclT hjd
      ihave ⟨Hk, Hs⟩ := (jd_join hsl).1 $$ Hst
      ihave ⟨HA, HAc⟩ := jd_alloc $$ HWr
      iapply gjc_out (R := fun a => iprop(jitOk p e.fi a)) (j := e.j) (Φ := Φ) (f := f3) hn' hj hS hSx (by omega)
        (by omega) (by rw [h30]; rfacts) (by rw [h32]; rfacts) hcl2 $$ Hc [] HA Hs [Hp24 F1] [Hph F9] [Hb8 F2]
        [Hf32 F3] [H320 F4] [H328 F5] [H336 F6] [H352 F7] [H360 F8]
        HJw Fs0 Fs512 F560 Fs568 F584 F592 F600 F608 F616
      · unfold jitOk; ileft; ipureintro; exact h22
      · iexists _; iframe Hp24 F1
      · iexists _; iframe Hph F9
      · iexists _; iframe Hb8 F2
      · iexists _; iframe Hf32 F3
      · iexists _; iframe H320 F4
      · iexists _; iframe H328 F5
      · iexists _; iframe H336 F6
      · iexists _; iframe H352 F7
      · iexists _; iframe H360 F8
      iintro %x' %hc HR' Hsl HA
      unfold jcK
      iapply K $$ %x' %f3 %⟨hc, hfa⟩ HR' Ml HNF Hsl Hk [HAc HA] Hg Hjn
      iapply HAc $$ HA
    · jc_noins

end
end SafeJIT.Jit
