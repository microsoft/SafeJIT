import SafeJIT.Jit.GJcA

/-! # `jit_compile`: the fixups, `install_code`, the frees and the return -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [GDeps]

/-- The continuation of `jit_compile` (`S` its stack pointer, `n` the slots below its frame). -/
abbrev jcK (e : GEnv) (Φ : Byte → IP) (x f : Nat → BitVec 64) (p S : Addr) (n : Nat) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ jitOk p e.fi (x' 10) -∗
    slots (S - BitVec.ofNat 64 (8 * n)) (n + 62) -∗ osIs e.os -∗ stdStreams e.os -∗ errno -∗ allocInv -∗
    bytesQ e.fbp (.own 1) rwPerm e.i.fb -∗ WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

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

set_option maxHeartbeats 4000000 in
/-- The `struct J` is 44 stack slots again. -/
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
    (∃ w : BitVec (8 * 8), ptsN (j + 336#64) (.own 1) rwPerm 8 w) ∗ jFailed j fl ∗ anyBytes (j + 345#64) 7 ⊢
      slots j 44 := by
  unfold jDE jGuards jFailed
  iintro ⟨⟨%a0, H0⟩, ⟨%a8, H8⟩, ⟨%a16, H16⟩, ⟨%a20, H20⟩, ⟨%a24, H24⟩, ⟨%a32, H32⟩, ⟨%a40, H40⟩, ⟨%a44, H44⟩,
    ⟨H48, H52⟩, ⟨%vs, %hv, H56, H312, H316⟩, ⟨%a320, H320⟩, ⟨%a328, H328⟩, ⟨%a336, H336⟩, H344, H345⟩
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
  ihave H := any_app (a := j) (b := j + 345#64) 345 7 (by bv_omega) $$ [H H345]; · iframe H H345
  unfold anyBytes
  icases H with ⟨%bs, %hbs, H⟩
  iapply bytes_slots 44 j bs (by simp at hbs; omega) $$ H

theorem ex_ptsF {a : Addr} {dq : DFrac} {p : Perm} {w : BitVec 64} :
    ptsN a dq p 8 w ∗ freeable w ⊢ ∃ w : BitVec (8 * 8), ptsN a dq p 8 w ∗ freeable w := by
  iintro ⟨H, F⟩; iexists w; isplitl [H]; iexact H; iexact F

theorem ex_pts {a : Addr} {dq : DFrac} {p : Perm} {n : Nat} {w : BitVec (8 * n)} :
    ptsN a dq p n w ⊢ ∃ w : BitVec (8 * n), ptsN a dq p n w := by
  iintro H; iexists w; iexact H

theorem jJ_wand {j fp : Addr} {de ep t : Nat} {gs : List Nat} {fl : Bool} {a16 a20 a40 a44 : BitVec (8 * 4)} :
    ptsN j (.own 1) rwPerm 8 fp ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 a16 ∗ ptsN (j + 20#64) (.own 1) rwPerm 4 a20 ∗
      ptsN (j + 40#64) (.own 1) rwPerm 4 a40 ∗ ptsN (j + 44#64) (.own 1) rwPerm 4 a44 ∗ jDE j de ep ∗
      jGuards j gs t ∗ jFailed j fl ∗ anyBytes (j + 345#64) 7 ⊢
      (slots (j + 24#64) 1 -∗ slots (j + 8#64) 1 -∗ slots (j + 32#64) 1 -∗ slots (j + 320#64) 1 -∗
        slots (j + 328#64) 1 -∗ slots (j + 336#64) 1 -∗ slots j 44) := by
  iintro ⟨H0, H16, H20, H40, H44, HD, HG, HF, HR⟩ S24 S8 S32 S320 S328 S336
  ihave ⟨S24, -⟩ := slots_succ.1 $$ S24
  ihave ⟨S8, -⟩ := slots_succ.1 $$ S8
  ihave ⟨S32, -⟩ := slots_succ.1 $$ S32
  ihave ⟨S320, -⟩ := slots_succ.1 $$ S320
  ihave ⟨S328, -⟩ := slots_succ.1 $$ S328
  ihave ⟨S336, -⟩ := slots_succ.1 $$ S336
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
  iexact HR

theorem jc_frame {S : Addr} {n : Nat} (hn' : n < 2 ^ 60) (hsl : 8 * n ≤ S.toNat) {a b c d : BitVec 64} :
    slots (S - BitVec.ofNat 64 (8 * n)) n ∗ slots S 4 ∗ slots (S + 32#64) 44 ∗ slots (S + 384#64) 6 ∗
      ptsN (S + 432#64) (.own 1) rwPerm 8 a ∗ slots (S + 440#64) 4 ∗ ptsN (S + 472#64) (.own 1) rwPerm 8 b ∗
      ptsN (S + 480#64) (.own 1) rwPerm 8 c ∗ ptsN (S + 488#64) (.own 1) rwPerm 8 d ⊢
      slots (S - BitVec.ofNat 64 (8 * n)) (n + 62) := by
  iintro ⟨Hs, H0, H32, H384, H432, H440, H472, H480, H488⟩
  iapply (slots_split (a := S - BitVec.ofNat 64 (8 * n)) (b := S) n 62 (by bv_omega)).2
  iframe Hs
  iapply (slots_split (a := S) (b := S + 32#64) 4 58 (by bv_omega)).2
  iframe H0
  iapply (slots_split (a := S + 32#64) (b := S + 384#64) 44 14 (by bv_omega)).2
  iframe H32
  iapply (slots_split (a := S + 384#64) (b := S + 432#64) 6 8 (by bv_omega)).2
  iframe H384
  iapply slots_succ.2; isplitl [H432]; · iexists _; iexact H432
  iapply (slots_split (a := S + 432#64 + 8) (b := S + 472#64) 4 3 (by bv_omega)).2
  isplitl [H440]; · iapply slots_mv (by bv_omega) $$ H440
  iapply slots_succ.2; isplitl [H472]; · iexists _; iexact H472
  iapply slots_succ.2; isplitl [H480]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H480
  iapply slots_succ.2; isplitl [H488]; · iexists _; iapply ptsN_mv (by bv_omega) $$ H488
  simp only [slots]; iempintro

/-- The registers `jit_compile` may have changed before its exit sequence. -/
abbrev jcL2 : List Nat := [1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 28, 29, 30, 31]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `jit_compile+0xe4` to the return: the frees, the restores and the return of `s6`. -/
theorem gjc_out {Φ : Byte → IP} {n : Nat} {x y f : Nat → BitVec 64} {S j : Addr} (R : Addr → IP)
    (hn' : n < 2 ^ 60) (hj : j = S + 32#64) (hS : S.toNat % 16 = 0)
    (hSx : S = x 2 - 496#64) (hsl : 8 * n ≤ S.toNat) (hn : 2 ≤ n)
    (y0 : y 0 = 0) (y2 : y 2 = S) (hclT : Clobbers x y jcL2) :
    ⊢ textCode -∗ R (y 22) -∗ allocInv -∗ slots (S - BitVec.ofNat 64 (8 * n)) n -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 24#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 8#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 32#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 320#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 328#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (∃ w : BitVec (8 * 8), ptsN (j + 336#64) (.own 1) rwPerm 8 w ∗ freeable w) -∗
      (slots (j + 24#64) 1 -∗ slots (j + 8#64) 1 -∗ slots (j + 32#64) 1 -∗ slots (j + 320#64) 1 -∗
        slots (j + 328#64) 1 -∗ slots (j + 336#64) 1 -∗ slots j 44) -∗
      slots S 4 -∗ slots (S + 384#64) 6 -∗
      ptsN (S + 432#64) (.own 1) rwPerm 8 (x 22) -∗ slots (S + 440#64) 4 -∗
      ptsN (S + 472#64) (.own 1) rwPerm 8 (x 9) -∗ ptsN (S + 480#64) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (S + 488#64) (.own 1) rwPerm 8 (x 1) -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ R (x' 10) -∗
        slots (S - BitVec.ofNat 64 (8 * n)) (n + 62) -∗ allocInv -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0xe4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HRr HA Hs ⟨%w1, H1, F1⟩ ⟨%w2, H2, F2⟩ ⟨%w3, H3, F3⟩ ⟨%w4, H4, F4⟩ ⟨%w5, H5, F5⟩ ⟨%w6, H6, F6⟩
    HJ Fs0 Fs384 F432 Fs440 F472 F480 F488 K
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
  sl_steps Hc
  all_goals try (rfacts; bv_omega)
  sl_step Hc
  sl_regs z hz
  rcarry hz
  have h2 : z 2 = x 2 := by rfacts; rw [hSx]; bv_omega
  have hret : Clobbers x z callerSaved := by rret
  iapply K $$ %z %hret [HRr] [Hs Fs0 Fs384 Fs440 F488 F480 F472 F432 HJ H1 H2 H3 H4 H5 H6] HA
  · rfacts; try rw [← hr]
    iexact HRr
  iapply jc_frame hn' hsl
  iframe Hs Fs0 Fs384 Fs440 F488 F480 F472 F432
  rw [← hj]
  iapply HJ $$ [H1] [H2] [H3] [H4] [H5] [H6]
  all_goals (iapply slots_succ.2; simp only [slots]; isplitl; · iexists _; iassumption)
  all_goals iempintro

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `jit_compile+0xac` to the return. -/
theorem gjc_fin {e : GEnv} {Φ : Byte → IP} {n : Nat} {x y f : Nat → BitVec 64} {S p : Addr}
    (hn : 88 ≤ n) (hn' : n < 2 ^ 60) (hj : e.j = S + 32#64) (hS : S.toNat % 16 = 0)
    (hSx : S = x 2 - 496#64) (hsl : 8 * n ≤ S.toNat)
    (y0 : y 0 = 0) (y3 : y 3 = gpAddr) (y2 : y 2 = S) (y9 : y 9 = e.fp) (hclT : Clobbers x y jcL)
    (hwf : e.fi.fc.CodeWF)
    (hji : (compile e.i).failed = false → 4 * (compile e.i).buf.length < 2 ^ 31 → jitIn e.fi e.i) :
    ⊢ gP e Φ -∗ □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩) -∗
      □ ((&opt#64 + 13#64) ↦ₘ{.discard} ⟨rwPerm, 0⟩) -∗ gW e n S (loopEnd e.i) -∗
      slots S 4 -∗ anyBytes (e.j + 345#64) 7 -∗ slots (S + 384#64) 6 -∗
      ptsN (S + 432#64) (.own 1) rwPerm 8 (x 22) -∗ slots (S + 440#64) 4 -∗
      ptsN (S + 472#64) (.own 1) rwPerm 8 (x 9) -∗ ptsN (S + 480#64) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (S + 488#64) (.own 1) rwPerm 8 (x 1) -∗ jcK e Φ x f p S n -∗
      WP (AExpr.run ⟨&jit_compile+0xac#64, y, f⟩) {{ Φ }} := by
  iintro #HP #O12 #O13 HW Fs0 HJr Fs384 F432 Fs440 F472 F480 F488 K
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
  unfold jFailed
  sl_step Hc with HF
  all_goals try (rfacts; rw [hj]; bv_omega)
  sl_step Hc
  cases hfl : (compile e.i).failed
  · simp only [Bool.false_eq_true, if_false]
    split
    · rename_i hh; exact absurd (by decide) hh
    ihave #Hfr := (show gRo e ⊢ fnRo e.fp e.fi by unfold gRo; iintro ⟨H, -⟩; iexact H) $$ Hfi
    ihave %hbnd := fnRo_bnd $$ Hfr
    unfold jFix jTypes jPcMap jBuf
    icases HX with ⟨%fxP, %fcap, %frest, -, Hf32, Hf40, Hf44, Hfo⟩
    icases HT with ⟨%ps, %pq, %pl, -, H320, H328, H336, Hm1, Hm2, Hm3⟩
    icases HM with ⟨%pmA, Hp24, Hpmb⟩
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
    sl_step Hc with O12
    sl_steps Hc
    sl_step Hc
    split
    · rename_i hh; exact absurd (by decide) hh
    sl_step Hc
    split
    · rename_i h0
      sl_steps Hc
      sl_step Hc
      ihave #RR : jitOk p e.fi 0 $$ []
      · unfold jitOk; ileft; ipureintro; rfl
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
      ihave HJw := jJ_wand (fl := false) $$ [Hfn Hb16 Hb20 Hf40 Hf44 HD HGd HF HJr]
      · iframe Hfn Hb16 Hb20 Hf40 Hf44 HD HGd HJr; unfold jFailed; simp only [Bool.false_eq_true, if_false]; iexact HF
      ihave Hs24 := slots_mv (b := S - 192#64) (by rfacts) $$ Hs24
      ihave Hs := (slots_split_top (a := S - BitVec.ofNat 64 (8 * n)) (b := S - 192#64) (k := n) 24 (by omega)
        (by apply BitVec.eq_of_toNat_eq; simp; omega)).2 $$ [Hs Hs24]
      · iframe Hs Hs24
      sl_regs z2 hz2
      rcarry hz2
      have hcl2 : Clobbers x z2 jcL2 := hclT.mono (by intro j hj; simp at hj ⊢; omega)
      iapply gjc_out (R := fun a => iprop(jitOk p e.fi a)) (j := e.j) (Φ := Φ) (f := f) hn' hj hS hSx hsl
        (by omega) (by rfacts) (by rfacts) hcl2 $$ Hc [RR] HA Hs [Hp24 F1] [Hb8 F2] [Hf32 F3] [H320 F4] [H328 F5]
        [H336 F6] HJw Fs0 Fs384 F432 Fs440 F472 F480 F488
      · rfacts; iexact RR
      · iexists _; iframe Hp24 F1
      · iexists _; iframe Hb8 F2
      · iexists _; iframe Hf32 F3
      · iexists _; iframe H320 F4
      · iexists _; iframe H328 F5
      · iexists _; iframe H336 F6
      iintro %x' %hc HR' Hsl HA
      unfold jcK
      iapply K $$ %x' %hc HR' Hsl Hos HS He HA HB
    · rename_i h0
      sl_step Hc with O13
      sl_step Hc
      split
      · rename_i hh; exact absurd (by decide) hh
      unfold icRes
      icases HIc with (%hz0 | ⟨%mem, %tab, %⟨hm8, ht4⟩, #Hj, #Htab, #Hcode, #Hpc⟩)
      · exact absurd (hr ▸ hz0) h0
      have hsz := compile_size_lt e.i (by rw [hfc]; omega) (by rw [hfc]; omega)
      ihave #RR : jitOk p e.fi r $$ []
      · unfold jitOk; iright; rw [jitCode_rv]; iexists e.i, mem, tab
        isplitr; · ipureintro; exact ⟨hji hfl hsz, hr ▸ hm8, ht4⟩
        isplitr; · rw [← hr]; iexact Hj
        isplitr; · rw [← hr]; iexact Htab
        isplitr; · iexact Hcode
        imodintro; iintro %pc %hpc
        unfold jcMap
        ihave H := Hpc $$ %pc %hpc
        unfold icOff at *; iexact H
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
      ihave HJw := jJ_wand (fl := false) $$ [Hfn Hb16 Hb20 Hf40 Hf44 HD HGd HF HJr]
      · iframe Hfn Hb16 Hb20 Hf40 Hf44 HD HGd HJr; unfold jFailed; simp only [Bool.false_eq_true, if_false]; iexact HF
      ihave Hs24 := slots_mv (b := S - 192#64) (by rfacts) $$ Hs24
      ihave Hs := (slots_split_top (a := S - BitVec.ofNat 64 (8 * n)) (b := S - 192#64) (k := n) 24 (by omega)
        (by apply BitVec.eq_of_toNat_eq; simp; omega)).2 $$ [Hs Hs24]
      · iframe Hs Hs24
      sl_regs z2 hz2
      rcarry hz2
      have hcl2 : Clobbers x z2 jcL2 := hclT.mono (by intro j hj; simp at hj ⊢; omega)
      iapply gjc_out (R := fun a => iprop(jitOk p e.fi a)) (j := e.j) (Φ := Φ) (f := f) hn' hj hS hSx hsl
        (by omega) (by rfacts) (by rfacts) hcl2 $$ Hc [RR] HA Hs [Hp24 F1] [Hb8 F2] [Hf32 F3] [H320 F4] [H328 F5]
        [H336 F6] HJw Fs0 Fs384 F432 Fs440 F472 F480 F488
      · rfacts; try rw [hr]
        iexact RR
      · iexists _; iframe Hp24 F1
      · iexists _; iframe Hb8 F2
      · iexists _; iframe Hf32 F3
      · iexists _; iframe H320 F4
      · iexists _; iframe H328 F5
      · iexists _; iframe H336 F6
      iintro %x' %hc HR' Hsl HA
      unfold jcK
      iapply K $$ %x' %hc HR' Hsl Hos HS He HA HB
  · simp only [if_true]
    try rw [if_pos (by decide)]
    unfold jFix jTypes jPcMap jBuf
    icases HX with ⟨%fxP, %fcap, %frest, -, Hf32, Hf40, Hf44, Hfo⟩
    icases HT with ⟨%ps, %pq, %pl, -, H320, H328, H336, Hm1, Hm2, Hm3⟩
    icases HM with ⟨%pmA, Hp24, Hpmb⟩
    icases HJ with ⟨%b, %cap, %rest, -, Hb8, Hb16, Hb20, Hbob⟩
    ihave F1 := mblock_freeable $$ Hpmb
    ihave F2 := oldBlk_freeable $$ Hbob
    ihave F3 := oldBlk_freeable $$ Hfo
    ihave F4 := mblock_freeable $$ Hm1
    ihave F5 := mblock_freeable $$ Hm2
    ihave F6 := mblock_freeable $$ Hm3
    ihave HJw := jJ_wand (fl := true) $$ [Hfn Hb16 Hb20 Hf40 Hf44 HD HGd HF HJr]
    · iframe Hfn Hb16 Hb20 Hf40 Hf44 HD HGd HJr; unfold jFailed; simp only [if_true]; iexact HF
    sl_step Hc
    sl_step Hc with O12
    sl_step Hc
    split; rotate_left; · rename_i hh; exact absurd (by decide) hh
    sl_steps Hc
    sl_step Hc
    sl_regs z hz
    rcarry hz
    have hcl2 : Clobbers x z jcL2 := hclT.mono (by intro j hj; simp at hj ⊢; omega)
    iapply gjc_out (R := fun a => iprop(jitOk p e.fi a)) (j := e.j) (Φ := Φ) (f := f) hn' hj hS hSx hsl (by omega)
      (by rfacts) (by rfacts) hcl2 $$ Hc [] HA Hs [Hp24 F1] [Hb8 F2] [Hf32 F3] [H320 F4] [H328 F5] [H336 F6] HJw
      Fs0 Fs384 F432 Fs440 F472 F480 F488
    · unfold jitOk; ileft; ipureintro; rfacts
    · iexists _; iframe Hp24 F1
    · iexists _; iframe Hb8 F2
    · iexists _; iframe Hf32 F3
    · iexists _; iframe H320 F4
    · iexists _; iframe H328 F5
    · iexists _; iframe H336 F6
    iintro %x' %hc HR' Hsl HA
    unfold jcK
    iapply K $$ %x' %hc HR' Hsl Hos HS He HA HB

end
end SafeJIT.Jit
