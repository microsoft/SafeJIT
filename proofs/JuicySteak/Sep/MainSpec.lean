/-
`main` (`4000017c`): the frame, the dispatch to the option loop and the return into `exit`.

`main_spec` reduces the safety of `main` to the specifications of the runtime (`VC`) and of
the bytecode compiler (`CP`), for an `argv` without debugging options.
-/
import JuicySteak.Sep.MainTail

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : JuicyGS] [HG : HeapGS]

/-- The registers `main` saves in its frame (`S` is its stack pointer, `x` the entry registers). -/
def mainSv (S : Addr) (x : Nat → BitVec 64) : IP := iprop(
  ptsN (S + 8#64) (.own 1) rwPerm 8 (x 27) ∗ ptsN (S + 16#64) (.own 1) rwPerm 8 (x 26) ∗
  ptsN (S + 24#64) (.own 1) rwPerm 8 (x 25) ∗ ptsN (S + 32#64) (.own 1) rwPerm 8 (x 24) ∗
  ptsN (S + 40#64) (.own 1) rwPerm 8 (x 23) ∗ ptsN (S + 48#64) (.own 1) rwPerm 8 (x 22) ∗
  ptsN (S + 56#64) (.own 1) rwPerm 8 (x 21) ∗ ptsN (S + 64#64) (.own 1) rwPerm 8 (x 20) ∗
  ptsN (S + 72#64) (.own 1) rwPerm 8 (x 19) ∗ ptsN (S + 80#64) (.own 1) rwPerm 8 (x 18) ∗
  ptsN (S + 88#64) (.own 1) rwPerm 8 (x 9) ∗ ptsN (S + 96#64) (.own 1) rwPerm 8 (x 8) ∗
  ptsN (S + 104#64) (.own 1) rwPerm 8 (x 1))

omit HG in
/-- Peel one slot off the front. -/
theorem slot_uncons {a b : Addr} {k : Nat} (h : b = a + 8) :
    slots a (k + 1) ⊢ (∃ w : BitVec 64, ptsN a (.own 1) rwPerm 8 w) ∗ slots b k :=
  h ▸ slots_succ.1

omit HG in
/-- Push one slot on the front. -/
theorem slot_cons {a b : Addr} {k : Nat} {w : BitVec 64} (h : b = a + 8) :
    ptsN a (.own 1) rwPerm 8 w ∗ slots b k ⊢ slots a (k + 1) := by
  subst h; iintro ⟨H, Hs⟩; iapply slots_succ.2; isplitl [H]; · iexists w; iexact H
  iexact Hs

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `4000017c`–`400001b8`: the frame and the register saves. -/
theorem main_save {x f : Nat → BitVec 64} {Φ : Byte → IP}
    (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsl : 112 ≤ (x 2).toNat) :
    ⊢ textCode -∗ slots (x 2 - 112) 14 -∗
      (∀ y, ⌜y 0 = 0 ∧ y 2 = x 2 - 112 ∧ y 15 = 1#64 ∧ y 26 = x 11 ∧
          ∀ j, j ≠ 2 → j ≠ 15 → j ≠ 26 → y j = x j⌝ -∗
        mainSv (x 2 - 112) x -∗ slots (x 2 - 112) 1 -∗ WP (AExpr.run ⟨&main+0x40#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&main#64, x, f⟩) {{ Φ }} := by
  unfold mainSv
  iintro #Hc Hs K
  ihave ⟨H0, Hs⟩ := (slots_split (a := x 2 - 112) (b := x 2 - 104) 1 13 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S8⟩, Hs⟩ := slot_uncons (b := x 2 - 96) (by bv_omega) $$ Hs
  ihave ⟨⟨%w1, S16⟩, Hs⟩ := slot_uncons (b := x 2 - 88) (by bv_omega) $$ Hs
  ihave ⟨⟨%w2, S24⟩, Hs⟩ := slot_uncons (b := x 2 - 80) (by bv_omega) $$ Hs
  ihave ⟨⟨%w3, S32⟩, Hs⟩ := slot_uncons (b := x 2 - 72) (by bv_omega) $$ Hs
  ihave ⟨⟨%w4, S40⟩, Hs⟩ := slot_uncons (b := x 2 - 64) (by bv_omega) $$ Hs
  ihave ⟨⟨%w5, S48⟩, Hs⟩ := slot_uncons (b := x 2 - 56) (by bv_omega) $$ Hs
  ihave ⟨⟨%w6, S56⟩, Hs⟩ := slot_uncons (b := x 2 - 48) (by bv_omega) $$ Hs
  ihave ⟨⟨%w7, S64⟩, Hs⟩ := slot_uncons (b := x 2 - 40) (by bv_omega) $$ Hs
  ihave ⟨⟨%w8, S72⟩, Hs⟩ := slot_uncons (b := x 2 - 32) (by bv_omega) $$ Hs
  ihave ⟨⟨%w9, S80⟩, Hs⟩ := slot_uncons (b := x 2 - 24) (by bv_omega) $$ Hs
  ihave ⟨⟨%w10, S88⟩, Hs⟩ := slot_uncons (b := x 2 - 16) (by bv_omega) $$ Hs
  ihave ⟨⟨%w11, S96⟩, Hs⟩ := slot_uncons (b := x 2 - 8) (by bv_omega) $$ Hs
  ihave ⟨⟨%w12, S104⟩, -⟩ := slot_uncons (b := x 2) (by bv_omega) $$ Hs
  sl_step Hc
  sl_step Hc with S16
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S104
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S96
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S88
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S80
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S72
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S64
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S56
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S48
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S40
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S32
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S24
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S8
  all_goals try (sl_simp; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  ihave S8 := ptsN_mv (b := x 2 - 112 + 8#64) (by bv_omega) $$ S8
  ihave S16 := ptsN_mv (b := x 2 - 112 + 16#64) (by bv_omega) $$ S16
  ihave S24 := ptsN_mv (b := x 2 - 112 + 24#64) (by bv_omega) $$ S24
  ihave S32 := ptsN_mv (b := x 2 - 112 + 32#64) (by bv_omega) $$ S32
  ihave S40 := ptsN_mv (b := x 2 - 112 + 40#64) (by bv_omega) $$ S40
  ihave S48 := ptsN_mv (b := x 2 - 112 + 48#64) (by bv_omega) $$ S48
  ihave S56 := ptsN_mv (b := x 2 - 112 + 56#64) (by bv_omega) $$ S56
  ihave S64 := ptsN_mv (b := x 2 - 112 + 64#64) (by bv_omega) $$ S64
  ihave S72 := ptsN_mv (b := x 2 - 112 + 72#64) (by bv_omega) $$ S72
  ihave S80 := ptsN_mv (b := x 2 - 112 + 80#64) (by bv_omega) $$ S80
  ihave S88 := ptsN_mv (b := x 2 - 112 + 88#64) (by bv_omega) $$ S88
  ihave S96 := ptsN_mv (b := x 2 - 112 + 96#64) (by bv_omega) $$ S96
  ihave S104 := ptsN_mv (b := x 2 - 112 + 104#64) (by bv_omega) $$ S104
  iapply K $$ %y %⟨by rw [← hy]; sl_simp; try exact hx0, by rw [← hy]; sl_simp; bv_omega, by rw [← hy]; sl_simp,
    by rw [← hy]; sl_simp, fun j h1 h2 h3 => by rw [← hy]; simp [updX, h1, h2, h3]⟩ [S8 S16 S24 S32 S40 S48 S56 S64 S72 S80 S88 S96 S104] H0
  iframe

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The epilogue (`40000328`), the return into `__libc_start_main` and `exit(0)`. -/
theorem main_epi {x z f : Nat → BitVec 64} {Φ : Byte → IP} {S : Addr}
    (hz0 : z 0 = 0) (hz2 : z 2 = S) (hz3 : z 3 = gpAddr) (hS : S = x 2 - 112)
    (hsp : (x 2).toNat % 16 = 0) (hsl : 112 ≤ (x 2).toNat) (hra : x 1 = &__libc_start_main+0x10#64) :
    ⊢ textCode -∗ □ (∀ b, Φ b) -∗ mainSv S x -∗ rtWorld -∗ WP (AExpr.run ⟨&main+0x1ac#64, z, f⟩) {{ Φ }} := by
  unfold mainSv
  iintro #Hc #HΦ ⟨S8, S16, S24, S32, S40, S48, S56, S64, S72, S80, S88, S96, S104⟩ HW
  sl_step Hc with S104
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S96
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S88
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S80
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S72
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S64
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S56
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S48
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S40
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S32
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S24
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S16
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S8
  all_goals try (sl_simp; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  rw [show x 1 &&& 18446744073709551614#64 = &__libc_start_main+0x10#64 by rw [hra]; rfl]
  sl_step Hc
  sl_regs w hw
  have hw2 : w 2 = x 2 := by rw [← hw]; sl_simp; rw [hz2, hS]; bv_omega
  ihave H0 : slots (S + 112) 0 $$ []
  · simp only [slots]; iempintro
  ihave H := slot_cons (a := S + 104) (b := S + 112) (by bv_omega) $$ [S104 H0]; · iframe
  ihave H := slot_cons (a := S + 96) (b := S + 104) (by bv_omega) $$ [S96 H]; · iframe
  ihave H := slot_cons (a := S + 88) (b := S + 96) (by bv_omega) $$ [S88 H]; · iframe
  ihave H := slot_cons (a := S + 80) (b := S + 88) (by bv_omega) $$ [S80 H]; · iframe
  ihave H := slot_cons (a := S + 72) (b := S + 80) (by bv_omega) $$ [S72 H]; · iframe
  ihave H := slot_cons (a := S + 64) (b := S + 72) (by bv_omega) $$ [S64 H]; · iframe
  ihave H := slot_cons (a := S + 56) (b := S + 64) (by bv_omega) $$ [S56 H]; · iframe
  ihave H := slot_cons (a := S + 48) (b := S + 56) (by bv_omega) $$ [S48 H]; · iframe
  ihave H := slot_cons (a := S + 40) (b := S + 48) (by bv_omega) $$ [S40 H]; · iframe
  ihave H := slot_cons (a := S + 32) (b := S + 40) (by bv_omega) $$ [S32 H]; · iframe
  ihave ⟨%os, Hos, HS, -⟩ := rtWorld_open.1 $$ HW
  iapply libc_exit_spec (x := w) (os := os) (by rw [← hw]; sl_simp; try exact hz0) (by rw [hw2]; exact hsp)
    (by rw [← hw]; sl_simp; exact hz3) $$ Hc [H] Hos HS
  · iapply slots_mv (by rw [hw2, hS]; bv_omega) $$ H
  · iapply HΦ

/-- The head of `argv`. -/
theorem argvAt_hd {a : Addr} {l : List (Addr × List Byte)} : argvAt a l ⊢ argvHd a := by
  unfold argvHd
  cases l with
  | nil =>
    simp only [argvAt]; iintro #H; iexists 0#64, []; isplitl; · iexact H
    unfold argv0; ileft; ipureintro; exact ⟨rfl, rfl⟩
  | cons e t =>
    iintro #H
    ihave ⟨#Hp, %he, #HS, -⟩ := argvAt_cons $$ H
    iexists e.1, e.2; isplitl; · iexact Hp
    unfold argv0; iright; isplitl; · ipureintro; exact he
    iexact HS

set_option maxHeartbeats 8000000 in
/-- `usage(argv[0])` (`40000404`). -/
theorem main_usage {z f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {S av : Addr}
    (hz0 : z 0 = 0) (hz2 : z 2 = S) (hz3 : z 3 = gpAddr) (hz26 : z 26 = av) (hav : av.toNat % 8 = 0)
    (hsp : S.toNat % 16 = 0) (hsl : 1344 ≤ S.toNat) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ roImg pm -∗ □ argvHd av -∗ slots (S - 1344) 168 -∗ optSt -∗ rtWorld -∗
      Φ 2 -∗ WP (AExpr.run ⟨&main+0x288#64, z, f⟩) {{ Φ }} := by
  iintro #Hc #HFm #HI #HH Hs Ho HW HΦ
  ihave ⟨%p, %s, #Hp, #H0⟩ := argvHd_open $$ HH
  ihave ⟨%b, %thr, %md, -, Ht, Hm⟩ := optSt_open $$ Ho
  sl_step Hc with Hp
  sl_step Hc
  sl_regs w hw
  have hw2 : w 2 = S := by subst hw; sl_simp; exact hz2
  iapply usage_spec (x := w) (s := s) (pa := rwPerm) (by subst hw; sl_simp; try exact hz0)
    (by subst hw; sl_simp; exact hz3) (by rw [hw2]; exact hsp) (by rw [hw2]; exact hsl) hpm rfl
    $$ Hc HFm HI [] [Hs] Ht Hm HW HΦ
  · rw [show w 10 = p by subst hw; sl_simp]; iexact H0
  · iapply slots_mv (by rw [hw2]) $$ Hs


omit G HG in
theorem se_small (v : BitVec 64) (h : v < 0x80000000#64) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v) = v := by bv_decide

omit G HG in
theorem slt_one_small (v : BitVec 64) (h : v < 0x80000000#64) : (1#64).slt v = decide (1#64 < v) := by
  bv_decide

omit G HG in
/-- `s2 = (u32)(argc - 2) << 3` (`400001c0`). -/
theorem argc_off (v : BitVec 64) (h : v < 0x80000000#64) (h2 : 2#64 ≤ v) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (v + 18446744073709551614#64)) <<< 32#6 >>> 29#6 =
      (v - 2) * 8 := by
  bv_decide

section spec
variable {Φ : Byte → IP}

/-- `main` (`4000017c`). -/
theorem main_spec {x f : Nat → BitVec 64} {pm : Perm} {args : List (Addr × List Byte)} {fd0 af0 : BitVec 32}
    {pos0 : Nat} (hx0 : x 0 = 0) (hra : x 1 = &__libc_start_main+0x10#64) (hsp : (x 2).toNat % 16 = 0)
    (hsl : 8 * mtW + 112 ≤ (x 2).toNat) (hgp : x 3 = gpAddr)
    (h10 : x 10 = BitVec.signExtend 64 ((BitVec.ofNat 64 args.length).extractLsb' 0 32))
    (hav : (x 11).toNat % 8 = 0) (hab : (x 11).toNat + 8 * (args.length + 1) < 2 ^ 64)
    (hlen : args.length < 2 ^ 31) (hnd : ∀ a ∈ args.drop 1, ¬ Dbg a.2) :
    ⊢ □ VC -∗ □ CP -∗ □ rtCtx pm -∗ □ (∀ b, Φ b) -∗ □ perrRo pm -∗ □ argvAt (x 11) args -∗
      optSt -∗ optRest -∗ vmVars -∗ fileAt fopenSlot fd0 0 af0 pos0 -∗ rtWorld -∗ globalsInv -∗
      cpVars -∗ joinSt 0 -∗ cdIs 0 -∗ slots (x 2 - 112 - BitVec.ofNat 64 (8 * mtW)) mtW -∗
      slots (x 2 - 112) 14 -∗ WP (AExpr.run ⟨&main#64, x, f⟩) {{ Φ }} := by
  have hS : 8 * mtW ≤ (x 2 - 112).toNat := by unfold mtW at hsl ⊢; bv_omega
  have hS16 : (x 2 - 112).toNat % 16 = 0 := by unfold mtW at hsl; bv_omega
  have hn31 : BitVec.ofNat 64 args.length < 0x80000000#64 := by rw [BitVec.lt_def]; simp; omega
  rw [se_small _ hn31] at h10
  iintro #HV #HP #HC #HΦ #HE #HA Ho Hr Hvv Hfo HW HG Hcp HJ Hcd Hs Hf
  ihave #Hc := rtCtx_text $$ HC
  ihave ⟨%hpm, #HFm, #HR, #HI⟩ := rtCtx_open $$ HC
  ihave HΦ2 : □ Φ 2 $$ []
  · imodintro; iapply HΦ
  icases HΦ2 with #HΦ2
  ihave #HH := argvAt_hd $$ HA
  ihave ⟨Hs, H168⟩ := (mt_top hS 168 (by unfold mtW; omega)).1 $$ Hs
  iapply main_save (x := x) hx0 hsp (by unfold mtW at hsl; omega) $$ Hc Hf
  iintro %y %⟨y0, y2, y15, y26, yr⟩ Hsv H0
  sl_step Hc
  have hy10 : y 10 = BitVec.ofNat 64 args.length := by rw [yr 10 (by decide) (by decide) (by decide), h10]
  sl_cases hb
  · iapply main_usage (S := x 2 - 112) (av := x 11) (pm := pm) y0 y2 (by rw [yr 3 (by decide) (by decide) (by decide), hgp]) y26 hav
      hS16 (by unfold mtW at hS; omega) hpm $$ Hc HFm HI HH [H168] Ho HW HΦ2
    iapply slots_mv rfl $$ H168
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    rw [y15, hy10, slt_one_small _ hn31] at hb
    have hn2 : 2 ≤ args.length := by
      have : (1#64) < BitVec.ofNat 64 args.length := by simpa using hb
      rw [BitVec.lt_def] at this; simp at this; omega
    obtain ⟨a0, e, t, rfl⟩ : ∃ a0 e t, args = a0 :: e :: t := by
      match args, hn2 with
      | a0 :: e :: t, _ => exact ⟨a0, e, t, rfl⟩
    simp only [List.length_cons] at hab hlen hn31 hy10 hn2
    have hst : MLSt (x 2 - 112) (x 11) z := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hz] <;> sl_simp <;>
        first | exact y0 | exact y2 | exact y26 | rw [yr 3 (by decide) (by decide) (by decide), hgp]
    have h8 : z 8 = x 11 + 8 := by rw [← hz]; sl_simp; rw [yr 11 (by decide) (by decide) (by decide)]; rfl
    have h18 : z 18 = x 11 + 8 + BitVec.ofNat 64 (8 * (t.length + 1)) := by
      rw [← hz]; sl_simp
      rw [hy10, argc_off _ hn31 (by rw [BitVec.le_def]; simp; omega), yr 11 (by decide) (by decide) (by decide)]
      bv_omega
    ihave ⟨-, -, -, #HT⟩ := argvAt_cons $$ HA
    ihave HM : □ mCtx pm Φ $$ []
    · imodintro; unfold mCtx; isplitl; · ipureintro; exact hpm
      isplitl; · iexact Hc
      isplitl; · iexact HFm
      isplitl; · iexact HI
      iexact HΦ2
    icases HM with #HM
    iapply ml_loop (sp := x 2 - 112) (av := x 11) (f := f) (Φ := Φ) (pm := pm) hS16
      (by unfold mtW at hS; omega) hav t (fun a ha => hnd a (by simpa using ha))
      (by rw [BitVec.toNat_add]; simp; omega) (by simp at hab ⊢; bv_omega) hst h8 h18
      $$ HT HM HH [] [H168] Ho HW
    · rw [show z 24 = 0 by rw [← hz]; sl_simp]; unfold fileArg; ileft; ipureintro; rfl
    · iapply slots_mv rfl $$ H168
    iintro %y' %hst' #HF' H168 Ho HW
    ihave Hs := (mt_top hS 168 (by unfold mtW; omega)).2 $$ [Hs H168]
    · iframe Hs; iapply slots_mv rfl $$ H168
    iapply mt_entry hS16 hS hav hst' $$ HV HP HC HΦ HE HH HF' Ho Hr Hvv Hfo HW HG Hcp HJ Hcd Hs
    iintro %x' %f' %⟨a, b, c⟩ - HW
    iapply main_epi (x := x) a b c rfl hsp (by unfold mtW at hsl; omega) hra $$ Hc HΦ Hsv HW

end spec

end JuicySteak.Sep
