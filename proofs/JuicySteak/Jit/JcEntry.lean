import JuicySteak.Jit.JcPro

/-! `jit_compile`: from the entry to the main loop (frame, `memset` of `struct J`, the allocations,
`forget_all` and the prologue). -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem codeBytes_zeros (n : Nat) : codeBytes (List.replicate n 0) = List.replicate (4 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, codeBytes, List.flatMap_cons, ← codeBytes, ih,
      show 4 * (n + 1) = 4 + 4 * n by omega, ← List.replicate_append_replicate]
    rfl

section
variable [G : JuicyGS]

theorem zsplit (a b : Addr) (m k : Nat) (hb : b = a + BitVec.ofNat 64 m) :
    bytesAt a rwPerm (List.replicate (m + k) 0) ⊢
      bytesAt a rwPerm (List.replicate m 0) ∗ bytesAt b rwPerm (List.replicate k 0) :=
  hb ▸ (bytesAt_replicate_add a m k).1

theorem z8 (a : Addr) : bytesAt a rwPerm (List.replicate 8 0) ⊢ ptsN a (.own 1) rwPerm 8 0 := by
  rw [ptsN_eq_bytes]; exact .rfl

theorem z4 (a : Addr) : bytesAt a rwPerm (List.replicate 4 0) ⊢ ptsN a (.own 1) rwPerm 4 0 := by
  rw [ptsN_eq_bytes]; exact .rfl

theorem z1 (a : Addr) : bytesAt a rwPerm (List.replicate 1 0) ⊢ ptsN a (.own 1) rwPerm 1 0 := by
  rw [ptsN_eq_bytes]; exact .rfl

/-- The `struct J` at `j` after `memset(j, 0, sizeof *j)`: an empty buffer, no fixups and
guards, `failed` clear, and the pointer fields (`fn`, `pc_map`, `stype`, `ssrc`, `ltype`) still
to be set. -/
theorem jz_split (j : Addr) :
    bytesAt j rwPerm (List.replicate 352 0) ⊢
      ptsN j (.own 1) rwPerm 8 0 ∗ jBuf j [] ∗ ptsN (j + 24#64) (.own 1) rwPerm 8 0 ∗ jFix j [] ∗
      jDE j 0 0 ∗ jGuards j [] 0 ∗ ptsN (j + 320#64) (.own 1) rwPerm 8 0 ∗
      ptsN (j + 328#64) (.own 1) rwPerm 8 0 ∗ ptsN (j + 336#64) (.own 1) rwPerm 8 0 ∗
      jFailed j false ∗ anyBytes (j + 345#64) 7 := by
  iintro H
  ihave ⟨H0, H⟩ := zsplit j (j + 8#64) 8 344 rfl $$ H
  ihave ⟨H8, H⟩ := zsplit _ (j + 16#64) 8 336 (by bv_omega) $$ H
  ihave ⟨H16, H⟩ := zsplit _ (j + 20#64) 4 332 (by bv_omega) $$ H
  ihave ⟨H20, H⟩ := zsplit _ (j + 24#64) 4 328 (by bv_omega) $$ H
  ihave ⟨H24, H⟩ := zsplit _ (j + 32#64) 8 320 (by bv_omega) $$ H
  ihave ⟨H32, H⟩ := zsplit _ (j + 40#64) 8 312 (by bv_omega) $$ H
  ihave ⟨H40, H⟩ := zsplit _ (j + 44#64) 4 308 (by bv_omega) $$ H
  ihave ⟨H44, H⟩ := zsplit _ (j + 48#64) 4 304 (by bv_omega) $$ H
  ihave ⟨H48, H⟩ := zsplit _ (j + 52#64) 4 300 (by bv_omega) $$ H
  ihave ⟨H52, H⟩ := zsplit _ (j + 56#64) 4 296 (by bv_omega) $$ H
  ihave ⟨H56, H⟩ := zsplit _ (j + 312#64) 256 40 (by bv_omega) $$ H
  ihave ⟨H312, H⟩ := zsplit _ (j + 316#64) 4 36 (by bv_omega) $$ H
  ihave ⟨H316, H⟩ := zsplit _ (j + 320#64) 4 32 (by bv_omega) $$ H
  ihave ⟨H320, H⟩ := zsplit _ (j + 328#64) 8 24 (by bv_omega) $$ H
  ihave ⟨H328, H⟩ := zsplit _ (j + 336#64) 8 16 (by bv_omega) $$ H
  ihave ⟨H336, H⟩ := zsplit _ (j + 344#64) 8 8 (by bv_omega) $$ H
  ihave ⟨H344, H⟩ := zsplit _ (j + 345#64) 1 7 (by bv_omega) $$ H
  ihave H0 := z8 _ $$ H0
  ihave H8 := z8 _ $$ H8
  ihave H16 := z4 _ $$ H16
  ihave H20 := z4 _ $$ H20
  ihave H24 := z8 _ $$ H24
  ihave H32 := z8 _ $$ H32
  ihave H40 := z4 _ $$ H40
  ihave H44 := z4 _ $$ H44
  ihave H48 := z4 _ $$ H48
  ihave H52 := z4 _ $$ H52
  ihave H312 := z4 _ $$ H312
  ihave H316 := z4 _ $$ H316
  ihave H320 := z8 _ $$ H320
  ihave H328 := z8 _ $$ H328
  ihave H336 := z8 _ $$ H336
  ihave H344 := z1 _ $$ H344
  iframe H0 H24 H320 H328 H336
  isplitl [H8 H16 H20]
  · unfold jBuf; iexists 0#64, 0, []
    isplitr
    · ipureintro; simp [codeBytes]
    iframe H8 H16 H20; ileft; ipureintro; exact ⟨rfl, rfl⟩
  isplitl [H32 H40 H44]
  · unfold jFix; iexists 0#64, 0, []
    isplitr
    · ipureintro; simp [codeBytes, fixWords]
    iframe H32 H40 H44; ileft; ipureintro; exact ⟨rfl, by simp [codeBytes, fixWords]⟩
  isplitl [H48 H52]
  · unfold jDE; iframe H48 H52
  isplitl [H56 H312 H316]
  · unfold jGuards; iexists List.replicate 64 0
    isplitr
    · ipureintro; simp
    rw [codeBytes_zeros]; iframe H56 H312 H316
  isplitl [H344]
  · unfold jFailed; simp only [Bool.false_eq_true, if_false]; iexact H344
  iapply anyBytes_of (ws := List.replicate 7 0) (by simp); iexact H

/-- The registers `jit_compile` saves in its frame (`S` is its stack pointer, `x` the entry registers). -/
def jcSv (S : Addr) (x : Nat → BitVec 64) : IP := iprop(
  ptsN (S + 392#64) (.own 1) rwPerm 8 (x 27) ∗ ptsN (S + 400#64) (.own 1) rwPerm 8 (x 26) ∗
  ptsN (S + 408#64) (.own 1) rwPerm 8 (x 25) ∗ ptsN (S + 416#64) (.own 1) rwPerm 8 (x 24) ∗
  ptsN (S + 424#64) (.own 1) rwPerm 8 (x 23) ∗ ptsN (S + 432#64) (.own 1) rwPerm 8 (x 22) ∗
  ptsN (S + 440#64) (.own 1) rwPerm 8 (x 21) ∗ ptsN (S + 448#64) (.own 1) rwPerm 8 (x 20) ∗
  ptsN (S + 456#64) (.own 1) rwPerm 8 (x 19) ∗ ptsN (S + 464#64) (.own 1) rwPerm 8 (x 18) ∗
  ptsN (S + 472#64) (.own 1) rwPerm 8 (x 9) ∗ ptsN (S + 480#64) (.own 1) rwPerm 8 (x 8) ∗
  ptsN (S + 488#64) (.own 1) rwPerm 8 (x 1))

/-- Peel one slot off the front. -/
theorem slot1 {a b : Addr} {k : Nat} (h : b = a + 8) :
    slots a (k + 1) ⊢ (∃ w : BitVec 64, ptsN a (.own 1) rwPerm 8 w) ∗ slots b k :=
  h ▸ slots_succ.1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `400066c4`–`4000670c`: the frame and the register saves, up to the call of `memset`. -/
theorem jc_save {x f : Nat → BitVec 64} {Φ : Byte → IP} {fp : Addr}
    (hx0 : x 0 = 0) (hsp : (x 2).toNat % 16 = 0) (hsl : 960 ≤ (x 2).toNat) (h10 : x 10 = fp) :
    ⊢ textCode -∗ slots (x 2 - 496) 62 -∗
      (∀ y, ⌜y 0 = 0 ∧ y 2 = x 2 - 496 ∧ y 8 = fp ∧ y 10 = x 2 - 496 + 32 ∧ y 11 = 0 ∧ y 12 = 352#64 ∧
          y 1 = &jit_compile+0x4c#64 ∧ ∀ j, j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 10 → j ≠ 11 → j ≠ 12 → y j = x j⌝ -∗
        jcSv (x 2 - 496) x -∗ slots (x 2 - 496) 4 -∗ slots (x 2 - 496 + 32) 44 -∗ slots (x 2 - 496 + 384) 1 -∗
        WP (AExpr.run ⟨&memset#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hs K
  ihave ⟨H0, Hs⟩ := (slots_split (a := x 2 - 496) (b := x 2 - 496 + 32) 4 58 (by bv_omega)).1 $$ Hs
  ihave ⟨H32, Hs⟩ := (slots_split (a := x 2 - 496 + 32) (b := x 2 - 496 + 384) 44 14 (by bv_omega)).1 $$ Hs
  ihave ⟨H384, Hs⟩ := (slots_split (a := x 2 - 496 + 384) (b := x 2 - 104) 1 13 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, Hs⟩ := slot1 (b := x 2 - 96) (by bv_omega) $$ Hs
  ihave ⟨⟨%w1, S1⟩, Hs⟩ := slot1 (b := x 2 - 88) (by bv_omega) $$ Hs
  ihave ⟨⟨%w2, S2⟩, Hs⟩ := slot1 (b := x 2 - 80) (by bv_omega) $$ Hs
  ihave ⟨⟨%w3, S3⟩, Hs⟩ := slot1 (b := x 2 - 72) (by bv_omega) $$ Hs
  ihave ⟨⟨%w4, S4⟩, Hs⟩ := slot1 (b := x 2 - 64) (by bv_omega) $$ Hs
  ihave ⟨⟨%w5, S5⟩, Hs⟩ := slot1 (b := x 2 - 56) (by bv_omega) $$ Hs
  ihave ⟨⟨%w6, S6⟩, Hs⟩ := slot1 (b := x 2 - 48) (by bv_omega) $$ Hs
  ihave ⟨⟨%w7, S7⟩, Hs⟩ := slot1 (b := x 2 - 40) (by bv_omega) $$ Hs
  ihave ⟨⟨%w8, S8⟩, Hs⟩ := slot1 (b := x 2 - 32) (by bv_omega) $$ Hs
  ihave ⟨⟨%w9, S9⟩, Hs⟩ := slot1 (b := x 2 - 24) (by bv_omega) $$ Hs
  ihave ⟨⟨%w10, S10⟩, Hs⟩ := slot1 (b := x 2 - 16) (by bv_omega) $$ Hs
  ihave ⟨⟨%w11, S11⟩, Hs⟩ := slot1 (b := x 2 - 8) (by bv_omega) $$ Hs
  ihave ⟨⟨%w12, S12⟩, -⟩ := slot1 (b := x 2) (by bv_omega) $$ Hs
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with S11
  all_goals try (sl_simp; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with S12
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S10
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S9
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S8
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S7
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S6
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S5
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S4
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S3
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S2
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S1
  all_goals try (sl_simp; bv_omega)
  sl_step Hc with S0
  all_goals try (sl_simp; bv_omega)
  sl_step Hc
  iapply K $$ %_ %⟨by simp [updX]; exact hx0, by simp [updX]; bv_omega, by simp [updX]; exact h10,
    by simp [updX]; bv_omega, by simp [updX], by simp [updX], by simp [updX],
    fun j a1 a2 a8 a10 a11 a12 => by simp [updX, a1, a2, a8, a10, a11, a12]⟩ [S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12] H0 H32 H384
  unfold jcSv
  rw [show x 2 - 496 + 392#64 = x 2 - 104 by bv_omega, show x 2 - 496 + 400#64 = x 2 - 96 by bv_omega,
    show x 2 - 496 + 408#64 = x 2 - 88 by bv_omega, show x 2 - 496 + 416#64 = x 2 - 80 by bv_omega,
    show x 2 - 496 + 424#64 = x 2 - 72 by bv_omega, show x 2 - 496 + 432#64 = x 2 - 64 by bv_omega,
    show x 2 - 496 + 440#64 = x 2 - 56 by bv_omega, show x 2 - 496 + 448#64 = x 2 - 48 by bv_omega,
    show x 2 - 496 + 456#64 = x 2 - 40 by bv_omega, show x 2 - 496 + 464#64 = x 2 - 32 by bv_omega,
    show x 2 - 496 + 472#64 = x 2 - 24 by bv_omega, show x 2 - 496 + 480#64 = x 2 - 16 by bv_omega,
    show x 2 - 496 + 488#64 = x 2 - 8 by bv_omega]
  iframe S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12

theorem fnRo_bnd {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ⌜1 ≤ fi.fc.len ∧ fi.fc.len ≤ 65535 ∧ fi.fc.nlocals ≤ 65535 ∧ 1 ≤ fi.fc.maxStack ∧
      fi.fc.maxStack ≤ 30001⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro
  obtain ⟨⟨h0, h1, h2, h3, -, -⟩, -, -, -, -, -, -, -, h8⟩ := h
  refine ⟨?_, h1, h2, h8, h3⟩
  rcases Nat.lt_or_ge fi.fc.len 1 with c | c
  · simp [FnCode.depthAt, show fi.fc.len = 0 by omega] at h0
  · exact c

theorem xm_sz {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 31) :
    xmSize (BitVec.signExtend 64 (BitVec.ofNat 32 n) <<< 2#6) = 4 * n ∧
    xmSize (BitVec.signExtend 64 (BitVec.ofNat 32 n)) = n := by
  rw [sext_ofNat h2]
  constructor
  · have : BitVec.ofNat 64 n <<< 2#6 = BitVec.ofNat 64 (4 * n) := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
    rw [this]; unfold xmSize
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega
  · unfold xmSize
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega

set_option maxHeartbeats 16000000 in
/-- `40006750`–`40006764`: the allocation of `ltype` and the call of `forget_all`. -/
theorem jc_alloc3 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {S fp : Addr} {n : Nat}
    (g : JcE x y S fp) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (h15 : xmSize (y 15) = n) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (S - 144) 18 -∗ osIs os -∗ stdStreams os -∗
      errno -∗ allocInv -∗ ptsN (S + 368) (.own 1) rwPerm 8 0 -∗
      (∀ y', ⌜JcE x y' S fp ∧ y' 10 = S + 32 ∧ y' 1 = &jit_compile+0xa4#64⌝ -∗ slots (S - 144) 18 -∗ osIs os -∗
        stdStreams os -∗ errno -∗ allocInv -∗
        (∃ p : Addr, ptsN (S + 368) (.own 1) rwPerm 8 p ∗ mblock p n (List.replicate n 0)) -∗
        WP (AExpr.run ⟨&forget_all#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x8c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ Hs Hos HS He HA H368 K
  sl_step Hc
  sl_step Hc
  sl_regs v3 hv3
  iapply xmalloc_spec (x := v3) (f := f) (os := os) (Φ := Φ) (pm := pm)
    (by subst hv3; simp [updX, g.r0]) (by subst hv3; simp [updX, g.r3])
    (by subst hv3; simp [updX, g.r2]; exact hS) hpm $$ Hc HR HΦ [Hs] Hos HS He HA
  · subst hv3; simp [updX, g.r2]; iexact Hs
  have e1 : v3 1 &&& 18446744073709551614#64 = &jit_compile+0x94#64 := by subst hv3; simp [updX]
  have e2 : v3 2 = S := by subst hv3; simp [updX, g.r2]
  have e10 : xmSize (v3 10) = n := by subst hv3; simp only [updX]; exact h15
  unfold xmK; rw [e1, e2, e10]
  iintro %y3 %hc3 Hm3 HA Hs Hos HS He
  have g3 : JcE x y3 S fp := by
    apply JcE.clob _ hc3; subst hv3; jce; exact g
  sl_step Hc
  sl_step Hc
  sl_step Hc with H368
  all_goals try (simp [updX, g3.r2]; done)
  all_goals try (simp [updX, g3.r2]; bv_omega)
  sl_step Hc
  iapply K $$ %_ %⟨by jce; exact g3, by simp [updX, g3.r2], by simp [updX]⟩ Hs Hos HS He HA
  iexists _; iframe H368; iexact Hm3

set_option maxHeartbeats 16000000 in
/-- `40006710`–`40006764`: the allocations of `pc_map` and the type arrays. -/
theorem jc_allocs {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {S fp : Addr} {fi : FnInfo}
    (g : JcE x y S fp) (hS : S.toNat % 16 = 0) (hfp : fp.toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ slots (S - 144) 18 -∗ osIs os -∗ stdStreams os -∗
      errno -∗ allocInv -∗ ptsN (S + 32) (.own 1) rwPerm 8 0 -∗ ptsN (S + 56) (.own 1) rwPerm 8 0 -∗
      ptsN (S + 352) (.own 1) rwPerm 8 0 -∗ ptsN (S + 360) (.own 1) rwPerm 8 0 -∗
      ptsN (S + 368) (.own 1) rwPerm 8 0 -∗
      (∀ y', ⌜JcE x y' S fp ∧ y' 10 = S + 32 ∧ y' 1 = &jit_compile+0xa4#64⌝ -∗ slots (S - 144) 18 -∗ osIs os -∗
        stdStreams os -∗ errno -∗ allocInv -∗ ptsN (S + 32) (.own 1) rwPerm 8 fp -∗
        (∃ p : Addr, ptsN (S + 56) (.own 1) rwPerm 8 p ∗ mblock p (4 * fi.fc.len) (List.replicate (4 * fi.fc.len) 0)) -∗
        (∃ p : Addr, ptsN (S + 352) (.own 1) rwPerm 8 p ∗ mblock p fi.fc.maxStack (List.replicate fi.fc.maxStack 0)) -∗
        (∃ p : Addr, ptsN (S + 360) (.own 1) rwPerm 8 p ∗
          mblock p (4 * fi.fc.maxStack) (List.replicate (4 * fi.fc.maxStack) 0)) -∗
        (∃ p : Addr, ptsN (S + 368) (.own 1) rwPerm 8 p ∗
          mblock p (max fi.fc.nlocals 1) (List.replicate (max fi.fc.nlocals 1) 0)) -∗
        WP (AExpr.run ⟨&forget_all#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x4c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn Hs Hos HS He HA H32 H56 H352 H360 H368 K
  ihave %hb := fnRo_bnd $$ Hfn
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  have z1 := xm_sz (n := fi.fc.len) b1 (by omega)
  have z2 := xm_sz (n := fi.fc.maxStack) b4 (by omega)
  ihave #Hl := fnRo_len $$ Hfn
  ihave #Hm := fnRo_ms $$ Hfn
  ihave #Hn := fnRo_nl $$ Hfn
  sl_step Hc with Hl
  all_goals try (rw [g.r8]; done)
  all_goals try (rw [g.r8]; bv_omega)
  sl_step Hc with H32
  all_goals try (simp [updX, g.r2]; done)
  all_goals try (simp [updX, g.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v1 hv1
  iapply xmalloc_spec (x := v1) (f := f) (os := os) (Φ := Φ) (pm := pm)
    (by subst hv1; simp [updX, g.r0]) (by subst hv1; simp [updX, g.r3])
    (by subst hv1; simp [updX, g.r2]; exact hS) hpm $$ Hc HR HΦ [Hs] Hos HS He HA
  · subst hv1; simp [updX, g.r2]; iexact Hs
  have e1 : v1 1 &&& 18446744073709551614#64 = &jit_compile+0x5c#64 := by subst hv1; simp [updX]
  have e2 : v1 2 = S := by subst hv1; simp [updX, g.r2]
  have e10 : xmSize (v1 10) = 4 * fi.fc.len := by subst hv1; simp only [updX]; simp; exact z1.1
  unfold xmK; rw [e1, e2, e10]
  iintro %y1 %hc1 Hm1 HA Hs Hos HS He
  have g1 : JcE x y1 S fp := by
    apply JcE.clob _ hc1; subst hv1; jce; exact g
  sl_step Hc
  sl_step Hc with Hm
  all_goals try (simp [updX, g1.r8]; done)
  all_goals try (simp [updX, g1.r8]; bv_omega)
  sl_step Hc with H56
  all_goals try (simp [updX, g1.r2]; done)
  all_goals try (simp [updX, g1.r2]; bv_omega)
  sl_step Hc
  sl_regs v2 hv2
  iapply xmalloc_spec (x := v2) (f := f) (os := os) (Φ := Φ) (pm := pm)
    (by subst hv2; simp [updX, g1.r0]) (by subst hv2; simp [updX, g1.r3])
    (by subst hv2; simp [updX, g1.r2]; exact hS) hpm $$ Hc HR HΦ [Hs] Hos HS He HA
  · subst hv2; simp [updX, g1.r2]; iexact Hs
  have e1 : v2 1 &&& 18446744073709551614#64 = &jit_compile+0x6c#64 := by subst hv2; simp [updX]
  have e2 : v2 2 = S := by subst hv2; simp [updX, g1.r2]
  have e10 : xmSize (v2 10) = fi.fc.maxStack := by subst hv2; simp only [updX]; simp; exact z2.2
  unfold xmK; rw [e1, e2, e10]
  iintro %y2 %hc2 Hm2 HA Hs Hos HS He
  have g2 : JcE x y2 S fp := by
    apply JcE.clob _ hc2; subst hv2; jce; exact g1
  sl_step Hc with Hm
  all_goals try (simp [updX, g2.r8]; done)
  all_goals try (simp [updX, g2.r8]; bv_omega)
  sl_step Hc with H352
  all_goals try (simp [updX, g2.r2]; done)
  all_goals try (simp [updX, g2.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v4 hv4
  iapply xmalloc_spec (x := v4) (f := f) (os := os) (Φ := Φ) (pm := pm)
    (by subst hv4; simp [updX, g2.r0]) (by subst hv4; simp [updX, g2.r3])
    (by subst hv4; simp [updX, g2.r2]; exact hS) hpm $$ Hc HR HΦ [Hs] Hos HS He HA
  · subst hv4; simp [updX, g2.r2]; iexact Hs
  have e1 : v4 1 &&& 18446744073709551614#64 = &jit_compile+0x7c#64 := by subst hv4; simp [updX]
  have e2 : v4 2 = S := by subst hv4; simp [updX, g2.r2]
  have e10 : xmSize (v4 10) = 4 * fi.fc.maxStack := by subst hv4; simp only [updX]; simp; exact z2.1
  unfold xmK; rw [e1, e2, e10]
  iintro %y4 %hc4 Hm4 HA Hs Hos HS He
  have g4 : JcE x y4 S fp := by
    apply JcE.clob _ hc4; subst hv4; jce; exact g2
  sl_step Hc with Hn
  all_goals try (simp [updX, g4.r8]; done)
  all_goals try (simp [updX, g4.r8]; bv_omega)
  sl_step Hc with H360
  all_goals try (simp [updX, g4.r2]; done)
  all_goals try (simp [updX, g4.r2]; bv_omega)
  sl_step Hc
  rw [g4.r0, sext_ofNat (show fi.fc.nlocals < 2 ^ 31 by omega)]
  have g5 := g4.upd (BitVec.ofNat 64 fi.fc.nlocals) (r := 15) (by decide)
  ihave H56 : (∃ p : Addr, ptsN (S + 56) (.own 1) rwPerm 8 p ∗
      mblock p (4 * fi.fc.len) (List.replicate (4 * fi.fc.len) 0)) $$ [H56 Hm1]
  · iexists _; iframe H56 Hm1
  ihave H352 : (∃ p : Addr, ptsN (S + 352) (.own 1) rwPerm 8 p ∗
      mblock p fi.fc.maxStack (List.replicate fi.fc.maxStack 0)) $$ [H352 Hm2]
  · iexists _; iframe H352 Hm2
  ihave H360 : (∃ p : Addr, ptsN (S + 360) (.own 1) rwPerm 8 p ∗
      mblock p (4 * fi.fc.maxStack) (List.replicate (4 * fi.fc.maxStack) 0)) $$ [H360 Hm4]
  · iexists _; iframe H360 Hm4
  ihave H32 : ptsN (S + 32) (.own 1) rwPerm 8 fp $$ [H32]
  · rw [← g.r8]; iexact H32
  sl_cases c
  · have e : fi.fc.nlocals ≠ 0 := by intro h; apply c; rw [h]; rfl
    iapply jc_alloc3 g5 hS hpm (n := max fi.fc.nlocals 1) (by
      simp only [updX]; simp only [show (True ∧ (15 : Nat) ≠ 0) = True by decide, if_true]; unfold xmSize
      rw [if_neg c]; simp; omega) $$ Hc HR HΦ Hs Hos HS He HA H368
    iintro %y' %h' Hs Hos HS He HA H368
    iapply K $$ %y' %h' Hs Hos HS He HA H32 H56 H352 H360 H368
  · sl_step Hc
    have e : fi.fc.nlocals = 0 := by
      have := congrArg BitVec.toNat (Classical.not_not.mp c); simp at this; omega
    iapply jc_alloc3 (n := max fi.fc.nlocals 1) (by jce; exact g4) hS hpm (by
      simp [updX, e, g4.r0]) $$ Hc HR HΦ Hs Hos HS He HA H368
    iintro %y' %h' Hs Hos HS He HA H368
    iapply K $$ %y' %h' Hs Hos HS He HA H32 H56 H352 H360 H368

theorem jTypes_init {S : Addr} {ms nl : Nat} (h1 : ms < 2 ^ 28) (h2 : nl < 2 ^ 28) :
    (∃ p : Addr, ptsN (S + 352) (.own 1) rwPerm 8 p ∗ mblock p ms (List.replicate ms 0)) ∗
    (∃ p : Addr, ptsN (S + 360) (.own 1) rwPerm 8 p ∗ mblock p (4 * ms) (List.replicate (4 * ms) 0)) ∗
    (∃ p : Addr, ptsN (S + 368) (.own 1) rwPerm 8 p ∗ mblock p (max nl 1) (List.replicate (max nl 1) 0)) ⊢
      jTypes (S + 32) (List.replicate ms 0) (List.replicate ms 0) (List.replicate (max nl 1) 0) := by
  iintro ⟨⟨%a, Ha, Ma⟩, ⟨%b, Hb, Mb⟩, ⟨%c, Hc, Mc⟩⟩
  unfold jTypes
  iexists a, b, c
  rw [show S + 32 + 320#64 = S + 352 by bv_omega, show S + 32 + 328#64 = S + 360 by bv_omega,
    show S + 32 + 336#64 = S + 368 by bv_omega]
  simp only [List.length_replicate, List.map_replicate]
  rw [show BitVec.ofInt 32 0 = (0 : W) from rfl, codeBytes_zeros, show BitVec.ofNat 8 0 = (0 : Byte) from rfl]
  iframe Ha Hb Hc Ma Mb Mc
  ipureintro
  refine ⟨by simp, by simp; omega, by simp; omega, by simp; omega, ?_, ?_, ?_⟩
  · intro t ht; simp [List.mem_replicate] at ht; omega
  · intro t ht; simp [List.mem_replicate] at ht; omega
  · intro t ht; simp [List.mem_replicate] at ht; obtain ⟨-, rfl⟩ := ht; simp; omega

theorem jPcMap_init {S : Addr} {n : Nat} :
    (∃ p : Addr, ptsN (S + 56) (.own 1) rwPerm 8 p ∗ mblock p (4 * n) (List.replicate (4 * n) 0)) ⊢
      jPcMap (S + 32) (List.replicate n 0) := by
  iintro ⟨%a, Ha, Ma⟩
  unfold jPcMap
  iexists a
  rw [show S + 32 + 24#64 = S + 56 by bv_omega]
  simp only [List.length_replicate, List.map_replicate]
  rw [show BitVec.ofInt 32 0 = (0 : W) from rfl, codeBytes_zeros]
  iframe Ha Ma

theorem gbW_init {os : OS} {i : JIn} {S fp : Addr} {ms nl : Nat} (h1 : i.fc.maxStack = ms)
    (h2 : i.fc.nlocals = nl) :
    slots (S - 368) 46 ∗ osIs os ∗ stdStreams os ∗ errno ∗ allocInv ∗ jBuf (S + 32) [] ∗ jFailed (S + 32) false ∗
      jGuards (S + 32) [] 0 ∗
      jTypes (S + 32) (List.replicate ms 0) (List.replicate ms 0) (List.replicate (max nl 1) 0) ∗
      jFix (S + 32) [] ∗ ptsN (S + 32) (.own 1) rwPerm 8 fp ⊢ gbW os (S + 32) fp (.own 1) S (initState i) := by
  unfold gbW jCore initState
  rw [h1, h2]
  iintro ⟨Hs, Hos, HS, He, HA, Hb, HF, HG, HT, Hx, Hf⟩
  iframe Hs Hos HS He HA Hb HF HG Hx Hf
  iexact HT

set_option maxHeartbeats 16000000 in
/-- `400066c4`–`40006768`: the entry of `jit_compile`, up to the prologue emission. -/
theorem jc_entry {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {fp : Addr}
    {fi : FnInfo} {fb : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 960 ≤ (x 2).toNat)
    (h10 : x 10 = fp) (hfp : fp.toNat % 16 = 0) (hpm : pm.r = true) (hfc : i.fc = fi.fc) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ slots (x 2 - 960) 120 -∗ osIs os -∗
      stdStreams os -∗ errno -∗ allocInv -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      (∀ y, ⌜JcE x y (x 2 - 496) fp⌝ -∗ jcSv (x 2 - 496) x -∗
        (∃ w : BitVec 64, ptsN (x 2 - 496 + 8) (.own 1) rwPerm 8 w) -∗
        (∃ w : BitVec 64, ptsN (x 2 - 496 + 16) (.own 1) rwPerm 8 w) -∗ jS24 (x 2 - 496) -∗
        slots (x 2 - 496 + 384) 1 -∗ anyBytes (x 2 - 496 + 32 + 345#64) 7 -∗
        jcW os (x 2 - 496) fp fi.fbP fb (faState i (initState i)) -∗
        WP (AExpr.run ⟨&jit_compile+0xa4#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn Hs Hos HS He HA Hfb K
  ihave %hb := fnRo_bnd $$ Hfn
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  have hS : (x 2 - 496).toNat % 16 = 0 := by bv_omega
  ihave ⟨Hlo, Hs⟩ := (slots_split (a := x 2 - 960) (b := x 2 - 496) 58 62 (by bv_omega)).1 $$ Hs
  ihave ⟨HX12, Hlo⟩ := (slots_split (a := x 2 - 960) (b := x 2 - 496 - 368) 12 46 (by bv_omega)).1 $$ Hlo
  ihave ⟨Hg28, Hx18⟩ := (slots_split (a := x 2 - 496 - 368) (b := x 2 - 496 - 144) 28 18 (by bv_omega)).1 $$ Hlo
  iapply jc_save hx0 hsp hsl h10 $$ Hc Hs
  iintro %y %hy Hsv H0 H32 H384
  obtain ⟨y0, y2, y8, y10, y11, y12, y1, yr⟩ := hy
  ihave Hb := slots_any 44 _ $$ H32
  ihave ⟨%bs, %hbs, Hb⟩ := anyBytes_open _ _ $$ Hb
  iapply memset_spec y f rwPerm rfl rfl bs (by rw [hbs, y12]; rfl) y0 $$ Hc [Hb]
  · rw [y10]; iexact Hb
  iintro Hb %y' %hc'
  rw [hbs, y11, y1, y10, show BitVec.extractLsb' 0 8 (0 : BitVec 64) = (0 : Byte) from rfl]
  ihave ⟨HJ0, HJb, HJ24, HJf, HJde, HJg, HJ320, HJ328, HJ336, HJF, HJr⟩ := jz_split _ $$ Hb
  have g : JcE x y' (x 2 - 496) fp := by
    refine JcE.clob ⟨y0, y2, by rw [yr 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp, y8,
      fun j h1 h2 => yr j ?_ ?_ ?_ ?_ ?_ ?_⟩ (hc'.mono (by decide))
    all_goals (rintro rfl; revert h1 h2; decide)
  rw [show (1073768208#64 &&& ~~~1#64 : BitVec 64) = &jit_compile+0x4c#64 from rfl]
  ihave HJ24 := ptsN_mv (b := x 2 - 496 + 56) (by bv_omega) $$ HJ24
  ihave HJ320 := ptsN_mv (b := x 2 - 496 + 352) (by bv_omega) $$ HJ320
  ihave HJ328 := ptsN_mv (b := x 2 - 496 + 360) (by bv_omega) $$ HJ328
  ihave HJ336 := ptsN_mv (b := x 2 - 496 + 368) (by bv_omega) $$ HJ336
  iapply jc_allocs g hS hfp hpm $$ Hc HR HΦ Hfn Hx18 Hos HS He HA HJ0 HJ24 HJ320 HJ328 HJ336
  iintro %y2 %⟨g2, h2a, h2b⟩ Hx18 Hos HS He HA HJ0 HPc H352 H360 H368
  ihave HT := jTypes_init (S := x 2 - 496) (ms := fi.fc.maxStack) (nl := fi.fc.nlocals) (by omega) (by omega) $$ [H352 H360 H368]
  · iframe H352 H360 H368
  ihave Hlo := (slots_split (a := x 2 - 496 - 368) (b := x 2 - 496 - 144) 28 18 (by bv_omega)).2 $$ [Hg28 Hx18]
  · iframe Hg28 Hx18
  ihave HW := gbW_init (os := os) (i := i) (fp := fp) (ms := fi.fc.maxStack) (nl := fi.fc.nlocals) (by rw [hfc]) (by rw [hfc]) $$ [Hlo Hos HS He HA HJb HJF HJg HT HJf HJ0]
  · iframe Hlo Hos HS He HA HJb HJF HJg HT HJf HJ0
  iapply w_forgetAll (y := y2) (i := i) (s := initState i) g2.r0 (by rw [g2.r2]; exact hS) (by bv_omega)
    (by omega) h2a h2b (by rfl) hfc (by simp [TL, initState]) $$ Hc Hfn [HW]
  · rw [g2.r2]; iexact HW
  iintro %y3 %hc3 HW
  rw [g2.r2]
  ihave ⟨H0, H8, H16, H24⟩ := slots_four' _ $$ H0
  ihave H16 : (∃ w : BitVec 64, ptsN (x 2 - 496 + 16) (.own 1) rwPerm 8 w) $$ [H16]
  · icases H16 with ⟨%w, H⟩; iexists w; iapply ptsN_mv (a := x 2 - 496 + 8 + 8) (by bv_omega); iexact H
  ihave H24 : jS24 (x 2 - 496) $$ [H24]
  · icases H24 with ⟨%w, H⟩; iexists w; iapply ptsN_mv (a := x 2 - 496 + 8 + 8 + 8) (by bv_omega); iexact H
  ihave HPc := jPcMap_init $$ HPc
  iapply K $$ %y3 %(g2.clob hc3) Hsv H8 H16 H24 H384 HJr
  unfold jcW jcX
  iframe HW
  rw [show (faState i (initState i)).pcMap = List.replicate fi.fc.len 0 by simp [faState, initState, hfc]]
  rw [show (faState i (initState i)).deoptExit = 0 from rfl, show (faState i (initState i)).epilogue = 0 from rfl]
  iframe HPc Hfb HJde
  isplitl [HX12]
  · iapply slots_mv (a := x 2 - 960) (by bv_omega); iexact HX12
  · iexact H0

/-- `jit_compile` from entry up to the start of the exit sequence (0x6a78). -/
theorem jc_main {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {fp : Addr}
    {fi : FnInfo} {fb : List Byte}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hsl : 960 ≤ (x 2).toNat)
    (h10 : x 10 = fp) (hfp : fp.toNat % 16 = 0) (hpm : pm.r = true)
    (hh : i.helpers = helpersAddr) (hg : i.globals = globalsAddr)
    (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb) (hcs : i.consts = fi.consts)
    (hfbl : fi.fc.len ≤ fb.length) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ slots (x 2 - 960) 120 -∗ osIs os -∗
      stdStreams os -∗ errno -∗ allocInv -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      (∀ y, ⌜JcE x y (x 2 - 496) fp⌝ -∗ jcSv (x 2 - 496) x -∗
        (∃ w : BitVec 64, ptsN (x 2 - 496 + 8) (.own 1) rwPerm 8 w) -∗
        (∃ w : BitVec 64, ptsN (x 2 - 496 + 16) (.own 1) rwPerm 8 w) -∗ jS24 (x 2 - 496) -∗
        slots (x 2 - 496 + 384) 1 -∗ anyBytes (x 2 - 496 + 32 + 345#64) 7 -∗
        jcW os (x 2 - 496) fp fi.fbP fb (loopEnd i) -∗
        WP (AExpr.run ⟨&jit_compile+0x3b4#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HI #HΦ #Hfn Hs Hos HS He HA Hfb K
  iapply jc_entry hx0 hgp hsp hsl h10 hfp hpm hfc $$ Hc HR HΦ Hfn Hs Hos HS He HA Hfb
  iintro %y %g Hsv H8 H16 H24 H384 HJr HW
  iapply jc_body g hh hg hfc hti hfb hcs hfbl (by bv_omega) hpm hfp $$ Hc HR HI HΦ Hfn H8 H16 H24 HW
  iintro %y' %g' H8 H16 H24 HW
  iapply K $$ %y' %g' Hsv H8 H16 H24 H384 HJr HW

end

end JuicySteak.Jit
