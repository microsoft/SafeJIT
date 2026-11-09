import JuicySteak.Jit.GuardBin
import JuicySteak.Jit.LoadStackBin

/-! The binary spec of `load_double`. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The state after `patchTo a t`. -/
def patchRes (a t : Nat) (s : JS) : JS :=
  { s with buf := s.buf.set a (patchW (s.buf.getD a 0) (poff a t)),
           failed := s.failed || !patchOk (s.buf.getD a 0) (poff a t) }

def wFCVT (fr : Nat) : W := encR 0x69 0 T1 0 fr 0x53
def wFMV (fr : Nat) : W := encR 0x79 0 T1 0 fr 0x53

/-- The generic (untyped) case of `ldRest`, before its final patch. -/
def ldG1 (fr : Nat) (s : JS) : JS :=
  let s1 := { s with buf := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++
    [wFCVT fr] ++ [encJ 0 ZERO] }
  let s3 := deoptRes BGEU T0 S4 (patchRes (s.buf.length + 1) (s.buf.length + 5) s1)
  { s3 with buf := s3.buf ++ [wFMV fr] }

def ldG (fr : Nat) (s : JS) : JS := patchRes (s.buf.length + 4) (ldG1 fr s).buf.length (ldG1 fr s)

theorem exec_deoptIf_full (f3 a b : Nat) (i : JIn) (s : JS) : exec (deoptIf f3 a b) i s = ((), deoptRes f3 a b s) := by
  rw [← exec_deoptIf']

theorem exec_ldRest_int (fr : Nat) (i : JIn) (s : JS) :
    (exec (ldRest fr AT_INT) i s).2 = { s with buf := s.buf ++ [encI 0 T1 0 T1 0x1b] ++ [wFCVT fr] } := by
  simp [ldRest, exec_bind, SEXT_W, ADDIW, FCVT_D_W, wFCVT]

theorem exec_ldRest_dbl (fr : Nat) (i : JIn) (s : JS) :
    (exec (ldRest fr AT_DOUBLE) i s).2 = { s with buf := s.buf ++ [wFMV fr] } := by
  simp [ldRest, exec_bind, FMV_D_X, wFMV, AT_INT, AT_DOUBLE]

theorem exec_ldRest_gen (fr t : Nat) (i : JIn) (s : JS) (h1 : t ≠ AT_INT) (h2 : t ≠ AT_DOUBLE) :
    (exec (ldRest fr t) i s).2 = ldG fr s := by
  simp only [ldRest, if_neg h1, if_neg h2, exec_bind, SRLI, exec_put, exec_branchFwd, SEXT_W, ADDIW, FCVT_D_W,
    exec_jumpFwd, exec_patchHere, exec_patchTo, exec_deoptIf_full, FMV_D_X, ldG, ldG1, patchRes, wFCVT, wFMV]
  simp [deoptRes]

theorem addiw_m1 {n : Nat} (h : n + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (n + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 n := by
  have e : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
    rw [show ∀ v : BitVec 64, v + 18446744073709551615#64 = v - 1#64 from fun v => by bv_decide,
      BitVec.ofNat_add, BitVec.add_sub_cancel]
  have e2 : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, e2, sext_ofNat (by omega)]

theorem wFCVT_bv {fr : Nat} (hr : fr < 32) :
    wFCVT fr = 0xd2030053#32 ||| (BitVec.ofNat 64 fr).setWidth 32 <<< 7 := by
  have hv : BitVec.ofNat 64 fr < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have e : BitVec.ofNat 32 fr = (BitVec.ofNat 64 fr).setWidth 32 := by apply BitVec.eq_of_toNat_eq; simp
  rw [wFCVT, encR, e]; simp only [T1]; generalize BitVec.ofNat 64 fr = v at hv ⊢; bv_decide

theorem wFMV_bv {fr : Nat} (hr : fr < 32) :
    wFMV fr = 0xf2030053#32 ||| (BitVec.ofNat 64 fr).setWidth 32 <<< 7 := by
  have hv : BitVec.ofNat 64 fr < 32#64 := by apply BitVec.lt_def.2; simp; omega
  have e : BitVec.ofNat 32 fr = (BitVec.ofNat 64 fr).setWidth 32 := by apply BitVec.eq_of_toNat_eq; simp
  rw [wFMV, encR, e]; simp only [T1]; generalize BitVec.ofNat 64 fr = v at hv ⊢; bv_decide

theorem ldG_eq (fr : Nat) (s : JS) : ldG fr s =
    patchRes (s.buf.length + 4) ((deoptRes BGEU T0 S4 (patchRes (s.buf.length + 1) (s.buf.length + 5)
      { s with buf := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++
        [wFCVT fr] ++ [encJ 0 ZERO] })).buf.length + 1)
      { deoptRes BGEU T0 S4 (patchRes (s.buf.length + 1) (s.buf.length + 5)
          { s with buf := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++
            [wFCVT fr] ++ [encJ 0 ZERO] }) with
        buf := (deoptRes BGEU T0 S4 (patchRes (s.buf.length + 1) (s.buf.length + 5)
          { s with buf := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++
            [wFCVT fr] ++ [encJ 0 ZERO] })).buf ++ [wFMV fr] } := by
  unfold ldG ldG1; simp only [List.length_append, List.length_singleton]

variable [G : JuicyGS]

theorem f6_close {a : Addr} {w0 w1 w2 w3 w4 w5 : BitVec 64} : slots (a - 368) 40 ∗
    ptsN (a - 48) (.own 1) rwPerm 8 w0 ∗ ptsN (a - 40) (.own 1) rwPerm 8 w1 ∗ ptsN (a - 32) (.own 1) rwPerm 8 w2 ∗
    ptsN (a - 24) (.own 1) rwPerm 8 w3 ∗ ptsN (a - 16) (.own 1) rwPerm 8 w4 ∗ ptsN (a - 8) (.own 1) rwPerm 8 w5 ⊢
    slots (a - 368) 46 := by
  iintro ⟨H40, F0, F1, F2, F3, F4, F5⟩
  iapply (slots_split (a := a - 368) (b := a - 48) 40 6 (by bv_omega)).2; iframe H40
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F5
  simp only [slots]; iempintro

set_option maxHeartbeats 8000000 in
/-- `40005ab4`: restore the frame and tail-call `put(j, a1)`. -/
theorem ld_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {ws : List W} {w : W} {w3 : BitVec 64}
    (hy2 : y 2 = x 2 - 48) (hy8 : y 8 = x 10) (hw : (y 11).setWidth 32 = w)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 20 → y j = x j)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hl : ws.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 368) 40 -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 w3 -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jBuf (x 10) ws -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 368) 46 -∗ osIs os -∗ stdStreams os -∗ errno -∗
        allocInv -∗ jBuf (x 10) (ws ++ [w]) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&load_double+0x15c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ H40 F0 F1 F2 F3 F4 F5 Hos HS He HA HJ K
  sl_step Hc
  sl_step Hc with F4
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with F5
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with F3
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with F2
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc with F0
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have ey : Clobbers x z callerSaved := by
    intro j hj; subst hz
    by_cases a2 : j = 2; · subst a2; sl_simp; rw [hy2]; bv_omega
    by_cases a1 : j = 1; · subst a1; simp [updX]
    by_cases a8 : j = 8; · subst a8; simp [updX]
    by_cases a9 : j = 9; · subst a9; simp [updX]
    by_cases a18 : j = 18; · subst a18; simp [updX]
    by_cases a20 : j = 20; · subst a20; simp [updX]
    simp [updX, a1, a2, a8, a9, a18, a20, show j ≠ 10 from fun h => hj (by subst h; decide)]
    exact hy j hj a1 a2 a8 a9 a18 a20
  have hw' : (z 11).setWidth 32 = w := by subst hz; simpa [updX] using hw
  have z1 : z 1 = x 1 := by subst hz; simp [updX]
  have z2 : z 2 = x 2 := ey 2 (by decide)
  have z10 : z 10 = x 10 := by subst hz; simp [updX, hy8]
  ihave Hs := f6_close $$ [H40 F0 F1 F2 F3 F4 F5]
  · iframe H40 F0 F1 F2 F3 F4 F5
  ihave ⟨Hs22, Hs24⟩ := (slots_split (a := x 2 - 368) (b := x 2 - 192) 22 24 (by bv_omega)).1 $$ Hs
  iapply put_bin (x := z) (ws := ws) (by rw [ey 0 (by decide)]; exact hx0) (by rw [ey 3 (by decide)]; exact hgp)
    (by rw [z2]; exact hsp) hpm (by rw [z10]; exact hj) hl $$ Hc HR HΦ [Hs24] Hos HS He HA [HJ]
  · rw [z2]; iexact Hs24
  · rw [z10]; iexact HJ
  iintro %x' %hc Hsl Hos HS He HA HJ
  rw [z1]
  iapply K $$ %x' %(Clobbers.trans ey hc) [Hs22 Hsl] Hos HS He HA [HJ]
  · iapply (slots_split (a := x 2 - 368) (b := x 2 - 192) 22 24 (by bv_omega)).2; iframe Hs22
    rw [z2]; iexact Hsl
  rw [z10, hw']; iexact HJ

set_option maxHeartbeats 8000000 in
/-- `40005a70`: `put(j, s2)`, restore the frame and tail-call `patch_to(j, s3, len)`. -/
theorem ld_fin {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {s : JS} {w : W} {jd : Nat}
    (hy2 : y 2 = x 2 - 48) (hy8 : y 8 = x 10) (hw : (y 18).setWidth 32 = w) (hy19 : y 19 = BitVec.ofNat 64 jd)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 19 → j ≠ 20 → y j = x j)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hjd : jd < s.buf.length) (hl : s.buf.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 368) 40 -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jCore (x 10) s -∗ jKs x f os 46 (patchRes jd (s.buf.length + 1) { s with buf := s.buf ++ [w] }) Φ -∗
      WP (AExpr.run ⟨&load_double+0x118#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ H40 F0 F1 F2 F3 F4 F5 Hos HS He HA HC K
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zy : ∀ j, j ∉ callerSaved → j ≠ 1 → z j = y j := by
    intro j hj a1; subst hz; simp [updX, a1, show j ≠ 10 from fun h => hj (by subst h; decide),
      show j ≠ 11 from fun h => hj (by subst h; decide)]
  have zx : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 19 → j ≠ 20 → z j = x j := by
    intro j hj a1 a2 a8 a9 a18 a19 a20; rw [zy j hj a1, hy j hj a1 a2 a8 a9 a18 a19 a20]
  have z1 : z 1 = &load_double+0x124#64 := by subst hz; simp [updX]
  have z2 : z 2 = x 2 - 48 := by rw [zy 2 (by decide) (by decide), hy2]
  have z10 : z 10 = x 10 := by subst hz; simp [updX, hy8]
  have hw1 : (z 11).setWidth 32 = w := by subst hz; simpa [updX] using hw
  ihave ⟨H16, Hp⟩ := (slots_split (a := x 2 - 368) (b := x 2 - 240) 16 24 (by bv_omega)).1 $$ H40
  iapply put_bin (x := z) (ws := s.buf)
    (by rw [zx 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hx0)
    (by rw [zx 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hgp)
    (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) hl $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
  · rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
  · rw [z10]; iexact HJ
  iintro %x3 %hc3 Hp Hos HS He HA HJ
  rw [z1, show (&load_double+0x124#64 &&& 18446744073709551614#64) = &load_double+0x124#64 from rfl]
  have u8 : x3 8 = x 10 := by rw [hc3 8 (by decide), zy 8 (by decide) (by decide), hy8]
  have u2 : x3 2 = x 2 - 48 := by rw [hc3 2 (by decide), z2]
  have u19 : x3 19 = BitVec.ofNat 64 jd := by rw [hc3 19 (by decide), zy 19 (by decide) (by decide), hy19]
  have ux : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 19 → j ≠ 20 → x3 j = x j := by
    intro j hj a1 a2 a8 a9 a18 a19 a20; rw [hc3 j hj, zx j hj a1 a2 a8 a9 a18 a19 a20]
  rw [z10, hw1]
  unfold jBuf; icases HJ with ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
  sl_step Hc with Hlen
  all_goals try (rw [u8]; bv_omega)
  sl_step Hc
  sl_step Hc with F4
  all_goals try (rw [u2]; bv_omega)
  sl_step Hc with F5
  all_goals try (rw [u2]; bv_omega)
  sl_step Hc with F3
  all_goals try (rw [u2]; bv_omega)
  sl_step Hc with F2
  all_goals try (rw [u2]; bv_omega)
  sl_step Hc with F0
  all_goals try (rw [u2]; bv_omega)
  sl_step Hc
  sl_step Hc with F1
  all_goals try (rw [u2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have ecl : Clobbers x u callerSaved := by
    intro j hj; subst hu
    by_cases a2 : j = 2; · subst a2; sl_simp; rw [u2]; bv_omega
    by_cases a1 : j = 1; · subst a1; simp [updX]
    by_cases a8 : j = 8; · subst a8; simp [updX]
    by_cases a9 : j = 9; · subst a9; simp [updX]
    by_cases a18 : j = 18; · subst a18; simp [updX]
    by_cases a19 : j = 19; · subst a19; simp [updX]
    by_cases a20 : j = 20; · subst a20; simp [updX]
    simp [updX, a1, a2, a8, a9, a18, a19, a20, show j ≠ 10 from fun h => hj (by subst h; decide),
      show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 12 from fun h => hj (by subst h; decide)]
    exact ux j hj a1 a2 a8 a9 a18 a19 a20
  have hu0 : u 0 = 0 := by rw [ecl 0 (by decide)]; exact hx0
  have hu1 : u 1 = x 1 := ecl 1 (by decide)
  have hu10 : u 10 = x 10 := by subst hu; simp [updX, u8]
  have hu11 : u 11 = BitVec.ofNat 64 jd := by subst hu; simp [updX, u19]
  have hu12 : u 12 = BitVec.ofNat 64 (s.buf.length + 1) := by
    subst hu; simp [updX]; rw [sext_ofNat (by omega)]
  ihave Hs := f6_close $$ [H16 Hp F0 F1 F2 F3 F4 F5]
  · iframe F0 F1 F2 F3 F4 F5
    iapply (slots_split (a := x 2 - 368) (b := x 2 - 240) 16 24 (by bv_omega)).2; iframe H16
    rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
  iapply patch_bin (x := u) (ws := s.buf ++ [w]) (fb := s.failed) (at_ := jd) (t := s.buf.length + 1) hu0
    (by simp; omega) (by omega) (by rw [hu10]; exact hj) hu11 hu12 $$ Hc [Hbp Hlen Hcap Hold] [HF]
  · rw [hu10]; unfold jBuf; iexists b; iexists cap; iexists rest
    isplitr; · ipureintro; exact hinv
    iframe Hbp Hlen Hcap Hold
  · rw [hu10]; iexact HF
  iintro %x' %hc HJ HF
  rw [hu1]
  iapply K $$ %x' %(Clobbers.trans ecl hc) [Hs] Hos HS He HA [HJ HF HG HT]
  · iapply slots_mv (by bv_omega) $$ Hs
  unfold jCore patchRes; dsimp only; rw [hu10]; iframe HJ HF HG HT

set_option maxHeartbeats 8000000 in
/-- `40005a28`: the inline `deopt_if(j, BGEU, T0, S4)`, then `ld_fin`. -/
theorem ld_deopt {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {s : JS} {w : W} {jd : Nat}
    (hy2 : y 2 = x 2 - 48) (hy8 : y 8 = x 10) (hw : (y 18).setWidth 32 = w) (hy19 : y 19 = BitVec.ofNat 64 jd)
    (hy20 : y 20 = 1#64)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 19 → j ≠ 20 → y j = x j)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hjd : jd < s.buf.length) (hl : s.buf.length + 2 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 368) 40 -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jCore (x 10) s -∗
      jKs x f os 46 (patchRes jd ((deoptRes BGEU T0 S4 s).buf.length + 1)
        { deoptRes BGEU T0 S4 s with buf := (deoptRes BGEU T0 S4 s).buf ++ [w] }) Φ -∗
      WP (AExpr.run ⟨&load_double+0xd0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ H40 F0 F1 F2 F3 F4 F5 Hos HS He HA HC K
  have hy0 : y 0 = 0 := by
    rw [hy 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
  have hy3 : y 3 = gpAddr := by
    rw [hy 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  unfold jGuards
  icases HG with ⟨%vs, %hv, Hgs, Hng, Htot⟩
  obtain ⟨hg64, hvs, htk⟩ := hv
  sl_step Hc with Hng
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_step Hc
  rw [sext_ofNat (show s.guards.length < 2 ^ 31 by omega)] at *
  sl_cases hfull
  · have h64 : s.guards.length = 64 := by
      have := congrArg BitVec.toNat hfull; simp at this; omega
    unfold jFailed
    sl_step Hc with HF
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    rw [hy20]
    sl_regs u hu
    rw [deoptRes, if_pos h64]
    iapply ld_fin (x := x) (y := u) (s := { s with failed := true }) (w := w) (jd := jd)
      (by subst hu; simp [updX, hy2]) (by subst hu; simp [updX, hy8]) (by subst hu; simpa [updX] using hw)
      (by subst hu; simp [updX, hy19])
      (fun j a0 a1 a2 a8 a9 a18 a19 a20 => by
        subst hu
        simp [updX, show j ≠ 15 from fun h => a0 (by subst h; decide), a9]
        exact hy j a0 a1 a2 a8 a9 a18 a19 a20) hx0 hgp hsp hpm hj hjd (by dsimp only; omega)
      $$ Hc HR HΦ H40 F0 F1 F2 F3 F4 F5 Hos HS He HA [HJ HF Hgs Hng Htot HT] K
    unfold jCore
    dsimp only
    iframe HJ HT
    isplitl [HF]
    · unfold jFailed; simp; iexact HF
    unfold jGuards
    iexists vs
    isplitr; · ipureintro; exact ⟨hg64, hvs, htk⟩
    iframe Hgs; iframe Htot; iexact Hng
  · have hn : s.guards.length < 64 := by
      have : s.guards.length ≠ 64 := fun e => hfull (by rw [e])
      omega
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hng
    all_goals try (rw [hy8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have zy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 9 → z j = y j := by
      intro j hj a1 a9; subst hz; simp [updX, a1, a9, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 15 from fun h => hj (by subst h; decide)]
    have z1 : z 1 = &load_double+0xf4#64 := by subst hz; simp [updX]
    have z2 : z 2 = x 2 - 48 := by rw [zy 2 (by decide) (by decide) (by decide), hy2]
    have z8 : z 8 = x 10 := by rw [zy 8 (by decide) (by decide) (by decide), hy8]
    have z18 : z 18 = y 18 := zy 18 (by decide) (by decide) (by decide)
    have z19 : z 19 = BitVec.ofNat 64 jd := by rw [zy 19 (by decide) (by decide) (by decide), hy19]
    have z20 : z 20 = 1#64 := by rw [zy 20 (by decide) (by decide) (by decide), hy20]
    have z9 : z 9 = BitVec.ofNat 64 s.guards.length := by subst hz; simp [updX]
    have z10 : z 10 = x 10 := by subst hz; simp [updX, hy8]
    have hw3 : (z 11).setWidth 32 = encB 0 S4 T0 BGEU := by subst hz; sl_simp; decide
    have zx : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 19 → j ≠ 20 → z j = x j := by
      intro j hj a1 a2 a8 a9 a18 a19 a20; rw [zy j hj a1 a9, hy j hj a1 a2 a8 a9 a18 a19 a20]
    ihave ⟨Hsl, Hp⟩ := (slots_split (a := x 2 - 368) (b := x 2 - 240) 16 24 (by bv_omega)).1 $$ H40
    iapply put_bin (x := z) (ws := s.buf)
      (by rw [zy 0 (by decide) (by decide) (by decide)]; exact hy0)
      (by rw [zy 3 (by decide) (by decide) (by decide)]; exact hy3)
      (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) (by omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
    · rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
    · rw [z10]; iexact HJ
    iintro %x3 %hc3 Hp Hos HS He HA HJ
    rw [z1, show (&load_double+0xf4#64 &&& 18446744073709551614#64) = &load_double+0xf4#64 from rfl]
    have u8 : x3 8 = x 10 := by rw [hc3 8 (by decide), z8]
    have u9 : x3 9 = BitVec.ofNat 64 s.guards.length := by rw [hc3 9 (by decide), z9]
    rw [z10] at *
    unfold jBuf; icases HJ with ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
    ihave ⟨Hg, Hgk⟩ := code_upd vs [] (x 10 + 56#64) s.guards.length (by omega) $$ [Hgs]
    · rw [List.append_nil]; iexact Hgs
    sl_step Hc with Hlen
    all_goals try (rw [u8]; bv_omega)
    sl_step Hc with Htot
    all_goals try (rw [u8]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hg
    all_goals try (rw [u8, u9, show ∀ a : BitVec 64, a <<< 2#6 = a * 4 from fun a => by bv_decide]; bv_omega)
    sl_step Hc
    sl_step Hc with Htot
    all_goals try (rw [u8]; bv_omega)
    sl_regs u hu
    simp only [List.length_append, List.length_singleton] at *
    rw [ex_sext_add, ex_sext_add, ex_ofNat_add1, ofNat_add_m1, ofNat_add_one] at *
    ihave Hgs := Hgk $$ %(BitVec.ofNat 32 s.buf.length) Hg
    rw [deoptRes, if_neg (by omega)]
    iapply ld_fin (x := x) (y := u) (w := w) (jd := jd) (s := { s with buf := s.buf ++ [encB 0 S4 T0 BGEU], guards := s.guards ++ [s.buf.length], nguardsTotal := s.nguardsTotal + 1 })
      (by subst hu; simp [updX]; rw [hc3 2 (by decide), z2]; try bv_omega)
      (by subst hu; simp [updX]; exact u8)
      (by subst hu; simp [updX]; rw [hc3 18 (by decide), z18]; exact hw)
      (by subst hu; simp [updX]; rw [hc3 19 (by decide), z19])
      (fun j hj a1 a2 a8 a9 a18 a19 a20 => by
        subst hu
        simp [updX, a9, show j ≠ 14 from fun h => hj (by subst h; decide),
          show j ≠ 15 from fun h => hj (by subst h; decide)]
        rw [hc3 j hj, zx j hj a1 a2 a8 a9 a18 a19 a20]) hx0 hgp hsp hpm hj (by simp; omega) (by simp; omega)
      $$ Hc HR HΦ [Hsl Hp] F0 F1 F2 F3 F4 F5 Hos HS He HA [Hbp Hlen Hcap Hold HF Hgs Hng Htot HT] K
    · iapply (slots_split (a := x 2 - 368) (b := x 2 - 240) 16 24 (by bv_omega)).2; iframe Hsl; rw [z2]
      iapply slots_mv (by bv_omega) $$ Hp
    unfold jCore
    dsimp only
    iframe HT HF
    isplitl [Hbp Hlen Hcap Hold]
    · unfold jBuf; iexists b; iexists cap; iexists rest
      rw [hw3] at hinv ⊢
      isplitr; · ipureintro; simpa using hinv
      simp only [List.length_append, List.length_singleton]
      iframe Hbp Hlen Hcap Hold
    unfold jGuards
    iexists vs.set s.guards.length (BitVec.ofNat 32 s.buf.length)
    isplitr
    · ipureintro
      refine ⟨by simp; omega, by simp [hvs], ?_⟩
      rw [List.length_append, List.length_singleton, take_set_succ _ _ _ (by omega), htk]; simp
    rw [List.append_nil]
    iframe Hgs
    simp only [List.length_append, List.length_singleton]
    iframe Hng; iexact Htot

set_option maxHeartbeats 8000000 in
/-- `400059ec`: emit `fcvt.d.w fr, t1` and the forward jump, patch the `bne`, then `ld_deopt`. -/
theorem ld_gen2 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {s : JS} {fr : Nat}
    (hy2 : y 2 = x 2 - 48) (hy8 : y 8 = x 10) (hy9 : y 9 = BitVec.ofNat 64 fr <<< 7)
    (hw : (y 18).setWidth 32 = wFMV fr) (hy19 : y 19 = BitVec.ofNat 64 (s.buf.length + 2)) (hy20 : y 20 = 1#64)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 19 → j ≠ 20 → y j = x j)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hr : fr < 32) (hl : s.buf.length + 8 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 368) 40 -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 (x 19) -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jCore (x 10) { s with buf := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] } -∗
      jKs x f os 46 (ldG fr s) Φ -∗
      WP (AExpr.run ⟨&load_double+0x94#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ H40 F0 F1 F2 F3 F4 F5 Hos HS He HA HC K
  have hy0 : y 0 = 0 := by
    rw [hy 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
  have hy3 : y 3 = gpAddr := by
    rw [hy 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp
  have hv : BitVec.ofNat 64 fr < 32#64 := by apply BitVec.lt_def.2; simp; omega
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  dsimp only
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have zy : ∀ j, j ∉ callerSaved → j ≠ 1 → z j = y j := by
    intro j hj a1; subst hz; simp [updX, a1, show j ≠ 10 from fun h => hj (by subst h; decide),
      show j ≠ 11 from fun h => hj (by subst h; decide)]
  have z1 : z 1 = &load_double+0xac#64 := by subst hz; simp [updX]
  have z2 : z 2 = x 2 - 48 := by rw [zy 2 (by decide) (by decide), hy2]
  have z10 : z 10 = x 10 := by subst hz; simp [updX, hy8]
  have hw1 : (z 11).setWidth 32 = wFCVT fr := by
    subst hz; sl_simp; rw [hy9, wFCVT_bv hr]; generalize BitVec.ofNat 64 fr = v at hv ⊢; bv_decide
  ihave ⟨H16, Hp⟩ := (slots_split (a := x 2 - 368) (b := x 2 - 240) 16 24 (by bv_omega)).1 $$ H40
  iapply put_bin (x := z) (ws := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b])
    (by rw [zy 0 (by decide) (by decide)]; exact hy0) (by rw [zy 3 (by decide) (by decide)]; exact hy3)
    (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) (by simp; omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
  · rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
  · rw [z10]; iexact HJ
  iintro %x3 %hc3 Hp Hos HS He HA HJ
  rw [z1, show (&load_double+0xac#64 &&& 18446744073709551614#64) = &load_double+0xac#64 from rfl]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have ux : ∀ j, j ∉ callerSaved → j ≠ 1 → u j = x3 j := by
    intro j hj a1; subst hu; simp [updX, a1, show j ≠ 10 from fun h => hj (by subst h; decide),
      show j ≠ 11 from fun h => hj (by subst h; decide)]
  have u1 : u 1 = &load_double+0xb8#64 := by subst hu; simp [updX]
  have u2 : u 2 = x 2 - 48 := by rw [ux 2 (by decide) (by decide), hc3 2 (by decide), z2]
  have u10 : u 10 = x 10 := by subst hu; simp [updX]; rw [hc3 8 (by decide), zy 8 (by decide) (by decide), hy8]
  have h30 : x3 0 = 0 := by rw [hc3 0 (by decide), zy 0 (by decide) (by decide)]; exact hy0
  have hw2 : (u 11).setWidth 32 = encJ 0 ZERO := by subst hu; sl_simp; (try rw [h30]); decide
  iapply put_bin (x := u) (ws := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++
      [(z 11).setWidth 32])
    (by rw [ux 0 (by decide) (by decide), hc3 0 (by decide), zy 0 (by decide) (by decide)]; exact hy0)
    (by rw [ux 3 (by decide) (by decide), hc3 3 (by decide), zy 3 (by decide) (by decide)]; exact hy3)
    (by rw [u2]; bv_omega) hpm (by rw [u10]; exact hj) (by simp; omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
  · rw [u2]; iapply slots_mv (by rw [z2]) $$ Hp
  · rw [u10]; rw [z10]; iexact HJ
  iintro %x4 %hc4 Hp Hos HS He HA HJ
  rw [u1, show (&load_double+0xb8#64 &&& 18446744073709551614#64) = &load_double+0xb8#64 from rfl]
  have v8 : x4 8 = x 10 := by
    rw [hc4 8 (by decide), ux 8 (by decide) (by decide), hc3 8 (by decide), zy 8 (by decide) (by decide), hy8]
  have v2 : x4 2 = x 2 - 48 := by rw [hc4 2 (by decide), u2]
  have v19 : x4 19 = BitVec.ofNat 64 (s.buf.length + 2) := by
    rw [hc4 19 (by decide), ux 19 (by decide) (by decide), hc3 19 (by decide), zy 19 (by decide) (by decide), hy19]
  have vx : ∀ j, j ∉ callerSaved → j ≠ 1 → x4 j = y j := by
    intro j hj a1; rw [hc4 j hj, ux j hj a1, hc3 j hj, zy j hj a1]
  rw [u10, hw1, hw2]
  unfold jBuf; icases HJ with ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
  sl_step Hc with Hlen
  all_goals try (rw [v8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  simp only [List.length_append, List.length_singleton] at *
  have hv0 : v 0 = 0 := by subst hv; simp [updX]; rw [vx 0 (by decide) (by decide)]; exact hy0
  have hv1 : v 1 = &load_double+0xd0#64 := by subst hv; simp [updX]
  have hv10 : v 10 = x 10 := by subst hv; simp [updX, v8]
  have hv11 : v 11 = BitVec.ofNat 64 (s.buf.length + 1) := by
    subst hv; simp [updX, v19]; exact addiw_m1 (by omega)
  have hv12 : v 12 = BitVec.ofNat 64 (s.buf.length + 5) := by
    subst hv; simp [updX]; rw [sext_ofNat (by omega)]
  have hv19 : v 19 = BitVec.ofNat 64 (s.buf.length + 4) := by
    subst hv; simp [updX]; rw [sext_ofNat (by omega), show s.buf.length + 5 = s.buf.length + 4 + 1 by omega]
    exact addiw_m1 (by omega)
  have vy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 19 → v j = y j := by
    intro j hj a1 a19; subst hv; simp [updX, a1, a19, show j ≠ 10 from fun h => hj (by subst h; decide),
      show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 12 from fun h => hj (by subst h; decide)]
    exact vx j hj a1
  iapply patch_bin (x := v) (ws := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++
      [encI 0 T1 0 T1 0x1b] ++ [wFCVT fr] ++ [encJ 0 ZERO]) (fb := s.failed) (at_ := s.buf.length + 1) (t := s.buf.length + 5) hv0
    (by simp) (by omega) (by rw [hv10]; exact hj) hv11 hv12 $$ Hc [Hbp Hlen Hcap Hold] [HF]
  · rw [hv10]; unfold jBuf; iexists b; iexists cap; iexists rest
    simp only [List.length_append, List.length_singleton]
    isplitr; · ipureintro; exact hinv
    iframe Hbp Hlen Hcap Hold
  · rw [hv10]; iexact HF
  iintro %x5 %hc5 HJ HF
  rw [hv1, show (&load_double+0xd0#64 &&& 18446744073709551614#64) = &load_double+0xd0#64 from rfl, ldG_eq]
  iapply ld_deopt (x := x) (y := x5) (jd := s.buf.length + 4)
    (by rw [hc5 2 (by decide), vy 2 (by decide) (by decide) (by decide), hy2])
    (by rw [hc5 8 (by decide), vy 8 (by decide) (by decide) (by decide), hy8])
    (by rw [hc5 18 (by decide), vy 18 (by decide) (by decide) (by decide), hw])
    (by rw [hc5 19 (by decide), hv19])
    (by rw [hc5 20 (by decide), vy 20 (by decide) (by decide) (by decide), hy20])
    (fun j hj a1 a2 a8 a9 a18 a19 a20 => by rw [hc5 j hj, vy j hj a1 a19, hy j hj a1 a2 a8 a9 a18 a19 a20])
    hx0 hgp hsp hpm hj (by simp [patchRes]) (by simp [patchRes]; omega)
    $$ Hc HR HΦ [H16 Hp] F0 F1 F2 F3 F4 F5 Hos HS He HA [HJ HF HG HT] K
  · iapply (slots_split (a := x 2 - 368) (b := x 2 - 240) 16 24 (by bv_omega)).2; iframe H16
    iapply slots_mv (by rw [u2]; bv_omega) $$ Hp
  unfold jCore patchRes; dsimp only; (try rw [hv10])
  (try simp only [List.length_append, List.length_singleton])
  iframe HJ HF HG HT

set_option maxHeartbeats 8000000 in
/-- `400059b4`: the untyped case of `load_double`: emit `srli`, `bne` and `sext.w`, then `ld_gen2`. -/
theorem ld_gen1 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {s : JS} {fr : Nat} {w3 : BitVec 64}
    (hy2 : y 2 = x 2 - 48) (hy8 : y 8 = x 10) (hy9 : y 9 = BitVec.ofNat 64 fr <<< 7)
    (hw : (y 18).setWidth 32 = wFMV fr) (hy20 : y 20 = 1#64)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → j ≠ 20 → y j = x j)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hr : fr < 32) (hl : s.buf.length + 8 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 368) 40 -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 w3 -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jCore (x 10) s -∗ jKs x f os 46 (ldG fr s) Φ -∗
      WP (AExpr.run ⟨&load_double+0x5c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ H40 F0 F1 F2 F3 F4 F5 Hos HS He HA HC K
  have hy0 : y 0 = 0 := by
    rw [hy 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
  have hy3 : y 3 = gpAddr := by
    rw [hy 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp
  have hy19 : y 19 = x 19 := hy 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with F1
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
  rw [hy19]
  sl_regs z hz
  have zy : ∀ j, j ∉ callerSaved → j ≠ 1 → z j = y j := by
    intro j hj a1; subst hz; simp [updX, a1, show j ≠ 10 from fun h => hj (by subst h; decide),
      show j ≠ 11 from fun h => hj (by subst h; decide)]
  have z1 : z 1 = &load_double+0x70#64 := by subst hz; simp [updX]
  have z2 : z 2 = x 2 - 48 := by rw [zy 2 (by decide) (by decide), hy2]
  have z10 : z 10 = x 10 := by subst hz; simp [updX, hy8]
  have hw1 : (z 11).setWidth 32 = encI 48 T1 5 T0 0x13 := by subst hz; sl_simp; decide
  ihave ⟨H16, Hp⟩ := (slots_split (a := x 2 - 368) (b := x 2 - 240) 16 24 (by bv_omega)).1 $$ H40
  iapply put_bin (x := z) (ws := s.buf)
    (by rw [zy 0 (by decide) (by decide)]; exact hy0) (by rw [zy 3 (by decide) (by decide)]; exact hy3)
    (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) (by omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
  · rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
  · rw [z10]; iexact HJ
  iintro %x3 %hc3 Hp Hos HS He HA HJ
  rw [z1, show (&load_double+0x70#64 &&& 18446744073709551614#64) = &load_double+0x70#64 from rfl]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs u hu
  have ux : ∀ j, j ∉ callerSaved → j ≠ 1 → u j = x3 j := by
    intro j hj a1; subst hu; simp [updX, a1, show j ≠ 10 from fun h => hj (by subst h; decide),
      show j ≠ 11 from fun h => hj (by subst h; decide)]
  have uy : ∀ j, j ∉ callerSaved → j ≠ 1 → u j = y j := by
    intro j hj a1; rw [ux j hj a1, hc3 j hj, zy j hj a1]
  have u1 : u 1 = &load_double+0x80#64 := by subst hu; simp [updX]
  have u2 : u 2 = x 2 - 48 := by rw [uy 2 (by decide) (by decide), hy2]
  have u10 : u 10 = x 10 := by subst hu; simp [updX]; rw [hc3 8 (by decide), zy 8 (by decide) (by decide), hy8]
  have hw2 : (u 11).setWidth 32 = encB 0 S4 T0 BNE := by subst hu; sl_simp; decide
  iapply put_bin (x := u) (ws := s.buf ++ [(z 11).setWidth 32])
    (by rw [uy 0 (by decide) (by decide)]; exact hy0) (by rw [uy 3 (by decide) (by decide)]; exact hy3)
    (by rw [u2]; bv_omega) hpm (by rw [u10]; exact hj) (by simp; omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
  · rw [u2]; iapply slots_mv (by rw [z2]) $$ Hp
  · rw [u10, z10]; iexact HJ
  iintro %x4 %hc4 Hp Hos HS He HA HJ
  rw [u1, show (&load_double+0x80#64 &&& 18446744073709551614#64) = &load_double+0x80#64 from rfl]
  have vy : ∀ j, j ∉ callerSaved → j ≠ 1 → x4 j = y j := by intro j hj a1; rw [hc4 j hj, uy j hj a1]
  have v8 : x4 8 = x 10 := by rw [vy 8 (by decide) (by decide), hy8]
  rw [u10, hw1, hw2]
  unfold jBuf; icases HJ with ⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hlen
  all_goals try (rw [v8]; bv_omega)
  sl_step Hc
  sl_regs v hv
  simp only [List.length_append, List.length_singleton] at *
  have vy' : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 19 → v j = y j := by
    intro j hj a1 a19; subst hv; simp [updX, a1, a19, show j ≠ 10 from fun h => hj (by subst h; decide),
      show j ≠ 11 from fun h => hj (by subst h; decide)]
    exact vy j hj a1
  have hv1 : v 1 = &load_double+0x94#64 := by subst hv; simp [updX]
  have hv2 : v 2 = x 2 - 48 := by rw [vy' 2 (by decide) (by decide) (by decide), hy2]
  have hv10 : v 10 = x 10 := by subst hv; simp [updX, v8]
  have hv19 : v 19 = BitVec.ofNat 64 (s.buf.length + 2) := by subst hv; simp [updX]; rw [sext_ofNat (by omega)]
  have hw3 : (v 11).setWidth 32 = encI 0 T1 0 T1 0x1b := by subst hv; sl_simp; decide
  iapply put_bin (x := v) (ws := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE])
    (by rw [vy' 0 (by decide) (by decide) (by decide)]; exact hy0)
    (by rw [vy' 3 (by decide) (by decide) (by decide)]; exact hy3)
    (by rw [hv2]; bv_omega) hpm (by rw [hv10]; exact hj) (by simp; omega)
    $$ Hc HR HΦ [Hp] Hos HS He HA [Hbp Hlen Hcap Hold]
  · rw [hv2]; iapply slots_mv (by rw [u2]) $$ Hp
  · rw [hv10]; unfold jBuf; iexists b; iexists cap; iexists rest
    simp only [List.length_append, List.length_singleton]
    isplitr; · ipureintro; exact hinv
    iframe Hbp Hlen Hcap Hold
  iintro %x5 %hc5 Hp Hos HS He HA HJ
  rw [hv1, show (&load_double+0x94#64 &&& 18446744073709551614#64) = &load_double+0x94#64 from rfl]
  iapply ld_gen2 (x := x) (y := x5) (s := s)
    (by rw [hc5 2 (by decide), hv2]) (by rw [hc5 8 (by decide), vy' 8 (by decide) (by decide) (by decide), hy8])
    (by rw [hc5 9 (by decide), vy' 9 (by decide) (by decide) (by decide), hy9])
    (by rw [hc5 18 (by decide), vy' 18 (by decide) (by decide) (by decide), hw])
    (by rw [hc5 19 (by decide), hv19])
    (by rw [hc5 20 (by decide), vy' 20 (by decide) (by decide) (by decide), hy20])
    (fun j hj a1 a2 a8 a9 a18 a19 a20 => by rw [hc5 j hj, vy' j hj a1 a19, hy j hj a1 a2 a8 a9 a18 a20])
    hx0 hgp hsp hpm hj hr hl
    $$ Hc HR HΦ [H16 Hp] F0 F1 F2 F3 F4 F5 Hos HS He HA [HJ HF HG HT] K
  · iapply (slots_split (a := x 2 - 368) (b := x 2 - 240) 16 24 (by bv_omega)).2; iframe H16
    iapply slots_mv (by rw [hv2]; bv_omega) $$ Hp
  unfold jCore; dsimp only; rw [hv10, hw3]; iframe HJ HF HG HT

set_option maxHeartbeats 8000000 in
/-- `40005984`: after `load_stack`, dispatch on the static type of slot `k`. -/
theorem ld_disp {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS} {fr k : Nat}
    {w3 : BitVec 64} (hy2 : y 2 = x 2 - 48) (hy8 : y 8 = x 10) (hy9 : y 9 = BitVec.ofNat 64 fr)
    (hy18 : y 18 = BitVec.ofNat 64 k)
    (hy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → y j = x j)
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : (x 10).toNat % 8 = 0) (hr : fr < 32) (hk : k < s.stype.length) (hl : s.buf.length + 8 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - 368) 40 -∗ ptsN (x 2 - 48) (.own 1) rwPerm 8 (x 20) -∗
      ptsN (x 2 - 40) (.own 1) rwPerm 8 w3 -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 (x 18) -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      jCore (x 10) s -∗ jKs x f os 46 (exec (ldRest fr (s.stype.getD k 0)) i s).2 Φ -∗
      WP (AExpr.run ⟨&load_double+0x2c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ H40 F0 F1 F2 F3 F4 F5 Hos HS He HA HC K
  have hy0 : y 0 = 0 := by
    rw [hy 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0
  have hy3 : y 3 = gpAddr := by
    rw [hy 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp
  have hv : BitVec.ofNat 64 fr < 32#64 := by apply BitVec.lt_def.2; simp; omega
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  ihave ⟨%ps, %ht, Hps, Hk, Hcl⟩ := ty_read (x 10) k hk $$ HT
  sl_step Hc with Hps
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [hy18]; done)
  sl_step Hc
  have tv : ∀ c : Nat, c < 256 → BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD k 0)) = BitVec.ofNat 64 c →
      s.stype.getD k 0 = c := by
    intro c hc e; have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this; omega
  sl_cases hi
  · have h1 : s.stype.getD k 0 = AT_INT := tv 1 (by decide) (by simpa [hy0] using hi)
    ihave HT := Hcl $$ Hps Hk
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have zy : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 9 → j ≠ 20 → z j = y j := by
      intro j hj a1 a9 a20; subst hz; simp [updX, a1, a9, a20, show j ≠ 10 from fun h => hj (by subst h; decide),
        show j ≠ 11 from fun h => hj (by subst h; decide), show j ≠ 12 from fun h => hj (by subst h; decide),
        show j ≠ 15 from fun h => hj (by subst h; decide)]
    have z1 : z 1 = &load_double+0x18c#64 := by subst hz; simp [updX]
    have z2 : z 2 = x 2 - 48 := by rw [zy 2 (by decide) (by decide) (by decide) (by decide), hy2]
    have z10 : z 10 = x 10 := by subst hz; simp [updX, hy8]
    have z9 : z 9 = BitVec.ofNat 64 fr <<< 7 := by
      subst hz; sl_simp; rw [hy9]; generalize BitVec.ofNat 64 fr = v at hv ⊢; bv_decide
    have hw1 : (z 11).setWidth 32 = encI 0 T1 0 T1 0x1b := by subst hz; sl_simp; decide
    ihave ⟨H16, Hp⟩ := (slots_split (a := x 2 - 368) (b := x 2 - 240) 16 24 (by bv_omega)).1 $$ H40
    iapply put_bin (x := z) (ws := s.buf)
      (by rw [zy 0 (by decide) (by decide) (by decide) (by decide)]; exact hy0)
      (by rw [zy 3 (by decide) (by decide) (by decide) (by decide)]; exact hy3)
      (by rw [z2]; bv_omega) hpm (by rw [z10]; exact hj) (by omega) $$ Hc HR HΦ [Hp] Hos HS He HA [HJ]
    · rw [z2]; iapply slots_mv (by bv_omega) $$ Hp
    · rw [z10]; iexact HJ
    iintro %x3 %hc3 Hp Hos HS He HA HJ
    rw [z1, show (&load_double+0x18c#64 &&& 18446744073709551614#64) = &load_double+0x18c#64 from rfl]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs u hu
    have ux : ∀ j, j ∉ callerSaved → j ≠ 1 → u j = x3 j := by
      intro j hj a1; subst hu; simp [updX, a1, show j ≠ 11 from fun h => hj (by subst h; decide)]
    have hw2 : (u 11).setWidth 32 = wFCVT fr := by
      subst hu; sl_simp; rw [hc3 9 (by decide), z9, wFCVT_bv hr]; generalize BitVec.ofNat 64 fr = v at hv ⊢; bv_decide
    iapply ld_tail (x := x) (y := u) (ws := s.buf ++ [(z 11).setWidth 32]) (w := wFCVT fr)
      (by rw [ux 2 (by decide) (by decide), hc3 2 (by decide), z2])
      (by rw [ux 8 (by decide) (by decide), hc3 8 (by decide), zy 8 (by decide) (by decide) (by decide) (by decide), hy8])
      hw2
      (fun j hj a1 a2 a8 a9 a18 a20 => by
        rw [ux j hj a1, hc3 j hj, zy j hj a1 a9 a20, hy j hj a1 a2 a8 a9 a18])
      hx0 hgp hsp hpm hj (by simp; omega)
      $$ Hc HR HΦ [H16 Hp] F0 F1 F2 F3 F4 F5 Hos HS He HA [HJ]
    · iapply (slots_split (a := x 2 - 368) (b := x 2 - 240) 16 24 (by bv_omega)).2; iframe H16
      iapply slots_mv (by rw [z2]; bv_omega) $$ Hp
    · rw [z10]; iexact HJ
    iintro %x' %hc Hs Hos HS He HA HJ
    rw [h1, exec_ldRest_int]
    iapply K $$ %x' %hc [Hs] Hos HS He HA
    · iapply slots_mv (by bv_omega) $$ Hs
    unfold jCore; dsimp only; rw [hw1]; iframe HJ HF HG HT
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have h1 : s.stype.getD k 0 ≠ AT_INT := fun e => hi (by rw [e]; rfl)
  sl_cases hd
  · have h2 : s.stype.getD k 0 = AT_DOUBLE := tv 2 (by decide) (by simpa [hy0] using hd)
    ihave HT := Hcl $$ Hps Hk
    sl_step Hc
    sl_regs u hu
    have hw2 : (u 11).setWidth 32 = wFMV fr := by
      subst hu; sl_simp; rw [hy9, wFMV_bv hr]; generalize BitVec.ofNat 64 fr = v at hv ⊢; bv_decide
    iapply ld_tail (x := x) (y := u) (ws := s.buf) (w := wFMV fr)
      (by subst hu; simp [updX, hy2]) (by subst hu; simp [updX, hy8]) hw2
      (fun j hj a1 a2 a8 a9 a18 a20 => by
        subst hu
        simp [updX, a9, a18, a20, show j ≠ 11 from fun h => hj (by subst h; decide),
          show j ≠ 12 from fun h => hj (by subst h; decide), show j ≠ 14 from fun h => hj (by subst h; decide),
          show j ≠ 15 from fun h => hj (by subst h; decide)]
        exact hy j hj a1 a2 a8 a9 a18)
      hx0 hgp hsp hpm hj (by omega)
      $$ Hc HR HΦ H40 F0 F1 F2 F3 F4 F5 Hos HS He HA HJ
    iintro %x' %hc Hs Hos HS He HA HJ
    rw [h2, exec_ldRest_dbl]
    iapply K $$ %x' %hc [Hs] Hos HS He HA
    · iapply slots_mv (by bv_omega) $$ Hs
    unfold jCore; dsimp only; iframe HJ HF HG HT
  · have h2 : s.stype.getD k 0 ≠ AT_DOUBLE := fun e => hd (by rw [e]; rfl)
    ihave HT := Hcl $$ Hps Hk
    sl_regs u hu
    rw [exec_ldRest_gen fr _ i s h1 h2]
    iapply ld_gen1 (x := x) (y := u) (s := s) (fr := fr) (w3 := w3)
      (by subst hu; simp [updX, hy2]) (by subst hu; simp [updX, hy8])
      (by subst hu; sl_simp; rw [hy9]; generalize BitVec.ofNat 64 fr = v at hv ⊢; bv_decide)
      (by subst hu; sl_simp; rw [hy9, wFMV_bv hr]; generalize BitVec.ofNat 64 fr = v at hv ⊢; bv_decide)
      (by subst hu; simp [updX, hy0])
      (fun j hj a1 a2 a8 a9 a18 a20 => by
        subst hu
        simp [updX, a9, a18, a20, show j ≠ 11 from fun h => hj (by subst h; decide),
          show j ≠ 12 from fun h => hj (by subst h; decide), show j ≠ 14 from fun h => hj (by subst h; decide),
          show j ≠ 15 from fun h => hj (by subst h; decide)]
        exact hy j hj a1 a2 a8 a9 a18)
      hx0 hgp hsp hpm hj hr hl
      $$ Hc HR HΦ H40 F0 F1 F2 F3 F4 F5 Hos HS He HA [HJ HF HG HT] K
    unfold jCore; iframe HJ HF HG HT

/-- `load_double(j, fr, k)`: load operand-stack slot `k` and convert it to a double in `fr`. Its frame lies on
top of the 40 slots `load_stack` needs, so it uses 46 slots. -/
def LoadDoubleSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (i : JIn) (s : JS)
  (fr k : Nat) (fp : Addr) (dq : DFrac), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true →
  (x 10).toNat % 8 = 0 → fp.toNat % 8 = 0 → fr < 32 → x 11 = BitVec.ofNat 64 fr → x 12 = BitVec.ofNat 64 k →
  k < s.stype.length → i.fc.nlocals + k < 2 ^ 20 → s.buf.length + 16 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
    ptsN (x 10) dq rwPerm 8 fp -∗ slots (x 2 - BitVec.ofNat 64 (8 * 46)) 46 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗
    (ptsN (x 10) dq rwPerm 8 fp -∗ jK x f os 46 (loadDouble fr (k : Int)) i s Φ) -∗
    WP (AExpr.run ⟨&load_double#64, x, f⟩) {{ Φ }}

set_option maxHeartbeats 8000000 in
theorem load_double_bin : LoadDoubleSpec := by
  intro x f os Φ pm i s fr k fp dq hx0 hgp hsp hpm hj hfp hr h11 h12 hk hn hl
  iintro #Hc #HR #HΦ #Hnl Hfn Hs Hos HS He HA HC K
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  ihave Hs := (slots_mv (k := 46) (a := x 2 - BitVec.ofNat 64 (8 * 46)) (b := x 2 - 368) (by bv_omega)) $$ Hs
  ihave ⟨H40, H6⟩ := (slots_split (a := x 2 - 368) (b := x 2 - 48) 40 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, F0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, F1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, F2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, F3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, F4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, F5⟩, -⟩ := slots_succ.1 $$ H6
  sl_step Hc
  sl_step Hc with F3
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with F4
  all_goals try bv_omega
  sl_step Hc with F2
  all_goals try bv_omega
  sl_step Hc with F0
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with F5
  all_goals try bv_omega
  sl_step Hc
  sl_regs y hy
  have ey : ∀ j, j ∉ callerSaved → j ≠ 1 → j ≠ 2 → j ≠ 8 → j ≠ 9 → j ≠ 18 → y j = x j := by
    intro j hj a1 a2 a8 a9 a18; subst hy; simp [updX, a1, a2, a8, a9, a18,
      show j ≠ 11 from fun h => hj (by subst h; decide)]
  have y1 : y 1 = &load_double+0x2c#64 := by subst hy; simp [updX]
  have y2 : y 2 = x 2 - 48 := by subst hy; sl_simp <;> bv_omega
  have y10 : y 10 = x 10 := by subst hy; simp [updX]
  iapply load_stack_bin y f os Φ pm s.buf 6 k i.fc.nlocals fp dq
    (by rw [ey 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0)
    (by rw [ey 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hgp)
    (by rw [y2]; bv_omega) hpm (by rw [y10]; exact hj) hfp (by decide) (by subst hy; simp [updX, hx0])
    (by subst hy; simp [updX, h12]) hn (by omega) $$ Hc HR HΦ Hnl [Hfn] [H40] Hos HS He HA [HJ]
  · rw [y10]; iexact Hfn
  · rw [y2]; iapply slots_mv (by bv_omega) $$ H40
  · rw [y10]; iexact HJ
  iintro Hfn %x' %L %hc Hs Hos HS He HA HJ
  obtain ⟨hc, hE, hL⟩ := hc
  rw [y1, show (&load_double+0x2c#64 &&& 18446744073709551614#64) = &load_double+0x2c#64 from rfl]
  have hLe : L = ldxCode T1 S1 (((i.fc.nlocals : Int) + k) * 8) := by
    have e := hE i s
    rw [exec_LDX (show 6 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)] at e
    have e2 := congrArg (fun p => p.2.buf) e
    simp only [List.append_cancel_left_eq] at e2
    rw [← e2]; push_cast; rfl
  rw [y10]
  ihave K := K $$ Hfn
  have cv : jK x f os 46 (loadDouble fr (k : Int)) i s Φ ⊢
      jKs x f os 46 (exec (ldRest fr (({ s with buf := s.buf ++ L } : JS).stype.getD k 0)) i
        { s with buf := s.buf ++ L }).2 Φ := by
    simp only [jK]; rw [exec_loadDouble fr k i s (by omega), hLe]
  ihave K := cv $$ K
  have xy : ∀ j, j ∉ callerSaved → x' j = y j := fun j hj => hc j hj
  iapply ld_disp (x := x) (y := x') (s := { s with buf := s.buf ++ L }) (fr := fr) (k := k)
    (by rw [xy 2 (by decide), y2]) (by rw [xy 8 (by decide)]; subst hy; simp [updX])
    (by rw [xy 9 (by decide)]; subst hy; simp [updX, h11]) (by rw [xy 18 (by decide)]; subst hy; simp [updX, h12])
    (fun j hj a1 a2 a8 a9 a18 => by rw [xy j hj, ey j hj a1 a2 a8 a9 a18])
    hx0 hgp hsp hpm hj hr hk (by simp; omega)
    $$ Hc HR HΦ [Hs] [F0] [F1] [F2] [F3] [F4] [F5] Hos HS He HA [HJ HF HG HT] K
  · rw [y2]; iapply slots_mv (by bv_omega) $$ Hs
  · iapply ptsN_mv (by bv_omega) $$ F0
  · iapply ptsN_mv (by bv_omega) $$ F1
  · iapply ptsN_mv (by bv_omega) $$ F2
  · iapply ptsN_mv (by bv_omega) $$ F3
  · iapply ptsN_mv (by bv_omega) $$ F4
  · iapply ptsN_mv (by bv_omega) $$ F5
  · unfold jCore; dsimp only; iframe HJ HF HG HT

end JuicySteak.Jit
