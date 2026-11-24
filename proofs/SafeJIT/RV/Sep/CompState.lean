/-
The compiler's state in memory: growable buffers and the emitter part of `FnState`.
-/
import SafeJIT.RV.Sep.Intf.CompState
import SafeJIT.RV.Sep.Intf.CompErr
import SafeJIT.Sep.CompEm

set_option linter.unusedSectionVars false

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

variable [Holds SafeJIT.Sep.syntax_error_lit.Stmt]
variable [Holds SafeJIT.Sep.xrealloc_spec.Stmt]
/-! ## Growable buffers -/

/-! ## `int16_t` arrays -/

omit G HG in
theorem hB_append (hs : List (BitVec 16)) (h : BitVec 16) :
    halfsBytes (hs ++ [h]) = halfsBytes hs ++ bytesOf 2 h := by
  simp [halfsBytes]

omit HG in
/-- A buffer reallocated to `n ≥ |bs|` bytes. -/
theorem gbuf_xr {p p' : Addr} {n : Nat} {bs rest : List Byte} (h1 : bs.length ≤ n) :
    (⌜p' = p ∧ n ≤ (bs ++ rest).length⌝ ∗ oldBlk p (bs ++ rest) ∨
        mblock p' n (bs ++ rest ++ List.replicate (n - (bs ++ rest).length) 0)) -∗ gbuf p' n bs := by
  iintro (⟨%h, Ho⟩ | Hm)
  · unfold gbuf; iexists rest; rw [h.1]
    isplitr
    · ipureintro; simp only [List.length_append] at h; omega
    iexact Ho
  · unfold gbuf; iexists rest ++ List.replicate (n - (bs ++ rest).length) 0
    unfold mblock
    icases Hm with ⟨%hm, H1, H2, Hb⟩
    isplitr
    · ipureintro; simp only [List.length_append] at hm ⊢; omega
    iright; unfold mblock
    rw [← List.append_assoc, hm.2.2.2]
    isplitr
    · ipureintro; exact ⟨hm.1, hm.2.1, hm.2.2.1, rfl⟩
    iframe H1; iframe H2; iexact Hb

omit HG in
theorem rtCtx_r {pm : Perm} : rtCtx pm ⊢ ⌜pm.r = true⌝ := by
  unfold rtCtx; iintro ⟨%h, -⟩; ipureintro; exact h

set_option maxHeartbeats 4000000 in

spec_holds xrealloc_gbuf := by
  iintro #HR #HΦ Hs HW Hg K
  ihave %hpm := rtCtx_r $$ HR
  unfold rtCtx; icases HR with ⟨-, #Hc, -, #HR, -, -⟩
  unfold rtWorld; icases HW with ⟨%os, Hos, HS, He, HA, HW⟩
  ihave ⟨%rest, %hr, Ho⟩ := (show gbuf p cap bs ⊢ iprop(∃ rest : List Byte,
    ⌜bs.length ≤ cap ∧ cap ≤ bs.length + rest.length⌝ ∗ oldBlk p (bs ++ rest)) by unfold gbuf; exact .rfl) $$ Hg
  subst h10
  iapply xrealloc_spec (x := x) (f := f) (os := os) (Φ := Φ) (pm := pm) (bs := bs ++ rest) hx0 hgp hsp hpm
    $$ Hc HR HΦ Hs Hos HS He HA Ho
  iintro %x' %hc Hm HA Hs Hos HS He
  have hsz : xmSize (x 11) = n := by
    rw [h11]; simp only [xmSize]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]; simp; omega
  rw [hsz]
  iapply K $$ %x' %hc Hs [Hos HS He HA HW] [Hm]
  · iexists os; iframe Hos; iframe HS; iframe He; iframe HA; iexact HW
  · iapply gbuf_xr (n := n) hn $$ Hm

/-! ## Machine arithmetic -/

theorem cs_shl1 {a : Nat} (ha : a < 2 ^ 62) : BitVec.ofNat 64 a <<< 1#6 = BitVec.ofNat 64 (2 * a) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

omit G HG in
theorem cs_ofNat_inj {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31)
    (h : BitVec.signExtend 64 (BitVec.ofNat 32 a) = BitVec.signExtend 64 (BitVec.ofNat 32 b)) : a = b := by
  rw [cs_sext_ofNat ha, cs_sext_ofNat hb] at h
  have := congrArg BitVec.toNat h; simp at this; omega

/-! ## The code buffers of a `FnState` -/

set_option maxHeartbeats 8000000 in
/-- `emit_byte` from the stores on (`40000b3c`): `depth[len] = -1`, `is_target[len] = 0`,
`code[len++] = b`, restore and return. -/
theorem eb_tail {x y f : Nat → BitVec 64} {Φ : Byte → IP} {s pc pd pt : Addr} {cap : Nat}
    {code tgt : List Byte} {depth : List (BitVec 16)} {w0 : BitVec 64}
    (hy0 : y 0 = 0) (hy2 : y 2 = x 2 - 32) (hy8 : y 8 = s) (hy9 : y 9 = x 11) (hy10 : y 10 = pt)
    (hy15 : y 15 = BitVec.ofNat 64 code.length)
    (hy : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → y k = x k)
    (hlt : code.length < cap) (hcap : cap < 2 ^ 20) (hd : depth.length = code.length)
    (ht : tgt.length = code.length) (hal : s.toNat % 8 = 0) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ textCode -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 w0 -∗ ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗
      ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗ ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗
      ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (s + 32#64) (.own 1) rwPerm 8 pd -∗
      gbuf pc cap code -∗ gbuf pd (2 * cap) (halfsBytes depth) -∗ gbuf pt cap tgt -∗
      (∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 32) 4 -∗
        ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗
        ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (code.length + 1)) -∗
        ptsN (s + 32#64) (.own 1) rwPerm 8 pd -∗
        gbuf pc cap (code ++ [(x 11).setWidth 8]) -∗ gbuf pd (2 * cap) (halfsBytes (depth ++ [-1])) -∗
        gbuf pt cap (tgt ++ [0]) -∗
        WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&emit_byte+0x34#64, y, f⟩) {{ Φ }} := by
  iintro #Hc S0 S1 S2 S3 Hpc Hlen Hpd Bc Bd Bt K
  ihave ⟨%vd, %⟨hd1, hd2⟩, Hd, Kd⟩ := gbuf_push (p := pd) 2 (by rw [hB_length]; omega) (by omega) $$ Bd
  ihave ⟨%vt, %⟨ht1, ht2⟩, Ht, Kt⟩ := gbuf_push (p := pt) 1 (by omega) (by omega) $$ Bt
  ihave ⟨%vc, %⟨hc1, hc2⟩, Hb, Kc⟩ := gbuf_push (p := pc) 1 (by omega) (by omega) $$ Bc
  rw [hB_length, hd] at hd1 ⊢
  rw [ht] at ht1 ⊢
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hd
  sl_step Hc with Ht
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs z hz
  have hcz : Clobbers x z callerSaved := by
    intro k hk
    rw [← hz]
    by_cases a1 : k = 1
    · subst a1; sl_simp
    by_cases a2 : k = 2
    · subst a2; sl_simp; rw [hy2]; bv_omega
    by_cases a8 : k = 8
    · subst a8; sl_simp
    by_cases a9 : k = 9
    · subst a9; sl_simp
    have : k ≠ 10 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    simp only [updX, a1, a2, a8, a9, this, _root_.false_and, if_false]
    exact hy k hk a1 a2 a8 a9
  iapply K $$ %z %hcz [S0 S1 S2 S3] Hpc [Hlen] Hpd [Hb Kc] [Hd Kd] [Ht Kt]
  · iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
    iapply slots_succ.2; isplitl [S1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S1
    iapply slots_succ.2; isplitl [S2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S2
    iapply slots_succ.2; isplitl [S3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S3
    iempintro
  · iapply ptsN_cong rfl ?_ $$ Hlen
    rw [cs_ext32, cs_sext_ofNat (by omega)]
    apply BitVec.eq_of_toNat_eq; simp
  · rw [show code ++ [(x 11).setWidth 8] = code ++ bytesOf 1 (BitVec.extractLsb' 0 8 (y 9)) by
      simp only [bytesOf, hy9, List.append_cancel_left_eq, List.cons.injEq, _root_.and_true]; bv_decide]
    iapply Kc $$ Hb
  · rw [hB_append, show (-1 : BitVec 16) = 65535#16 by decide]
    iapply Kd $$ Hd
  · rw [show tgt ++ [0] = tgt ++ bytesOf 1 0#8 by rfl]
    iapply Kt $$ Ht
  · rw [cs_sext_ofNat (by omega)]
  · rw [hy15]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- The continuation of `emit_byte(s, b)`. -/
abbrev ebK (x f : Nat → BitVec 64) (s : Addr) (code : List Byte) (depth : List (BitVec 16))
    (tgt : List Byte) (Φ : Byte → IP) : IP :=
  iprop(∀ x', ⌜Clobbers x x' callerSaved⌝ -∗ slots (x 2 - 192) 24 -∗ rtWorld -∗
    bufAt s (code ++ [(x 11).setWidth 8]) (depth ++ [-1]) (tgt ++ [0]) -∗
    WP (AExpr.run ⟨x 1 &&& 18446744073709551614#64, x', f⟩) {{ Φ }})

theorem cs_regs {y v : Nat → BitVec 64} (h : ∀ k, k ∉ callerSaved → k ≠ 1 → v k = y k)
    {x' : Nat → BitVec 64} (hc : Clobbers v x' callerSaved) :
    ∀ k, k ∉ callerSaved → k ≠ 1 → x' k = y k := fun k hk h1 => (hc k hk).trans (h k hk h1)

set_option maxHeartbeats 16000000 in
/-- `emit_byte`'s grow path from `40000b90`: store the new capacity `nc`, `xrealloc` the three
buffers, and append. -/
theorem eb_grow {x y f : Nat → BitVec 64} {Φ : Byte → IP} {pm : Perm} {s pc pd pt : Addr} {cap nc : Nat}
    {code tgt : List Byte} {depth : List (BitVec 16)} {w0 : BitVec 64} {wc : BitVec 32}
    (hy0 : y 0 = 0) (hy2 : y 2 = x 2 - 32) (hy3 : y 3 = gpAddr) (hy8 : y 8 = s) (hy9 : y 9 = x 11)
    (hy11 : y 11 = BitVec.ofNat 64 nc) (hy15 : y 15 = BitVec.ofNat 64 nc)
    (hy : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → y k = x k)
    (hn1 : code.length < nc) (hn2 : nc < 2 ^ 17) (hl : code.length < 0xffff)
    (hd : depth.length = code.length) (ht : tgt.length = code.length)
    (hal : s.toNat % 8 = 0) (hsp : (x 2).toNat % 16 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (x 2 - 192) 20 -∗ ptsN (x 2 - 32) (.own 1) rwPerm 8 w0 -∗
      ptsN (x 2 - 24) (.own 1) rwPerm 8 (x 9) -∗ ptsN (x 2 - 16) (.own 1) rwPerm 8 (x 8) -∗
      ptsN (x 2 - 8) (.own 1) rwPerm 8 (x 1) -∗ rtWorld -∗
      ptsN (s + 16#64) (.own 1) rwPerm 8 pc -∗ ptsN (s + 24#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 code.length) -∗
      ptsN (s + 28#64) (.own 1) rwPerm 4 wc -∗ ptsN (s + 32#64) (.own 1) rwPerm 8 pd -∗
      ptsN (s + 40#64) (.own 1) rwPerm 8 pt -∗
      gbuf pc cap code -∗ gbuf pd (2 * cap) (halfsBytes depth) -∗ gbuf pt cap tgt -∗
      ebK x f s code depth tgt Φ -∗ WP (AExpr.run ⟨&emit_byte+0x88#64, y, f⟩) {{ Φ }} := by
  iintro #HC #HΦ Hs S0 S1 S2 S3 HW Hpc Hlen Hcap Hpd Hpt Bc Bd Bt K
  ihave #Hc := rtCtx_code $$ HC
  sl_step Hc
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  all_goals try (rw [hy8]; bv_omega)
  sl_step Hc
  sl_regs v hv
  have ev : ∀ k, k ∉ callerSaved → k ≠ 1 → v k = y k := by
    intro k hk a1
    have : k ≠ 10 := by rintro rfl; exact hk (by decide)
    subst hv; simp [updX, a1, this]
  iapply xrealloc_gbuf (x := v) (n := nc) (by subst hv; sl_simp; try exact hy0)
    (by subst hv; sl_simp; exact hy3) (by subst hv; sl_simp; rw [hy2]; bv_omega) (by subst hv; sl_simp)
    (by subst hv; sl_simp; exact hy11) (by omega) (by omega) (by omega) $$ HC HΦ [Hs] HW Bc
  · subst hv; sl_simp; rw [hy2, show x 2 - 32 - 160 = x 2 - 192 by bv_omega]; iexact Hs
  iintro %y1 %hc1 Hs HW Bc
  rw [show v 2 - 160 = x 2 - 192 by rw [ev 2 (by decide) (by decide), hy2]; bv_omega]
  have e1 := cs_regs ev hc1
  have hra : v 1 &&& 18446744073709551614#64 = &emit_byte+0x94#64 := by subst hv; sl_simp
  rw [hra]
  have f8 : y1 8 = s := by rw [e1 8 (by decide) (by decide), hy8]
  have f2 : y1 2 = x 2 - 32 := by rw [e1 2 (by decide) (by decide), hy2]
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_regs v2 hv2
  have ev2 : ∀ k, k ∉ callerSaved → k ≠ 1 → v2 k = y1 k := by
    intro k hk a1
    have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 15 := by
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    subst hv2; simp [updX, a1, this]
  iapply xrealloc_gbuf (x := v2) (n := 2 * nc) (by subst hv2; sl_simp; rw [e1 0 (by decide) (by decide)]; try exact hy0)
    (by subst hv2; sl_simp; rw [e1 3 (by decide) (by decide)]; exact hy3) (by subst hv2; sl_simp; rw [f2]; bv_omega)
    (by subst hv2; sl_simp) (by subst hv2; sl_simp; rw [hy15, cs_lw_ofNat (by omega), cs_shl1 (by omega)]) (by rw [hB_length, hd]; omega) (by omega) (by omega)
    $$ HC HΦ [Hs] HW Bd
  · subst hv2; sl_simp; rw [f2, show x 2 - 32 - 160 = x 2 - 192 by bv_omega]; iexact Hs
  iintro %y2 %hc2 Hs HW Bd
  rw [show v2 2 - 160 = x 2 - 192 by rw [ev2 2 (by decide) (by decide), f2]; bv_omega]
  have e2 := cs_regs ev2 hc2
  have hra2 : v2 1 &&& 18446744073709551614#64 = &emit_byte+0xac#64 := by subst hv2; sl_simp
  rw [hra2]
  have g8 : y2 8 = s := by rw [e2 8 (by decide) (by decide), f8]
  have g2 : y2 2 = x 2 - 32 := by rw [e2 2 (by decide) (by decide), f2]
  sl_step Hc
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  all_goals try (rw [g8]; bv_omega)
  sl_step Hc
  sl_regs v3 hv3
  have ev3 : ∀ k, k ∉ callerSaved → k ≠ 1 → v3 k = y2 k := by
    intro k hk a1
    have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 15 := by
      refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    subst hv3; simp [updX, a1, this]
  iapply xrealloc_gbuf (x := v3) (n := nc)
    (by subst hv3; sl_simp; rw [e2 0 (by decide) (by decide), e1 0 (by decide) (by decide)]; try exact hy0)
    (by subst hv3; sl_simp; rw [e2 3 (by decide) (by decide), e1 3 (by decide) (by decide)]; exact hy3)
    (by subst hv3; sl_simp; rw [g2]; bv_omega)
    (by subst hv3; sl_simp) (by subst hv3; sl_simp; rw [hy15, cs_lw_ofNat (by omega)]) (by omega) (by omega)
    (by omega) $$ HC HΦ [Hs] HW Bt
  · subst hv3; sl_simp; rw [g2, show x 2 - 32 - 160 = x 2 - 192 by bv_omega]; iexact Hs
  iintro %y3 %hc3 Hs HW Bt
  rw [show v3 2 - 160 = x 2 - 192 by rw [ev3 2 (by decide) (by decide), g2]; bv_omega]
  have e3 := cs_regs ev3 hc3
  have hra3 : v3 1 &&& 18446744073709551614#64 = &emit_byte+0xc0#64 := by subst hv3; sl_simp
  rw [hra3]
  have h8 : y3 8 = s := by rw [e3 8 (by decide) (by decide), g8]
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  all_goals try (rw [h8]; bv_omega)
  sl_step Hc
  sl_regs z hz
  have ez : ∀ k, k ∉ callerSaved → k ≠ 1 → z k = y k := by
    intro k hk a1
    have : k ≠ 15 := by rintro rfl; exact hk (by decide)
    rw [← hz]; simp only [updX, this, _root_.false_and, if_false]
    try rw [e3 k hk a1, e2 k hk a1, e1 k hk a1]
  iapply eb_tail (x := x) (y := z) (cap := nc) (code := code) (depth := depth) (tgt := tgt)
    (by rw [ez 0 (by decide) (by decide)]; exact hy0) (by rw [ez 2 (by decide) (by decide)]; exact hy2)
    (by rw [ez 8 (by decide) (by decide)]; exact hy8) (by rw [ez 9 (by decide) (by decide)]; exact hy9)
    (by rw [← hz]; sl_simp) (by rw [← hz]; sl_simp; exact cs_sext_ofNat (by omega))
    (fun k hk a1 a2 a8 a9 => by rw [ez k hk a1]; exact hy k hk a1 a2 a8 a9)
    hn1 (by omega) hd ht hal hsp $$ Hc S0 S1 S2 S3 Hpc Hlen Hpd Bc Bd Bt
  iintro %x' %hcx Hsl Hpc Hlen Hpd Bc Bd Bt
  iapply K $$ %x' %hcx [Hs Hsl] HW
  · iapply (slots_split (a := x 2 - 192) (b := x 2 - 32) 20 4 (by bv_omega)).2
    iframe Hs; iexact Hsl
  unfold bufAt
  iexists _, _, _, nc
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (code ++ [(x 11).setWidth 8]).length = code.length + 1 by simp]
  iframe Hpc; iframe Hlen
  isplitl [Hcap]
  · iapply ptsN_cong rfl ?_ $$ Hcap
    rw [hy15]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  iframe Hpd; iframe Hpt; iframe Bc; iframe Bt; iexact Bd

set_option maxHeartbeats 16000000 in

spec_holds emit_byte_spec := by
  iintro #HC #HΦ HV Hs HW HB K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  unfold bufAt
  icases HB with ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hpt, Bc, Bd, Bt⟩
  ihave ⟨Hs, H4⟩ := (slots_split (a := x 2 - 1472) (b := x 2 - 32) 180 4 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w1, S1⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w2, S2⟩, H4⟩ := slots_succ.1 $$ H4
  ihave ⟨⟨%w3, S3⟩, -⟩ := slots_succ.1 $$ H4
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_cases hff
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y hy
    iapply syntax_error_lit (x := y) (pm := pm) (fa := fa) (fn := fn) 104 (cMsg "function too large")
      (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; exact hgp)
      (by subst hy; sl_simp; bv_omega) (by subst hy; sl_simp; bv_omega) (by subst hy; sl_simp)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) $$ HC HV [Hs] HW HΦ
    subst hy; sl_simp; rw [show x 2 + 18446744073709551584#64 - 1440 = x 2 - 1472 by bv_omega]; iexact Hs
  have hl : code.length < 0xffff := by
    have : code.length ≠ 0xffff := by rintro h; apply hff; rw [h]; decide
    omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hfull
  · have hlc : code.length = cap := cs_ofNat_inj (by omega) (by omega) hfull
    ihave ⟨Hs, H20⟩ := (slots_split (a := x 2 - 1472) (b := x 2 - 192) 160 20 (by bv_omega)).1 $$ Hs
    sl_step Hc
    sl_cases hz
    · sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs y hy
      have hz' : code.length ≠ 0 := by rintro h; apply hz; rw [h]; decide
      iapply eb_grow (y := y) (nc := 2 * code.length) (pm := pm) (w0 := w0)
        (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; bv_omega)
        (by subst hy; sl_simp; exact hgp) (by subst hy; sl_simp) (by subst hy; sl_simp)
        (by subst hy; sl_simp; exact cs_slliw (by omega)) (by subst hy; sl_simp; exact cs_slliw (by omega))
        (fun k a0 a1 a2 a8 a9 => by
          subst hy
          have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 14 ∧ k ≠ 15 := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
          simp [updX, a2, a8, a9, this])
        (by omega) (by omega) hl hinv.2.2.2.1 hinv.2.2.2.2 hal hsp
        $$ HR HΦ H20 S0 [S1] [S2] [S3] HW Hpc Hlen Hcap Hpd Hpt Bc Bd Bt
      · iapply ptsN_mv (by bv_omega) $$ S1
      · iapply ptsN_mv (by bv_omega) $$ S2
      · iapply ptsN_mv (by bv_omega) $$ S3
      iintro %x' %hc Hs2 HW HB
      iapply K $$ %x' %hc [Hs Hs2] HW HV HB
      iapply (slots_split (a := x 2 - 1472) (b := x 2 - 192) 160 24 (by bv_omega)).2
      iframe Hs; iexact Hs2
    · sl_step Hc
      sl_step Hc
      sl_regs y hy
      iapply eb_grow (y := y) (nc := 256) (pm := pm) (w0 := w0)
        (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; bv_omega)
        (by subst hy; sl_simp; exact hgp) (by subst hy; sl_simp) (by subst hy; sl_simp)
        (by subst hy; sl_simp) (by subst hy; sl_simp)
        (fun k a0 a1 a2 a8 a9 => by
          subst hy
          have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 14 ∧ k ≠ 15 := by
            refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
          simp [updX, a2, a8, a9, this])
        (by have := cs_ofNat_inj (a := code.length) (b := 0) (by omega) (by omega) (by simpa using hz); omega) (by omega) hl
        hinv.2.2.2.1 hinv.2.2.2.2 hal hsp
        $$ HR HΦ H20 S0 [S1] [S2] [S3] HW Hpc Hlen Hcap Hpd Hpt Bc Bd Bt
      · iapply ptsN_mv (by bv_omega) $$ S1
      · iapply ptsN_mv (by bv_omega) $$ S2
      · iapply ptsN_mv (by bv_omega) $$ S3
      iintro %x' %hc Hs2 HW HB
      iapply K $$ %x' %hc [Hs Hs2] HW HV HB
      iapply (slots_split (a := x 2 - 1472) (b := x 2 - 192) 160 24 (by bv_omega)).2
      iframe Hs; iexact Hs2
  have hlc : code.length ≠ cap := fun e => hfull (by rw [e])
  sl_step Hc
  all_goals try bv_omega
  sl_regs y hy
  iapply eb_tail (x := x) (y := y) (cap := cap) (code := code) (depth := depth) (tgt := tgt) (w0 := w0)
    (by subst hy; sl_simp; try exact hx0) (by subst hy; sl_simp; bv_omega) (by subst hy; sl_simp)
    (by subst hy; sl_simp) (by subst hy; sl_simp) (by subst hy; sl_simp; exact cs_sext_ofNat (by omega))
    (fun k a0 a1 a2 a8 a9 => by
      subst hy
      have : k ≠ 10 ∧ k ≠ 14 ∧ k ≠ 15 := by
        refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact a0 (by decide))
      simp [updX, a2, a8, a9, this])
    (by omega) (by omega) hinv.2.2.2.1 hinv.2.2.2.2 hal hsp $$ Hc S0 [S1] [S2] [S3] Hpc Hlen Hpd Bc Bd Bt
  · iapply ptsN_mv (by bv_omega) $$ S1
  · iapply ptsN_mv (by bv_omega) $$ S2
  · iapply ptsN_mv (by bv_omega) $$ S3
  iintro %x' %hcx Hsl Hpc Hlen Hpd Bc Bd Bt
  iapply K $$ %x' %hcx [Hs Hsl] HW HV
  · iapply (slots_split (a := x 2 - 1472) (b := x 2 - 32) 180 4 (by bv_omega)).2
    iframe Hs; iexact Hsl
  unfold bufAt
  iexists _, _, _, cap
  isplitr
  · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [show (code ++ [(x 11).setWidth 8]).length = code.length + 1 by simp]
  iframe Hpc; iframe Hlen; iframe Hcap; iframe Hpd; iframe Hpt; iframe Bc; iframe Bt; iexact Bd

omit HG in
/-- The last `int16_t` of a buffer. -/
theorem gbuf_lastH {p : Addr} {cap : Nat} {hs : List (BitVec 16)} {h : BitVec 16}
    (hc : 2 * (hs.length + 1) ≤ cap) :
    gbuf p cap (halfsBytes (hs ++ [h])) ⊢ ∃ w : BitVec (8 * 2),
      ⌜(p + BitVec.ofNat 64 (2 * hs.length)).toNat = p.toNat + 2 * hs.length ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 (2 * hs.length)) (.own 1) rwPerm 2 w ∗
      ∀ w' : BitVec 16, ptsN (p + BitVec.ofNat 64 (2 * hs.length)) (.own 1) rwPerm 2 w' -∗
        gbuf p cap (halfsBytes (hs ++ [w'])) := by
  have hl : (halfsBytes (hs ++ [h])).length = 2 * hs.length + 2 := by
    rw [hB_length]; simp; omega
  iintro H
  ihave ⟨%w, %⟨h1, h2, -⟩, Hw, K⟩ := gbuf_set (2 * hs.length) 2 (by omega) (by omega) (by omega) $$ H
  iexists w
  isplitr
  · ipureintro; exact ⟨h1, h2⟩
  iframe Hw
  iintro %w' Hw'
  ihave HB := K $$ %w' Hw'
  rw [← hB_set _ _ _ (by simp)]
  simp only [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]
  iexact HB

omit HG in
/-- The last byte of a buffer. -/
theorem gbuf_lastB {p : Addr} {cap : Nat} {bs : List Byte} {b : Byte} (hc : bs.length + 1 ≤ cap) :
    gbuf p cap (bs ++ [b]) ⊢ ∃ w : BitVec (8 * 1),
      ⌜(p + BitVec.ofNat 64 bs.length).toNat = p.toNat + bs.length ∧ p.toNat % 16 = 0⌝ ∗
      ptsN (p + BitVec.ofNat 64 bs.length) (.own 1) rwPerm 1 w ∗
      ∀ w' : Byte, ptsN (p + BitVec.ofNat 64 bs.length) (.own 1) rwPerm 1 w' -∗ gbuf p cap (bs ++ [w']) := by
  iintro H
  ihave ⟨%w, %⟨h1, h2, -⟩, Hw, K⟩ := gbuf_set bs.length 1 (by simp) (by omega) (by simp; omega) $$ H
  iexists w
  isplitr
  · ipureintro; exact ⟨h1, h2⟩
  iframe Hw
  iintro %w' Hw'
  ihave HB := K $$ %w' Hw'
  rw [show (bs ++ [b]).take bs.length ++ bytesOf 1 w' ++ (bs ++ [b]).drop (bs.length + 1) = bs ++ [w'] by
    simp [bytesOf]]
  iexact HB

/-! ## The emitter state -/

omit G HG in
theorem cs_addw {sp po pu : Nat} (h1 : po ≤ sp) (h2 : sp ≤ 30000) (h3 : pu ≤ 4) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 pu) - BitVec.extractLsb' 0 32 (BitVec.ofNat 64 po))) +
      BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (BitVec.ofNat 32 sp))) = BitVec.ofNat 64 (sp - po + pu) := by
  have e : ∀ v : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by intro v; bv_decide
  rw [e, e, show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 pu) -
    BitVec.extractLsb' 0 32 (BitVec.ofNat 64 po) + BitVec.ofNat 32 sp = BitVec.ofNat 32 (sp - po + pu) by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega]
  have e2 : ∀ v : BitVec 32, v < 0x80000000#32 → BitVec.signExtend 64 v = BitVec.setWidth 64 v := by
    intro v hv; bv_decide
  rw [e2 _ (by apply BitVec.lt_def.2; simp; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G HG in
theorem cs_lo (a b : BitVec 32) :
    BitVec.extractLsb' 0 32 (BitVec.setWidth 64 a ||| BitVec.setWidth 64 b <<< 32#6) = a := by bv_decide

omit G HG in
theorem cs_hi (a b : BitVec 32) :
    BitVec.extractLsb' 32 32 (BitVec.setWidth 64 a ||| BitVec.setWidth 64 b <<< 32#6) = b := by bv_decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in

spec_holds emit_op_effect_spec := by
  iintro #HC #HΦ HV Hs HW Hfs HE K
  ihave #HR := cCtx_rt $$ HC
  ihave #Hc := rtCtx_code $$ HR
  unfold emAt
  icases HE with ⟨%hb, HB, Hsp, Hmx, Hpt, Hlo, Hpo, Hbar⟩
  unfold bufAt
  icases HB with ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩
  ihave ⟨Hs, H6⟩ := (slots_split (a := x 2 - 1520) (b := x 2 - 48) 184 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, S0⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w1, S1⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w2, S2⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w3, S3⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w4, S4⟩, H6⟩ := slots_succ.1 $$ H6
  ihave ⟨⟨%w5, S5⟩, -⟩ := slots_succ.1 $$ H6
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  all_goals try bv_omega
  ihave Hj := (spec_join (s + 24680#64) _ _).1 $$ [Hlo Hpo]
  · iframe Hlo; iapply ptsN_mv (by bv_omega) $$ Hpo
  sl_step Hc
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs v hv
  have ev : ∀ k, k ∉ callerSaved → k ≠ 1 → k ≠ 2 → k ≠ 8 → k ≠ 9 → k ≠ 18 → k ≠ 19 → v k = x k := by
    intro k hk a1 a2 a8 a9 a18 a19
    have : k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 14 ∧ k ≠ 15 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
    subst hv; simp [updX, a1, a2, a8, a9, a18, a19, this]
  iapply emit_byte_spec (x := v) (pm := pm) (fn := fn) (code := e.code) (depth := e.depth) (tgt := e.tgt)
    (by subst hv; sl_simp; try exact hx0) (by subst hv; sl_simp; exact hgp) (by subst hv; sl_simp; bv_omega)
    (by subst hv; sl_simp; bv_omega) (by subst hv; sl_simp; exact hal) $$ HC HΦ HV [Hs] HW [Hpc Hlen Hcap Hpd Hptr Bc Bd Bt]
  · subst hv; sl_simp; rw [show x 2 + 18446744073709551568#64 - 1472 = x 2 - 1520 by bv_omega]; iexact Hs
  · subst hv; sl_simp
    unfold bufAt; iexists pc, pd, pt, cap
    isplitr
    · ipureintro; exact hinv
    iframe
  iintro %y %hcy Hs HW HV HB
  have hra : v 1 &&& 18446744073709551614#64 = &emit_op_effect+0x48#64 := by subst hv; sl_simp
  rw [hra]
  have ey : ∀ k, k ∉ callerSaved → k ≠ 1 → y k = v k := fun k hk _ => hcy k hk
  have f8 : y 8 = s := by rw [ey 8 (by decide) (by decide)]; subst hv; sl_simp
  have f9 : y 9 = x 13 := by rw [ey 9 (by decide) (by decide)]; subst hv; sl_simp
  have f18 : y 18 = s + 24576#64 := by rw [ey 18 (by decide) (by decide)]; subst hv; sl_simp
  have f19 : y 19 = x 12 := by rw [ey 19 (by decide) (by decide)]; subst hv; sl_simp
  have f2 : y 2 = x 2 - 48 := by rw [ey 2 (by decide) (by decide)]; subst hv; sl_simp; bv_omega
  have f11 : (v 11).setWidth 8 = BitVec.ofNat 8 op := by
    subst hv; sl_simp; rw [h11]; apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [f11, show v 10 = s by subst hv; sl_simp,
    show v 2 - 1472 = x 2 - 1520 by subst hv; sl_simp; bv_omega]
  ihave ⟨Hlo, Hpo⟩ := cs_split8 _ _ $$ Hj
  rw [cs_lo, cs_hi]
  unfold bufAt
  icases HB with ⟨%pc, %pd, %pt, %cap, %hinv, Hpc, Hlen, Hcap, Hpd, Hptr, Bc, Bd, Bt⟩
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at hinv
  have hlc : e.code.length < cap := by omega
  ihave ⟨%wd, %⟨hd1, hd2⟩, Hd, Kd⟩ := gbuf_lastH (hs := e.depth) (h := -1) (by omega) $$ Bd
  ihave ⟨%wt, %⟨ht1, ht2⟩, Ht, Kt⟩ := gbuf_lastB (bs := e.tgt) (b := 0) (by omega) $$ Bt
  have hdl : e.depth.length = e.code.length := by have := hinv.2.2.2.1; omega
  have htl : e.tgt.length = e.code.length := by have := hinv.2.2.2.2; omega
  rw [hdl] at hd1 ⊢
  rw [htl] at ht1 ⊢
  rw [show (e.code ++ [BitVec.ofNat 8 op]).length = e.code.length + 1 by simp]
  sl_step Hc
  all_goals try (rw [f18]; bv_omega)
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hd
  sl_step Hc
  sl_step Hc with Ht
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  sl_step Hc
  sl_step Hc
  rotate_left
  · rw [cs_sext_ofNat (by omega)]
  · rw [cs_sext_ofNat (by omega), cs_shl1 (by omega)]
  rw [f9, f19, h12, h13, cs_addw hpo hb.1 hpu, cs_slt (by omega) (by omega)]
  sl_cases hbig
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    ihave ⟨H4, Hs⟩ := (slots_split (a := x 2 - 1520) (b := x 2 - 1488) 4 180 (by bv_omega)).1 $$ Hs
    iapply syntax_error_lit (x := z) (pm := pm) (fa := fa) (fn := fn) 128 (cMsg "expression too complex")
      (by rw [← hz]; sl_simp; rw [ey 0 (by decide) (by decide)]; subst hv; sl_simp; try exact hx0)
      (by rw [← hz]; sl_simp; rw [ey 3 (by decide) (by decide)]; subst hv; sl_simp; exact hgp)
      (by rw [← hz]; sl_simp; rw [f2]; bv_omega) (by rw [← hz]; sl_simp; rw [f2]; bv_omega)
      (by rw [← hz]; sl_simp)
      (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide) $$ HC HV [Hs] HW HΦ
    rw [← hz]; sl_simp; rw [f2, show x 2 - 48 - 1440 = x 2 - 1488 by bv_omega]; iexact Hs
  have hsp' : e.sp - pops + pushes ≤ 30000 := by simp at hbig; omega
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  have q1 : BitVec.extractLsb' 0 16 (BitVec.signExtend 64 (BitVec.ofNat 32 e.sp)) = BitVec.ofNat 16 e.sp := by
    rw [cs_sext_ofNat (by omega)]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have q2 : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (e.sp - pops + pushes)) =
      BitVec.ofNat 32 (e.sp - pops + pushes) := by
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  have q3 : BitVec.extractLsb' 0 8 (y 0) = (if false = true then 1#8 else 0#8) := by
    rw [ey 0 (by decide) (by decide)]; subst hv; sl_simp; first | rfl | (rw [hx0]; rfl)
  have q4 : BitVec.ofNat 32 e.code.length = BitVec.ofInt 32 (e.code.length : Int) := by
    apply BitVec.eq_of_toInt_eq; simp
  rw [q1, q2, q3]
  sl_step Hc
  rw [cs_sext_ofNat (a := e.maxSp) (by omega), cs_slt (by omega) (by omega)]
  sl_cases hmx
  · simp at hmx
    ihave Hmx : ptsN (s + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (max e.maxSp (e.sp - pops + pushes))) $$ [Hmx]
    · rw [Nat.max_eq_left (by omega)]; iexact Hmx
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have hcz : Clobbers x z callerSaved := by
      intro k hk
      rw [← hz]
      by_cases a1 : k = 1
      · subst a1; sl_simp
      by_cases a2 : k = 2
      · subst a2; sl_simp; rw [f2]; bv_omega
      by_cases a8 : k = 8
      · subst a8; sl_simp
      by_cases a9 : k = 9
      · subst a9; sl_simp
      by_cases a18 : k = 18
      · subst a18; sl_simp
      by_cases a19 : k = 19
      · subst a19; sl_simp
      have : k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 28 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
      simp only [updX, a1, a2, a8, a9, a18, a19, this, _root_.false_and, if_false]
      rw [ey k hk a1]; exact ev k hk a1 a2 a8 a9 a18 a19
    iapply K $$ %hsp' %z %hcz [Hs S0 S1 S2 S3 S4 S5] HW HV Hfs [Hpc Hlen Hcap Hpd Hptr Bc Kd Hd Kt Ht Hsp Hmx Hpt Hlo Hpo Hbar]
    · iapply (slots_split (a := x 2 - 1520) (b := x 2 - 48) 184 6 (by bv_omega)).2
      isplitl [Hs]; · iexact Hs
      iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
      iapply slots_succ.2; isplitl [S1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S1
      iapply slots_succ.2; isplitl [S2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S2
      iapply slots_succ.2; isplitl [S3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S3
      iapply slots_succ.2; isplitl [S4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S4
      iapply slots_succ.2; isplitl [S5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S5
      iempintro
    · unfold emAt bufAt
      try simp only [Em.emitOpEffect, Em.len]
      isplitr
      · ipureintro; omega
      isplitl [Hpc Hlen Hcap Hpd Hptr Bc Kd Hd Kt Ht]
      · iexists pc, pd, pt, cap
        isplitr
        · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        isplitl [Hpc]; · iexact Hpc
        isplitl [Hlen]; · iapply ptsN_cong rfl (by simp) $$ Hlen
        isplitl [Hcap]; · iexact Hcap
        isplitl [Hpd]; · iexact Hpd
        isplitl [Hptr]; · iexact Hptr
        isplitl [Bc]; · iexact Bc
        isplitl [Kd Hd]; · iapply Kd $$ Hd
        iapply Kt; iapply ptsN_cong rfl (by cases e.pt <;> rfl) $$ Ht
      isplitl [Hsp]; · iexact Hsp
      isplitl [Hmx]; · iexact Hmx
      isplitl [Hpt]; · iapply ptsN_cong rfl (by simp) $$ Hpt
      isplitl [Hlo]; · iapply ptsN_cong rfl q4 $$ Hlo
      isplitl [Hpo]; · iapply ptsN_mv (by bv_omega) $$ Hpo
      iexact Hbar
  sl_step Hc
  all_goals try (rw [f8]; bv_omega)
  simp at hmx
  ihave Hmx : ptsN (s + 52#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 (max e.maxSp (e.sp - pops + pushes))) $$ [Hmx]
  · rw [Nat.max_eq_right (by omega)]; iapply ptsN_cong rfl ?_ $$ Hmx
    apply BitVec.eq_of_toNat_eq; simp; try omega
  (
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    all_goals try (rw [f2]; bv_omega)
    sl_step Hc
    sl_step Hc
    sl_regs z hz
    have hcz : Clobbers x z callerSaved := by
      intro k hk
      rw [← hz]
      by_cases a1 : k = 1
      · subst a1; sl_simp
      by_cases a2 : k = 2
      · subst a2; sl_simp; rw [f2]; bv_omega
      by_cases a8 : k = 8
      · subst a8; sl_simp
      by_cases a9 : k = 9
      · subst a9; sl_simp
      by_cases a18 : k = 18
      · subst a18; sl_simp
      by_cases a19 : k = 19
      · subst a19; sl_simp
      have : k ≠ 5 ∧ k ≠ 6 ∧ k ≠ 7 ∧ k ≠ 10 ∧ k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 14 ∧ k ≠ 15 ∧ k ≠ 16 ∧ k ≠ 17 ∧ k ≠ 28 ∧ k ≠ 29 ∧ k ≠ 30 ∧ k ≠ 31 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hk (by decide))
      simp only [updX, a1, a2, a8, a9, a18, a19, this, _root_.false_and, if_false]
      rw [ey k hk a1]; exact ev k hk a1 a2 a8 a9 a18 a19
    iapply K $$ %hsp' %z %hcz [Hs S0 S1 S2 S3 S4 S5] HW HV Hfs [Hpc Hlen Hcap Hpd Hptr Bc Kd Hd Kt Ht Hsp Hmx Hpt Hlo Hpo Hbar]
    · iapply (slots_split (a := x 2 - 1520) (b := x 2 - 48) 184 6 (by bv_omega)).2
      isplitl [Hs]; · iexact Hs
      iapply slots_succ.2; isplitl [S0]; · iexists _; iexact S0
      iapply slots_succ.2; isplitl [S1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S1
      iapply slots_succ.2; isplitl [S2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S2
      iapply slots_succ.2; isplitl [S3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S3
      iapply slots_succ.2; isplitl [S4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S4
      iapply slots_succ.2; isplitl [S5]; · iexists _; iapply ptsN_mv (by bv_omega) $$ S5
      iempintro
    · unfold emAt bufAt
      try simp only [Em.emitOpEffect, Em.len]
      isplitr
      · ipureintro; omega
      isplitl [Hpc Hlen Hcap Hpd Hptr Bc Kd Hd Kt Ht]
      · iexists pc, pd, pt, cap
        isplitr
        · ipureintro; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        isplitl [Hpc]; · iexact Hpc
        isplitl [Hlen]; · iapply ptsN_cong rfl (by simp) $$ Hlen
        isplitl [Hcap]; · iexact Hcap
        isplitl [Hpd]; · iexact Hpd
        isplitl [Hptr]; · iexact Hptr
        isplitl [Bc]; · iexact Bc
        isplitl [Kd Hd]; · iapply Kd $$ Hd
        iapply Kt; iapply ptsN_cong rfl (by cases e.pt <;> rfl) $$ Ht
      isplitl [Hsp]; · iexact Hsp
      isplitl [Hmx]; · iexact Hmx
      isplitl [Hpt]; · iapply ptsN_cong rfl (by simp) $$ Hpt
      isplitl [Hlo]; · iapply ptsN_cong rfl q4 $$ Hlo
      isplitl [Hpo]; · iapply ptsN_mv (by bv_omega) $$ Hpo
      iexact Hbar
  )

end SafeJIT.Sep
