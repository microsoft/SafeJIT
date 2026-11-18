import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcEntC
import SafeJITX86.Jit.Intf.XJcEnt
import SafeJITX86.Jit.XPcMap

/-! # The entry of `jit_compile`: composition (`xjc_entry`)

`xje_a0` (frame, zeroed `struct J`) → `xje_a1` (allocations, `forgetAll`) → `xje_push` (the
`PUSH`es, in a fresh buffer) → `xje_cd` (the rest of the prologue, the deopt exit and the
epilogue). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

omit HG in
theorem xjee_fnwf {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.CodeWF⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro; exact h.1

omit HG in
/-- `xjSt` with a new code buffer. -/
theorem xjee_st {j pmp : Addr} {s s' : Jit.JS} {bs : List Byte} (hs : s' = { s with buf := bs })
    (hfx : ∀ x ∈ s.fix, x.2 < s.pcMap.length) :
    ⊢ xjBuf j bs -∗ xjPcMap j pmp s.pcMap -∗ xjFix j s.fix -∗ xjDE j s.deoptExit s.epilogue -∗
      xjGuards j s.guards s.nguardsTotal -∗ xjTypes j s.stype s.ssrc s.ltype -∗ xjFailed j s.failed -∗
      xjSt j pmp s' := by
  subst hs
  iintro HB Hp Hf Hd Hg Ht Hl
  unfold xjSt
  isplitr
  · ipureintro; exact hfx
  iframe

omit HG in
theorem xjee_open {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ ⌜∀ x ∈ s.fix, x.2 < s.pcMap.length⌝ ∗
      (∃ (b : Addr) (v w : BitVec 32), ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗
        ptsN (j + 16#64) (.own 1) rwPerm 4 v ∗ ptsN (j + 20#64) (.own 1) rwPerm 4 w) ∗
      xjPcMap j pmp s.pcMap ∗ xjFix j s.fix ∗ xjDE j s.deoptExit s.epilogue ∗
      xjGuards j s.guards s.nguardsTotal ∗ xjTypes j s.stype s.ssrc s.ltype ∗ xjFailed j s.failed := by
  unfold xjSt xjBuf
  iintro ⟨%h, ⟨%b, %c, -, B8, B16, B20, -⟩, H1, H2, H3, H4, H5, H6⟩
  isplitr
  · ipureintro; exact h
  isplitl [B8 B16 B20]
  · iexists b, _, _; iframe
  iframe

omit HG in
theorem xjee_buf {S b : Addr} :
    ⊢ ptsN (S + 0x68#64) (.own 1) rwPerm 8 b -∗
      ptsN (S + 0x70#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 xjePB.length) -∗
      ptsN (S + 0x74#64) (.own 1) rwPerm 4 4096#32 -∗ gbuf b 4096 xjePB -∗ xjBuf (S + 0x60#64) xjePB := by
  iintro B8 B16 B20 Bc
  unfold xjBuf
  iexists b, 4096
  isplitr
  · ipureintro; decide
  ihave B8 := xje_mv (b := S + 0x60#64 + 8#64) (by bv_omega) $$ B8
  ihave B16 := xje_mv (b := S + 0x60#64 + 16#64) (by bv_omega) $$ B16
  ihave B20 := xje_mv (b := S + 0x60#64 + 20#64) (by bv_omega) $$ B20
  iframe

omit J HG in
theorem xjee_si {m : AMem} {ns obs nt} :
    stateInterp (GF := EngineS) m ns obs nt = memInterp m := rfl

omit J HG in
/-- Owning bytes at `a` shows `a` is a user address. -/
theorem xjee_user {E : CoPset} {f : Regs} {Φ : Byte → IP} {a : Addr} {dq : DFrac} {p : Perm}
    {bs : List Byte} (hbs : 0 < bs.length) :
    ⊢ bytesQ a dq p bs -∗ (⌜UserAddr a⌝ -∗ bytesQ a dq p bs -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hb H
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, xjee_si]
  iintro %σ %ns %obs %obs' %nt Hσ
  unfold memInterp
  icases Hσ with ⟨%h, Hauth, %hok, Hos⟩
  ihave %hh := bytesQ_lookup bs a $$ Hauth Hb
  have hu : UserAddr a := by simpa using hok.user _ _ (hh 0 hbs)
  ispecialize H $$ %hu Hb %σ %ns %obs %obs' %nt
  iapply H
  iexists h
  iframe Hauth Hos
  ipureintro; exact hok

variable [SafeJIT.Holds xmalloc_spec.Stmt] [SafeJIT.Holds xh_forget_all_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds xje_cd.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds xjc_entry := by
  iintro #HR #HΦ #Hfn Hs Hos K
  ihave %hwf := xjee_fnwf $$ Hfn
  obtain ⟨hd0, hl2, hnl, hms, -⟩ := hwf
  have hl1 : 0 < fi.fc.len := Jit.xj_depthAt_nonneg (m := fi.fc) (pc := 0) (by omega)
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
  ihave #Hc := xje_cA $$ Ht
  generalize hT : (f .GPR)[4]! = T at hal hsl ⊢
  generalize hSd : xjcS T = S
  have hSd' : T - 504#64 = S := hSd
  have hTn : S.toNat = T.toNat - 504 := by
    rw [← hSd']; unfold xjcN at hsl; rw [BitVec.toNat_sub]; simp; omega
  unfold xjcN at hsl
  have hS16 : S.toNat % 16 = 0 := by omega
  have hS2 : 2056 ≤ S.toNat := by omega
  have hS64 : S.toNat + 504 < 2 ^ 64 := by have := T.isLt; omega
  rw [show T - BitVec.ofNat 64 (8 * xjcN) = S - 2056#64 by unfold xjcN; bv_omega, show xjcN = 257 + 63 from rfl]
  ihave ⟨H257, Hs⟩ := (slots_split (b := S) 257 63 (by bv_omega)).1 $$ Hs
  ihave ⟨H12, Hs⟩ := (slots_split (b := S + 0x60#64) 12 51 (by bv_omega)).1 $$ Hs
  ihave ⟨H44, Hs⟩ := (slots_split (b := S + 0x1c0#64) 44 7 (by bv_omega)).1 $$ Hs
  ihave ⟨H1c0, H6⟩ := (slots_split (b := S + 0x1c8#64) 1 6 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, V0⟩, H5⟩ := slots_succ.1 $$ H6
  rw [ptsN_eq_bytes 8 (S + 0x1c8#64) w0]
  iapply xjee_user (by simp) $$ V0
  iintro %hu V0
  have hS3 : S.toNat + 0x1c8 < 2 ^ 47 := by
    have e : (S + 0x1c8#64).toNat = S.toNat + 0x1c8 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    unfold UserAddr at hu
    simp only [SafeJIT.Proc.Sys.userTop, e] at hu; omega
  rw [← ptsN_eq_bytes 8 (S + 0x1c8#64) w0]
  ihave V0 := slots_of_ptsN $$ V0
  ihave H6 := slots_cat (b := S + 0x1c8#64 + 8) 1 5 (by bv_omega) $$ V0 H5
  ihave ⟨H238, H19⟩ := (slots_split (b := S - 152#64) 238 19 (by bv_omega)).1 $$ H257
  ihave ⟨H2, H17⟩ := (slots_split (b := S - 136#64) 2 17 (by bv_omega)).1 $$ H19
  ihave ⟨H16, H1⟩ := (slots_split (b := S - 8#64) 16 1 (by bv_omega)).1 $$ H17
  iapply xje_a0 (E := E) (Φ := Φ) (S := S) (p := p) hcfg (by rw [hrip]; try rfl) (by rw [hT]; bv_omega) hp
    hS16 hS2 hS64 $$ Hc H6 H44
  iintro %g %⟨gc, gr, g4, g14, g13, g15⟩ Hsv Hz
  ihave ⟨P60, P68, P70, P74, P78, P80, P88, P8c, P90, P94, P98, P198, P19c, P1a0, P1a8, P1b0, P1b8, Pany⟩ :=
    xje_zsplit $$ Hz
  iapply xje_a1 (E := E) (Φ := Φ) (S := S) (p := p) (fi := fi) (i := xjcIn fi fb) rfl gc gr g4 g14 g13 g15
    hS16 hS2 hS64 hl1 hl2 hms hnl $$ Hc HR HΦ Hfn H16 H1 Hos P60 P68 P70 P74 P78 P80 P88 P8c P90 P94 P98
    P198 P19c P1a0 P1a8 P1b0 P1b8
  iintro %g2 %pmp %⟨hc2, hr2, h42, h142, h132, h152, h32, h122⟩ H16 H1 Hos P60 Hst
  ihave ⟨%hfx, ⟨%b0, %v0, %c0, B8, B16, B20⟩, Hpm, Hfix, Hde, Hg, Hty, Hfl⟩ := xjee_open $$ Hst
  ihave B8 := xje_mv (b := S + 0x68#64) (by bv_omega) $$ B8
  ihave B16 := xje_mv (b := S + 0x70#64) (by bv_omega) $$ B16
  ihave B20 := xje_mv (b := S + 0x74#64) (by bv_omega) $$ B20
  ihave H17 := slots_cat (b := S - 8#64) 16 1 (by bv_omega) $$ H16 H1
  ihave H19 := slots_cat (b := S - 136#64) 2 17 (by bv_omega) $$ H2 H17
  iapply xje_push (E := E) (Φ := Φ) (S := S) (p := p) hc2 hr2 h42 h142 h132 h152 h32 h122 hS16 hS2
    (by omega) $$ Hc HR HΦ H19 Hos B8 B16 B20
  iintro %g3 %b %⟨hc3, hr3, h43, h143⟩ H19 Hos B8 B16 B20 Bc
  ihave HB := xjee_buf $$ B8 B16 B20 Bc
  ihave Hst := xjee_st (s' := xjePushed (xjcIn fi fb)) (bs := xjePB) rfl hfx $$ HB Hpm Hfix Hde Hg Hty Hfl
  ihave H257 := slots_cat (b := S - 152#64) 238 19 (by bv_omega) $$ H238 H19
  iapply xje_cd (E := E) (Φ := Φ) (S := S) (p := p) (pmp := pmp) (fi := fi) (fb := fb) hc3 hr3 h43 h143
    hS16 hS2 hS3 hfb $$ HR HΦ Hfn H257 H12 Hos Hst
  iintro %g4 %⟨hL, hr4⟩ H257 Hpc H11 Hos Hst
  iapply K $$ %g4 %pmp %⟨hL, hr4⟩ Hpc [H257 H11 P60 Pany H1c0 Hsv] Hos Hst
  unfold xjcFr0 xjcFr1
  rw [show S + 0x60#64 + 345#64 = S + 0x1b9#64 by bv_omega]
  iframe

end SafeJIT.X86.Sep
