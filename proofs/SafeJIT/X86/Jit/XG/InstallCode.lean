/-
`install_code(j)`: `install_code_spec`.
-/
import SafeJIT.X86.Jit.XG.InstallCodeS2
import SafeJIT.X86.Jit.XG.InstallCodeS3
import SafeJIT.X86.Jit.XG.InstallCodeEnd

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The parts of `xgW` that `install_code` uses, and the way back. -/
theorem xic_open {e : XGEnv} {k : Nat} {sp : Addr} {s : Jit.JS} (hne : s.buf ≠ []) :
    xgW e k sp s ⊢ ⌜XTL e.i s ∧ s.buf.length < 2 ^ 29⌝ ∗ osIs e.os ∗ stdStreams e.os ∗ errno ∗ allocInv ∗
      ptsN e.j (.own 1) rwPerm 8 e.fp ∗
      ∃ b, ptsN (e.j + 8#64) (.own 1) rwPerm 8 b ∗ bytesAt b rwPerm s.buf ∗
      ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp ∗
      mblock e.pmp (4 * s.pcMap.length) (xjI32 (s.pcMap.map (BitVec.ofInt 32))) ∗
      (osIs e.os -∗ stdStreams e.os -∗ errno -∗ allocInv -∗ ptsN e.j (.own 1) rwPerm 8 e.fp -∗
        ptsN (e.j + 8#64) (.own 1) rwPerm 8 b -∗ bytesAt b rwPerm s.buf -∗
        ptsN (e.j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp -∗
        mblock e.pmp (4 * s.pcMap.length) (xjI32 (s.pcMap.map (BitVec.ofInt 32))) -∗ xgW e k sp s) := by
  unfold xgW xgR xjOs xjSt xjBuf xjPcMap
  iintro ⟨%hw, Hs, ⟨Hos, Hss, Her, HA⟩, ⟨%hfx, ⟨%b, %cap, %hcap, H8, H16, H20, Hgb⟩, ⟨H24, Hpm⟩, Hfix, Hde,
    Hgd, Hty, Hfl⟩, Hj, HL, Hfb, HV, %ht⟩
  ihave ⟨Hbs, Kb⟩ := xic_gbuf_open hne $$ Hgb
  isplitr; · ipureintro; exact ⟨ht, hcap.2⟩
  iframe Hos Hss Her HA Hj
  iexists b
  iframe H8 Hbs H16 H24 Hpm
  iintro Hos Hss Her HA Hj H8 Hbs H16 H24 Hpm
  ihave Hgb := Kb $$ Hbs
  isplitr; · ipureintro; exact hw
  iframe Hs
  isplitl [Hos Hss Her HA]; · iframe
  isplitl [H8 H16 H20 Hgb H24 Hpm Hfix Hde Hgd Hty Hfl]
  · isplitr; · ipureintro; exact hfx
    isplitl [H8 H16 H20 Hgb]
    · iexists b, cap; isplitr; · ipureintro; exact hcap
      iframe
    isplitl [H24 Hpm]; · iframe
    iframe
  iframe; ipureintro; exact ht

theorem xic_fr_open {sp : Addr} :
    slots (sp - BitVec.ofNat 64 (8 * 22)) 22 ⊢ slots (sp - 176) 16 ∗ slots (sp - 48) 1 ∗ slots (sp - 40) 1 ∗
      slots (sp - 32) 4 := by
  iintro Hs
  ihave ⟨Ha, Hs⟩ := (slots_split (b := sp - 48) 16 6 (by bv_omega)).1 $$ Hs
  ihave Ha := slots_mv (b := sp - 176) (by bv_omega) $$ Ha
  ihave ⟨Hb, Hs⟩ := (slots_split (b := sp - 40) 1 5 (by bv_omega)).1 $$ Hs
  ihave ⟨Hc, Hs⟩ := (slots_split (b := sp - 32) 1 4 (by bv_omega)).1 $$ Hs
  iframe

theorem xic_fr_close {sp a b : Addr} (ha : a = sp - 176) (hb : b = sp - 48) :
    ⊢ slots a 16 -∗ slots b 1 -∗ slots (sp - 40) 1 -∗ slots (sp - 32) 4 -∗
      slots (sp - BitVec.ofNat 64 (8 * 22)) 22 := by
  subst ha hb
  iintro Ha Hb Hc Hd
  ihave Ha := slots_mv (b := sp - BitVec.ofNat 64 (8 * 22)) (by bv_omega) $$ Ha
  ihave H := slots_cat 16 1 (by bv_omega) $$ Ha Hb
  ihave H := slots_cat 17 1 (by bv_omega) $$ H Hc
  iapply slots_cat 18 4 (by bv_omega) $$ H Hd

variable [HG : HeapGS]
variable [SafeJIT.Holds mmap_spec.Stmt] [SafeJIT.Holds memcpy_spec.Stmt] [SafeJIT.Holds mprotect_spec.Stmt]
  [SafeJIT.Holds munmap_spec.Stmt] [SafeJIT.Holds xmalloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds install_code_spec := by
  have hcfg := hc.cfg
  have hrip : f .RIP = 0x40bb40#64 := hc.rip
  have h7 := hc.r7
  have hee : ({ e with os := e.os } : XGEnv) = e := rfl
  rw [hee]
  generalize hsp : (f .GPR)[4]! = sp at *
  iintro #HP HW Hra K
  ihave #Hc := (gP_text.trans xic_code) $$ HP
  ihave #Hfn := gP_fn $$ HP
  ihave #Hl := xic_fnlen $$ Hfn
  ihave #HΦ := gP_phi $$ HP
  ihave #HC := gP_ctx $$ HP
  ihave #Hrt := (@SafeJIT.X86.Sep.rtCtx_rt G e.pm) $$ HC
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G e.pm) $$ HC
  ihave ⟨%hsl, HW⟩ := xgW_sp $$ HW
  ihave ⟨Hs, HW⟩ := xgW_push 22 (by omega) $$ HW
  have hne : s.buf ≠ [] := by rw [hbuf]; exact List.ne_nil_of_length_pos (xic_buf_pos _)
  ihave ⟨%⟨hxtl, hbl⟩, Hos, Hss, Her, HA, Hj, %b, H8, Hbs, H16, H24, Hpm, KW⟩ := xic_open hne $$ HW
  ihave ⟨Hs16, Hr, Hpad, Hs⟩ := xic_fr_open $$ Hs
  ihave ⟨⟨%w4, P4⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave Hs := slots_mv (b := sp - 24) (by bv_omega) $$ Hs
  ihave ⟨⟨%w3, P3⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave Hs := slots_mv (b := sp - 16) (by bv_omega) $$ Hs
  ihave ⟨⟨%w2, P2⟩, Hs⟩ := slots_succ.1 $$ Hs
  ihave Hs := slots_mv (b := sp - 8) (by bv_omega) $$ Hs
  ihave ⟨⟨%w1, P1⟩, -⟩ := slots_succ.1 $$ Hs
  have hs22 : 8 * 22 ≤ sp.toNat := by omega
  iapply xic_s1 (E := E) (Φ := Φ) hcfg hrip hsp h7 hbl (by rw [hbuf]; exact xic_buf_pos _)
    $$ Hc Ht H16 P1 P2 P3 P4 Hr Hos Her
  isplit
  · iintro %g1 %⟨hc1, hr1, h41, h141, h151⟩ H16 Hfr Hr Hos Her
    iapply xic_end_fail (sp := sp) hc1 hr1 h41 h141 h151 hpr' $$ Hc Hfr Hra
    iintro %f' %⟨hx, h0⟩ Hs4 Hra
    iapply K $$ %f' %hx [Hs16 Hr Hpad Hs4 Hos Hss Her HA Hj H8 Hbs H16 H24 Hpm KW] Hra
    simp only [h0]
    isplitr
    · unfold jitOk; ileft; ipureintro; rfl
    isplitr
    · unfold xicOut; ileft; ipureintro; rfl
    iexists e.os
    ihave HW := KW $$ Hos Hss Her HA Hj H8 Hbs H16 H24 Hpm
    ihave Hs := xic_fr_close rfl rfl $$ Hs16 Hr Hpad Hs4
    iapply xgW_pop 22 (by omega) hs22
    iframe
  iintro %g1 %v %⟨hc1, hr1, h41, h141, h151, h31, h01, h51, hmo⟩ H16 Hfr Hr Hos Her Hv
  ihave Hr := slots_mv (b := sp - 40 - 8) (by bv_omega) $$ Hr
  iapply xic_s2 (E := E) (Φ := Φ) hc1 hr1 h41 h01 h31 h51 hmo hbl rfl $$ Hc Ht H16 H8 Hbs Hv Hr Hos Her
  isplit
  · iintro %g2 %⟨hc2, hr2, h42, h142, h152⟩ H16 H8 Hbs Hr Hos Her
    iapply xic_end_fail (sp := sp) hc2 hr2 h42 (h142.trans h141) (h152.trans h151) hpr' $$ Hc Hfr Hra
    iintro %f' %⟨hx, h0⟩ Hs4 Hra
    iapply K $$ %f' %hx [Hs16 Hr Hpad Hs4 Hos Hss Her HA Hj H8 Hbs H16 H24 Hpm KW] Hra
    simp only [h0]
    isplitr
    · unfold jitOk; ileft; ipureintro; rfl
    isplitr
    · unfold xicOut; ileft; ipureintro; rfl
    iexists e.os
    ihave HW := KW $$ Hos Hss Her HA Hj H8 Hbs H16 H24 Hpm
    ihave Hs := xic_fr_close rfl (by bv_omega) $$ Hs16 Hr Hpad Hs4
    iapply xgW_pop 22 (by omega) hs22
    iframe
  iintro %g2 %⟨hc2, hr2, h42, h142, h152, h32, h52, h122⟩ H16 H8 Hbs Hcode Hr Hos Her
  ihave Hs16 := slots_mv (b := sp - 40 - 136) (by bv_omega) $$ Hs16
  have hws : (s.pcMap.map (BitVec.ofInt 32)).length = e.fi.fc.len := by
    rw [List.length_map, hxtl.2.2.2.1, e.hfc]
  iapply xic_s3 (E := E) (Φ := Φ) (N := e.fi.fc.len) (x := BitVec.ofNat 32 s.buf.length) (fp := e.fp)
    hc2 hr2 h42 h32 h122 hws e.hlen e.hpm
    $$ Hc Ht Hrt HΦ Hl Hj H16 H24 Hpm Hs16 Hr Hos Hss Her HA
  iintro %g3 %R %PA %⟨hc3, hr3, h43, h133, h143, h153, hR8, hPA⟩ HR0 HR16 HPA Hj H16 H24 Hpm Hs16 Hr Hos
    Hss Her HA
  imod ptsN_persist 8 R _ _ $$ HR0 with #HR0
  imod ptsN_persist 8 (R + 16#64) _ _ $$ HR16 with HR16
  imod bytesQ_persist _ PA _ $$ HPA with HPA
  ihave ⟨Hcode, -⟩ := (bytesQ_append _ _ v).1 $$ Hcode
  imod bytesQ_persist _ v _ $$ Hcode with #Hcode
  iapply xic_end_ok (sp := sp) hc3 hr3 h43 h133 (h143.trans (h142.trans h141)) (h153.trans (h152.trans h151))
    hpr' $$ Hc Hfr Hra
  iintro %f' %⟨hx, h0⟩ Hs4 Hra
  iapply K $$ %f' %hx [Hs16 Hr Hpad Hs4 Hos Hss Her HA Hj H8 Hbs H16 H24 Hpm KW HR16 HPA] Hra
  simp only [h0]
  have hin : x86JitIn e.fi e.i :=
    ⟨e.hfc, e.hconsts, e.htgts, e.hhelpers, e.hglobals, e.hics, hfl, hbuf ▸ hb⟩
  have hfit : x86JitFits v (Jit.compile e.i).buf.length := by
    unfold x86JitFits; have := hmo.2; have := xic_pageUp_ge s.buf.length
    rw [← hbuf]; simp only [SafeJIT.X86.Sys.userTop, SafeJIT.Proc.pageSize] at *; omega
  have hb1 : ∀ x ∈ (Jit.compile e.i).pcMap, -1 ≤ x :=
    fun x hx => (xic_pcMap_bound e.i (by rw [← hbuf]; omega) x hx).1
  have hj := xic_jit (p := e.fp) hin hR8 hPA hfit hb1
  rw [← hbuf, ← hpm] at hj
  isplitl [HR16 HPA]
  · iapply hj $$ HR0 HR16 Hcode HPA
  isplitr
  · unfold xicOut; iright; iexists v; rw [← hbuf]; isplit
    · iexact HR0
    · iexact Hcode
  iexists e.os
  ihave HW := KW $$ Hos Hss Her HA Hj H8 Hbs H16 H24 Hpm
  ihave Hs := xic_fr_close (by bv_omega) (by bv_omega) $$ Hs16 Hr Hpad Hs4
  iapply xgW_pop 22 (by omega) hs22
  iframe

end SafeJIT.X86.Sep
