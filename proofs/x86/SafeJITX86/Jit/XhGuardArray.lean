/-
`guard_array.constprop.0(j, k)` (`0x409c60`): `xh_guard_array_spec`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGuardArrayP
import SafeJITX86.Jit.XhGuardArrayK
import SafeJITX86.Jit.XhGuardArrayB
import SafeJITX86.Jit.XhGuardArrayI
import SafeJITX86.Jit.XhGuardArrayTb
import SafeJITX86.Jit.XhGuardArrayD
import SafeJITX86.Jit.XhGuardArrayR

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS] {E : CoPset} {Φ : Byte → IP}

theorem xga_len_hb : xgaHB.length ≤ 40 := by
  have := xp_emitB_len 0 1 0x89 7 false Jit.T0 0
  have := xp_emitB_len 0 1 0xc1 Jit.SH_SHR false Jit.T0 0
  have := xp_emitB_len 0 0 0x81 7 false 11 0
  simp only [xgaHB, Jit.tagOfB, Jit.le32, List.length_append, List.length_cons, List.length_nil]; omega

theorem xga_len_sh : xgaShB.length ≤ 22 := by
  have := xp_emitB_len 0 1 0xc1 4 false 7 0
  have := xp_emitB_len 0 1 0xc1 5 false 7 0
  simp only [xgaShB, List.length_append, List.length_cons, List.length_nil]; omega

theorem xga_len_tb : xgaTB.length ≤ 21 := by
  have := xp_emitB_len 0 0 0x8b 11 true 7 0
  have := xp_emitB_len 0 0 0x83 7 false 11 0
  simp only [xgaTB, List.length_append, List.length_cons, List.length_nil]; omega

theorem xga_len_de (s : Jit.JS) : (xgaDe s).buf.length ≤ s.buf.length + 6 := by
  unfold xgaDe; split
  · simp
  · simp

theorem xga_s1_ty (s : Jit.JS) : (xgaS1 s).stype = s.stype := by
  unfold xgaS1; rw [(xga_de_ty (xgaApp s xgaHB)).1]; rfl

theorem xga_s1_len (s : Jit.JS) : (xgaS1 s).buf.length ≤ s.buf.length + 46 := by
  unfold xgaS1
  have := xga_len_de (xgaApp s xgaHB)
  have := xga_len_hb
  simp only [xgaApp, List.length_append] at *; omega

private theorem xga_hb_le4 : [xgaLB 0, xgaLB 1, xgaLB 2, xgaLB 3] = Jit.le32 (BitVec.ofInt 32 0xfffc) := by
  decide

theorem xga_hb_eq (bs : List Byte) :
    bs ++ Jit.tagOfB 7 ++ Jit.emitB 0 0 0x81 7 false 11 0 ++ [xgaLB 0] ++ [xgaLB 1] ++ [xgaLB 2] ++ [xgaLB 3] =
      bs ++ xgaHB := by
  rw [xgaHB, ← xga_hb_le4]; simp only [List.append_assoc, List.cons_append, List.nil_append]


set_option maxHeartbeats 8000000 in
theorem xga_fin {Gr : Vector (BitVec 64) 16} {f : Regs} {sp j pmp ra : Addr} {dq' : DFrac} {pm' : Perm}
    {os : OS} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x409d0e#64 ∨ f .RIP = 0x409e99#64) (h4 : (f .GPR)[4]! = sp - 40)
    (h15 : (f .GPR)[15]! = Gr[15]!) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x409c60#64 xgaCode -∗
      bytesAt (sp - 40) rwPerm (bytesOf 8 Gr[3]!) -∗ bytesAt (sp - 32) rwPerm (bytesOf 8 Gr[5]!) -∗
      bytesAt (sp - 24) rwPerm (bytesOf 8 Gr[12]!) -∗ bytesAt (sp - 16) rwPerm (bytesOf 8 Gr[13]!) -∗
      bytesAt (sp - 8) rwPerm (bytesOf 8 Gr[14]!) -∗ bytesQ sp dq' pm' (qword ra) -∗
      slots (sp - 336) 37 -∗ xjOs os -∗ xjSt j pmp s -∗
      retK E Φ sp ra dq' pm' Gr (fun _ => iprop(slots (sp - 336) 42 ∗ xjOs os ∗ xjSt j pmp s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc S0 S1 S2 S3 S4 Hra Hs HW HS K
  iapply xga_end (E := E) (Φ := Φ) (Gr := Gr) hcfg hrip h4 h15 hpr' $$ Hc S0 S1 S2 S3 S4 Hra
  iintro %f' %hret S5 Hra
  iapply K $$ %f' %hret [Hs S5 HW HS] Hra
  isplitl [Hs S5]
  · iapply (slots_cat 37 5 (by bv_omega)) $$ Hs S5
  iframe

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
spec_holds xh_guard_array_spec := by
  replace hrip : f .RIP = 0x409c60#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  rw [xga_jexec]
  iintro #HR #HΦ Hs HW HS Hra K
  ihave #Hc := (rtCtx_text.trans xga_code) $$ HR
  ihave ⟨Hs, H5⟩ := (slots_split (b := sp - 40) 37 5 (by bv_omega)).1 $$ Hs
  iapply xga_pro (E := E) (Φ := Φ) (s := s) (k := k) hcfg hrip hG hsp h7 h6 hk $$ Hc H5 HS
  iintro %f1 %⟨c1, r1, q14, q13, q17, q112, q115⟩ S0 S1 S2 S3 S4 HS
  by_cases hc : s.stype.getD k 0 = 4
  · rw [if_pos hc] at r1
    rw [if_pos hc]
    ihave ⟨HB, Hback⟩ := xga_xjB $$ HS
    iapply xga_sh (E := E) (Φ := Φ) (G0 := f1 .GPR) (pm := pm) (os := os) c1 r1 q14 hal hsl q13
      (fun _ _ => rfl) (by omega) $$ Hc HR HΦ Hs HW HB
    iintro %f2 %hJ Hs HW HB
    ihave HS := Hback $$ %(s.buf ++ xgaShB) HB
    rw [show ({ s with buf := s.buf ++ xgaShB } : Jit.JS) = xgaApp s xgaShB from rfl]
    iapply xga_ck (E := E) (Φ := Φ) (s := xgaApp s xgaShB) (k := k) hJ q112 hk $$ Hc HS
    iintro %f3 %⟨c3, r3, q34, q33, qk3⟩ HS
    rw [show (xgaApp s xgaShB).stype = s.stype from rfl, if_pos hc] at r3
    iapply xga_fin (Gr := Gr) c3 (Or.inl r3) q34 (by rw [qk3 15 (by decide), q115]) hpr'
      $$ Hc S0 S1 S2 S3 S4 Hra Hs HW HS K
  · rw [if_neg hc] at r1
    rw [if_neg hc]
    have hl0 := xga_s1_len s
    have hl1 := xga_len_sh
    have hl2 := xga_len_tb
    have hl3 := xga_len_hb
    have hl4 := xp_emitB_len 0 1 0x89 7 false Jit.T0 0
    have hl5 := xp_emitB_len 0 1 0xc1 Jit.SH_SHR false Jit.T0 0
    have hl6 := xp_emitB_len 0 0 0x81 7 false 11 0
    ihave ⟨HB, Hback⟩ := xga_xjB $$ HS
    iapply xga_pb (E := E) (Φ := Φ) (pm := pm) (os := os) c1 r1 q14 hal hsl q13 q17 (by omega) $$ Hc HR HΦ Hs HW HB
    iintro %f2 %h2 Hs HW HB
    iapply xga_it (E := E) (Φ := Φ) (n := 0) h2 (by omega) hsl
      (by simp only [Jit.tagOfB, List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f3 %h3 Hs HW HB
    iapply xga_it (E := E) (Φ := Φ) (n := 1) h3 (by omega) hsl
      (by simp only [Jit.tagOfB, List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f4 %h4 Hs HW HB
    iapply xga_it (E := E) (Φ := Φ) (n := 2) h4 (by omega) hsl
      (by simp only [Jit.tagOfB, List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f5 %h5 Hs HW HB
    iapply xga_it (E := E) (Φ := Φ) (n := 3) h5 (by omega) hsl
      (by simp only [Jit.tagOfB, List.length_append, List.length_cons, List.length_nil]; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f6 %h6 Hs HW HB
    obtain ⟨c6, r6, q64, q63, -, -, q612, q615⟩ := h6
    rw [if_pos rfl] at r6
    rw [xga_hb_eq]
    ihave HS := Hback $$ %(s.buf ++ xgaHB) HB
    rw [show ({ s with buf := s.buf ++ xgaHB } : Jit.JS) = xgaApp s xgaHB from rfl]
    iapply xga_d1 (E := E) (Φ := Φ) (r15 := Gr[15]!) (k := k)
      ⟨c6, q64, q63, by rw [q612, q112], by rw [q615, q115]⟩ r6 hal hsl
      (by simp only [xgaApp, List.length_append]; omega) $$ Hc HR HΦ Hs HW HS
    unfold xgaQ
    iintro %f7 %⟨⟨c7, q74, q73, q712, q715⟩, r7⟩ Hs HW HS
    rw [show xgaDe (xgaApp s xgaHB) = xgaS1 s from rfl]
    ihave ⟨HB, Hback⟩ := xga_xjB $$ HS
    iapply xga_sh (E := E) (Φ := Φ) (G0 := f7 .GPR) (pm := pm) (os := os) c7 r7 q74 hal hsl q73
      (fun _ _ => rfl) (by omega) $$ Hc HR HΦ Hs HW HB
    iintro %f8 %hJ Hs HW HB
    ihave HS := Hback $$ %((xgaS1 s).buf ++ xgaShB) HB
    rw [show ({ xgaS1 s with buf := (xgaS1 s).buf ++ xgaShB } : Jit.JS) = xgaApp (xgaS1 s) xgaShB from rfl]
    have hty : (xgaApp (xgaS1 s) xgaShB).stype = s.stype := xga_s1_ty s
    iapply xga_ck (E := E) (Φ := Φ) (s := xgaApp (xgaS1 s) xgaShB) (k := k) hJ q712 (by rw [hty]; exact hk) $$ Hc HS
    iintro %f9 %⟨c9, r9, q94, q93, qk9⟩ HS
    rw [hty, if_neg hc] at r9
    ihave ⟨HB, Hback⟩ := xga_xjB $$ HS
    iapply xga_tb (E := E) (Φ := Φ) (G0 := f7 .GPR) (pm := pm) (os := os) c9 r9 q94 hal hsl q93 qk9
      (by simp only [xgaApp, List.length_append]; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f10 %⟨c10, r10, q104, q103, qk10⟩ Hs HW HB
    ihave HS := Hback $$ %((xgaApp (xgaS1 s) xgaShB).buf ++ xgaTB) HB
    rw [show ({ xgaApp (xgaS1 s) xgaShB with buf := (xgaApp (xgaS1 s) xgaShB).buf ++ xgaTB } : Jit.JS) =
      xgaApp (xgaS1 s) (xgaShB ++ xgaTB) by simp only [xgaApp, List.append_assoc]]
    iapply xga_d2 (E := E) (Φ := Φ) (r15 := Gr[15]!) (k := k)
      ⟨c10, q104, q103, by rw [qk10 12 (by decide), q712], by rw [qk10 15 (by decide), q715]⟩ r10 hal hsl
      (by simp only [xgaApp, List.length_append]; omega) $$ Hc HR HΦ Hs HW HS
    unfold xgaQ
    iintro %f11 %⟨hR11, r11⟩ Hs HW HS
    have hty2 : (xgaDe (xgaApp (xgaS1 s) (xgaShB ++ xgaTB))).stype = s.stype := by
      rw [(xga_de_ty _).1]; exact xga_s1_ty s
    iapply xga_rf (E := E) (Φ := Φ) hR11 r11 (by rw [hty2]; exact hk) $$ Hc Hs HW HS
    unfold xgaQ
    iintro %f12 %⟨⟨c12, q124, -, -, q1215⟩, r12⟩ Hs HW HS
    iapply xga_fin (Gr := Gr) c12 r12 q124 q1215 hpr' $$ Hc S0 S1 S2 S3 S4 Hra Hs HW HS K
end main

end SafeJIT.X86.Sep
