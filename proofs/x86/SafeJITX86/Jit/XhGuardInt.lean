/-
`guard_int(j, r, k)` (`0x40ca50`): `xh_guard_int_spec`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGuardIntP
import SafeJITX86.Jit.XhGuardIntT
import SafeJITX86.Jit.XhGuardIntB
import SafeJITX86.Jit.XhGuardIntI
import SafeJITX86.Jit.XhGuardIntD
import SafeJITX86.Jit.XhGuardIntR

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

theorem xgi_len_tag (r : Nat) : (Jit.tagOfB r).length ≤ 21 := by
  have := xp_emitB_len 0 1 0x89 r false Jit.T0 0
  have := xp_emitB_len 0 1 0xc1 Jit.SH_SHR false Jit.T0 0
  simp only [Jit.tagOfB, List.length_append, List.length_cons, List.length_nil]; omega

theorem xgi_len_hb (r : Nat) : (xgiHB r).length ≤ 40 := by
  have := xgi_len_tag r
  have := xp_emitB_len 0 0 0x81 7 false 11 0
  simp only [xgiHB, Jit.le32, List.length_append, List.length_cons, List.length_nil]; omega

theorem xgi_len_de (s : Jit.JS) : (xgiDe s).buf.length ≤ s.buf.length + 6 := by
  unfold xgiDe; split
  · simp
  · simp

theorem xgi_rf_buf (k : Nat) (s : Jit.JS) : (xgiRf k s).buf = s.buf := by
  unfold xgiRf; split <;> rfl

variable [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

theorem xgi_hb_eq (bs : List Byte) (r : Nat) :
    bs ++ Jit.tagOfB r ++ Jit.emitB 0 0 0x81 7 false 11 0 ++ [xgiLB 0] ++ [xgiLB 1] ++ [xgiLB 2] ++ [xgiLB 3] =
      bs ++ xgiHB r := by
  rw [xgiHB, ← xgi_lb_le32]; simp only [List.append_assoc, List.cons_append, List.nil_append]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
spec_holds xh_guard_int_spec := by
  replace hrip : f .RIP = 0x40ca50#64 := hrip
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = S at *
  rw [xgi_jexec]
  iintro #HR #HΦ Hs HW HS Hra K
  ihave #Hc := (rtCtx_text.trans xgi_code) $$ HR
  rw [show S - 352 = S - 16 - 336 by bv_omega]
  ihave ⟨Hs, H7⟩ := (slots_split (b := S - 56) 37 7 (by bv_omega)).1 $$ Hs
  ihave ⟨Hpad, H6⟩ := (slots_split (b := S - 48) 1 6 (by bv_omega)).1 $$ H7
  iapply xgi_pro (E := E) (Φ := Φ) (s := s) (k := k) (r := r) hcfg hrip hG hsp h7 h6 h2 hr hk $$ Hc H6 HS
  iintro %f1 %⟨r1, hR1, q17, q16⟩ S0 S1 S2 S3 S4 S5 HS
  have hal' : (S - 16).toNat % 16 = 8 := by bv_omega
  have hsl' : 344 ≤ (S - 16).toNat := by bv_omega
  by_cases hc : s.stype.getD k 0 = 1
  · rw [if_pos hc] at r1
    rw [if_pos hc]
    ihave ⟨HB, Hback⟩ := xgi_xjB $$ HS
    iapply xgi_tl (E := E) (Φ := Φ) (Gr := Gr) (pm := pm) (os := os) hR1 r1 hal' hsl' hr (by omega) hpr'
      $$ Hc HR HΦ Hs HW HB S0 S1 S2 S3 S4 S5 Hra
    iintro %f2 %hret Hs SS HW HB Hra
    ihave Hs := slots_cat 37 1 (b := S - 56) (by bv_omega) $$ Hs Hpad
    ihave Hs := (slots_cat (a := S - 16 - 336) 38 6 (b := S - 48) (by bv_omega) :
      ⊢ slots (S - 16 - 336) 38 -∗ slots (S - 48) 6 -∗ slots (S - 16 - 336) 44) $$ Hs SS
    ihave HS := Hback $$ %(s.buf ++ xgiMB r) HB
    ihave HS := xea_cv (P := xjSt j pmp { s with buf := s.buf ++ xgiMB r }) (Q := xjSt j pmp (xgiApp s (xgiMB r))) rfl $$ HS
    iapply K $$ %f2 %hret [Hs HW HS] Hra
    isplitl [Hs]
    · iexact Hs
    isplitl [HW]
    · iexact HW
    iexact HS
  · rw [if_neg hc] at r1
    rw [if_neg hc]
    obtain ⟨c1, h41, h31, h131, h121⟩ := hR1
    have l1 := xgi_len_tag r
    have l2 := xp_emitB_len 0 0 0x81 7 false 11 0
    have l3 := xgi_len_hb r
    ihave ⟨HB, Hback⟩ := xgi_xjB $$ HS
    iapply xgi_pb (E := E) (Φ := Φ) (pm := pm) (os := os) (r := r) c1 r1 h41 hal' hsl' h31 q17 q16 hr (by omega)
      $$ Hc HR HΦ Hs HW HB
    iintro %f2 %h2 Hs HW HB
    iapply xgi_it (E := E) (Φ := Φ) (n := 0) h2 (by omega) hsl'
      (by simp only [List.length_append]; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f3 %h3 Hs HW HB
    iapply xgi_it (E := E) (Φ := Φ) (n := 1) h3 (by omega) hsl'
      (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f4 %h4 Hs HW HB
    iapply xgi_it (E := E) (Φ := Φ) (n := 2) h4 (by omega) hsl'
      (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f5 %h5 Hs HW HB
    iapply xgi_it (E := E) (Φ := Φ) (n := 3) h5 (by omega) hsl'
      (by simp only [List.length_append, List.length_singleton]; omega) $$ Hc HR HΦ Hs HW HB
    iintro %f6 %h6 Hs HW HB
    obtain ⟨c6, r6, q64, q63, -, -, q612, q613⟩ := h6
    rw [if_pos rfl] at r6
    rw [xgi_hb_eq]
    ihave HS := Hback $$ %(s.buf ++ xgiHB r) HB
    rw [show ({ s with buf := s.buf ++ xgiHB r } : Jit.JS) = xgiApp s (xgiHB r) from rfl]
    iapply xgi_d1 (E := E) (Φ := Φ) (pm := pm) (k := k) (r := r)
      ⟨c6, q64, q63, by rw [q613, h131], by rw [q612, h121]⟩ r6 hal' hsl'
      (by simp only [xgiApp, List.length_append]; omega) $$ Hc HR HΦ Hs HW HS
    unfold xgiQ
    iintro %f7 %⟨hR7, r7⟩ Hs HW HS
    iapply xgi_rf (E := E) (Φ := Φ) hR7 r7 (by rw [(xgi_de_ty _).1]; exact hk) $$ Hc Hs HW HS
    unfold xgiQ
    iintro %f8 %⟨hR8, r8⟩ Hs HW HS
    have l4 := xgi_len_de (xgiApp s (xgiHB r))
    have l5 := xgi_rf_buf k (xgiDe (xgiApp s (xgiHB r)))
    ihave ⟨HB, Hback⟩ := xgi_xjB $$ HS
    iapply xgi_tl (E := E) (Φ := Φ) (Gr := Gr) (pm := pm) (os := os) hR8 r8 hal' hsl' hr
      (by rw [l5]; simp only [xgiApp, List.length_append] at l4 ⊢; omega) hpr'
      $$ Hc HR HΦ Hs HW HB S0 S1 S2 S3 S4 S5 Hra
    iintro %f9 %hret Hs SS HW HB Hra
    ihave Hs := slots_cat 37 1 (b := S - 56) (by bv_omega) $$ Hs Hpad
    ihave Hs := (slots_cat (a := S - 16 - 336) 38 6 (b := S - 48) (by bv_omega) :
      ⊢ slots (S - 16 - 336) 38 -∗ slots (S - 48) 6 -∗ slots (S - 16 - 336) 44) $$ Hs SS
    ihave HS := Hback $$ %((xgiRf k (xgiDe (xgiApp s (xgiHB r)))).buf ++ xgiMB r) HB
    ihave HS := xea_cv (P := xjSt j pmp { xgiRf k (xgiDe (xgiApp s (xgiHB r))) with buf := (xgiRf k (xgiDe (xgiApp s (xgiHB r)))).buf ++ xgiMB r })
      (Q := xjSt j pmp (xgiApp (xgiRf k (xgiDe (xgiApp s (xgiHB r)))) (xgiMB r))) rfl $$ HS
    iapply K $$ %f9 %hret [Hs HW HS] Hra
    isplitl [Hs]
    · iexact Hs
    isplitl [HW]
    · iexact HW
    iexact HS
end main

end SafeJIT.X86.Sep
