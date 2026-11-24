import SafeJIT.X86.Jit.XG.CompilePassH
import SafeJIT.X86.Jit.XG.CompilePassI

/-! # `compile_pass(fn, lf, nf, install)` (`0x411660`): `compile_pass_spec`

The prologue `xcp_a0`, the field stores and allocations `xcp_a1`, then `xcp_b` (the initial
state, the code generation `xcp_mid` and the tail `xcp_tl`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep.XCp
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xcp_osE {os : OS} : xjOs os ⊢ osIs os ∗ stdStreams os ∗ errno ∗ allocInv := .rfl

theorem xcp_osI {os : OS} : osIs os ∗ stdStreams os ∗ errno ∗ allocInv ⊢ xjOs os := .rfl

theorem xcp_mvv {a : Addr} {dq : DFrac} {pr : Perm} {n : Nat} {v w : BitVec (8 * n)} (h : v = w) :
    ptsN a dq pr n v ⊢ ptsN a dq pr n w := h ▸ .rfl

theorem xcp_fnwf {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.CodeWF ∧ 1 ≤ fi.fc.maxStack⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro; exact ⟨h.1, h.2.2.2.2.2.2.2.2.1⟩

theorem xcp_ar {S : Addr} (hal : (S + 552#64).toNat % 16 = 8)
    (hsl : 8 * (jcW - 16) ≤ (S + 552#64).toNat) :
    S.toNat % 16 = 0 ∧ 8 * 29915 ≤ S.toNat ∧ (S + 0x30#64).toNat % 8 = 0 ∧ 552 ≤ (S + 552#64).toNat ∧
      S + 552#64 - 552 + 0x30#64 = S + 0x30#64 ∧ S + 552#64 - 552 = S ∧
      S - 136#64 = S - BitVec.ofNat 64 (8 * 29915) + BitVec.ofNat 64 (8 * 29898) ∧
      S - 8#64 = S - 136#64 + BitVec.ofNat 64 (8 * 16) := by
  simp only [jcW] at hsl
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega,
    by bv_omega⟩

section
variable [HG : HeapGS] [SafeJIT.Holds xmalloc_spec.Stmt] [SafeJIT.Holds memset_spec.Stmt]
  [SafeJIT.Holds free_spec.Stmt] [SafeJIT.Holds xcp_ftr.Stmt]
  [SafeJIT.Holds xcp_dbg.Stmt] [SafeJIT.Holds install_code_spec.Stmt]
  [SafeJIT.Holds gen_step_spec.Stmt] [SafeJIT.Holds forget_all_spec.Stmt]
  [SafeJIT.Holds gen_prologue_spec.Stmt] [SafeJIT.Holds apply_fixups_spec.Stmt]

set_option maxHeartbeats 16000000 in
spec_holds compile_pass_spec := by
  generalize hS0 : (f .GPR)[4]! = S0 at *
  obtain ⟨S, rfl⟩ : ∃ S, S0 = S + 552#64 := ⟨S0 - 552#64, (BitVec.sub_add_cancel _ _).symm⟩
  obtain ⟨hal', hS8, hJ8, h488, e1, e2, e3, e4⟩ := xcp_ar hal hsl
  have hrip' : f .RIP = 0x411660#64 := hrip
  iintro #Hrt #Hphi #Hvm #Hob Hsl Hrw Hgl Hjs Hlf Hnf Hr Hk
  ihave #Hfn := xjt_fnRo $$ Hob
  ihave %hpa := objAt_al $$ Hob
  ihave %hwf := xcp_fnwf $$ Hfn
  ihave %hb := xcp_fnbnd $$ Hfn
  ihave %hpm := (@SafeJIT.X86.Sep.rtCtx_pm G pm) $$ Hrt
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ Hrt
  ihave #Hc := xcp_code $$ Ht
  ihave #Hct := xcp_tail $$ Ht
  ihave ⟨Hs, H6, HJs, H1b0, Hp⟩ := (xcp_frame (S := S)).2 $$ Hsl
  ihave ⟨Hs, S17⟩ := (slots_split (b := S - 136#64) 29898 17 e3).1 $$ Hs
  ihave ⟨S16, S1⟩ := (slots_split (b := S - 8#64) 16 1 e4).1 $$ S17
  ihave HJs := slots_mv e1.symm $$ HJs
  iapply (xcp_a0 (E := E) (Φ := Φ) (f := f) hcfg hrip' hS0 h488) $$ Hc Hp HJs
  iintro %ga %⟨hcfga, hripa, ha4, ha5, ha12, ha13, ha6, ha2, ha14, ha3⟩ Q3 Q5 Q12 Q13 Q14 Q15 Hz
  ihave Hz := xcp_mvb e1 $$ Hz
  ihave ⟨Z0, Z8, Z16, Z20, Z24, Z32, Z40, Z44, Z48, Z52, Z56, Z312, Z316, Z320, Z328, Z336, Z344, A1,
    Z352, Z360, Z368, Z376, Z377, A2, Z380, Z384, Z392, Z400, Z404, Z408⟩ := xcp_zsplit $$ Hz
  ihave ⟨%os, %fb, %hfb, Hos, Hfb, Hrw⟩ := xcp_rtW $$ Hob Hrw
  ihave ⟨O1, O2, O3, O4⟩ := xcp_osE $$ Hos
  iapply (xcp_a1 (E := E) (Φ := Φ) (g := ga) (S := S) (J := S + 0x30#64) (p := p) (os := os) (pm := pm)
    (fi := fi) hcfga hripa (ha4.trans e2) (ha5.trans h7) rfl (ha12.trans e1) ha3 ha14 hb.1 hb.2 hwf.2
    hwf.1.2.2.2.1 hwf.1.2.2.1) $$ Hc Hrt Hphi Hfn S16 S1 O1 O2 O3 O4 Z0 Z24 Z320 Z328 Z336 Z352 Z360 Z368 Z376 Z384 Z392
  iintro %g' %pmp %ps %pq %pl %hdp %pk %pa %⟨hc', hr', h4', h5', h12', h7', h3', h13'⟩ S16 S1 O1 O2 O3 O4 PJ P24 Mp
    P320 Ms P328 Mq P336 Ml P352 P360 P368 Mh P376 P384 Mk P392 Ma
  ihave Hos := xcp_osI $$ [O1 O2 O3 O4]
  · iframe
  ihave S17 := (slots_split (b := S - 8#64) 16 1 e4).2 $$ [S16 S1]
  · iframe
  ihave Hs := (slots_split (b := S - 136#64) 29898 17 e3).2 $$ [Hs S17]
  · iframe
  ihave P352 := xcp_mvv (ha6.trans h6) $$ P352
  ihave P360 := xcp_mvv (ha2.trans h2) $$ P360
  have hfp : p.toNat % 8 = 0 := by omega
  have K := (xcp_b (E := E) (Φ := Φ) (g := g')
    (e := XGEnv.mk os pm fi (xjcInL fi fb lf) (S + 0x30#64) p pmp lfp nfp hdp rfl rfl rfl rfl rfl rfl hfb hlf
      hpm hJ8 hfp hwf.1.2.2.1 ⟨hwf.2, hwf.1.2.2.2.1⟩ hb.2)
    (Gr0 := f .GPR) (S := S) (ra := ra) (ps := ps) (pq := pq) (pl := pl) (pk := pk) (pa := pa) (dq := dq') (pm' := pm')
    (inst := inst) (nj := nj) (Ee := Ee) (ob := ob) (nf := nf) hpr' hc' hr' h4' h5' h12' h7' h3'
    (by rw [h13', ha13, h1]) rfl hal' hS8 hS0 hnf hnj)
  dsimp only [xjcInL] at K
  iapply K $$ Hc Hct Hrt Hphi Hvm Hob Hfn Hs H6 H1b0 A1 A2
    Hgl Hjs Q3 Q5 Q12 Q13 Q14 Q15 Hr Hos Hfb Hrw PJ
    [Z8 Z16 Z20 P24 Mp Z32 Z40 Z44 Z48 Z52 Z56 Z312 Z316 P320 P328 P336 Ms Mq Ml Z344]
    [P352 Hlf P360 Hnf P368 Mh P376] [Z377 Z380 P384 Mk P392 Ma Z400 Z404 Z408]
  · iframe
  · iframe
  · iframe
  · unfold xcpQ; iexact Hk

end

end SafeJIT.X86.Sep.XCp
