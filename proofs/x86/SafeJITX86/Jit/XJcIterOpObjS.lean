import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjSX
import SafeJITX86.Jit.XJcIterOpObjD
import SafeJITX86.Jit.XJcIterModel
import SafeJITX86.Jit.XJcIterOpGlob
import SafeJITX86.Jit.XJcIterOpObjNT

/-! # `xji_case` for `SET_PROP` (`0x40ee4c`): the segments put together -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xjo10_stConv {j pmp : Addr} {s t : Jit.JS} (h : s = t) : xjSt j pmp s ⊢ xjSt j pmp t := by
  subst h; exact .rfl

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_gen_ic_check_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xjo10_setprop {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 44) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 44 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 44 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 44
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 44 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have htl := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  rw [Jit.xjo10_genInsn _ _ _ _ _ (by decide) (by decide), Jit.xjo10_gen44 _ _ _ _ hop] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  dsimp only at hbuf ⊢
  have e1 : ((d : Int) - 1).toNat = d - 1 := by omega
  rw [e1] at hbuf ⊢
  generalize hA : Jit.jexec (Jit.xo10SpA pc d) (xjcIn fi fb) s = rA at hbuf ⊢
  generalize hB : (Jit.jexec Jit.xo10SpB (xjcIn fi fb) rA.2).2 = sB at hbuf ⊢
  generalize hC : Jit.jexec Jit.xo10SpC (xjcIn fi fb) { sB with buf := sB.buf ++ [3] } = rC at hbuf ⊢
  generalize hD : (Jit.jexec (Jit.xo10SpD rC.1) (xjcIn fi fb) rC.2).2 = sD at hbuf ⊢
  generalize hE : Jit.jexec Jit.xo10SpE (xjcIn fi fb) sD = rE at hbuf ⊢
  obtain ⟨a0, a1, a2, hA1, ha0, ha1, ha2, hdC, hdE, l1, l2, l3, l4, l5, l6, hst, -, hgd⟩ :=
    xjo10_g44_facts hA hB hC hD hE
  simp only [List.length_append, show (xjcIn fi fb).fc = fi.fc from rfl] at l1
  rw [hA1] at hbuf ⊢
  have hL := xjo10_patch3 a0 a1 a2 (xjcIn fi fb) rE.2
  generalize hsL : (Jit.jexec (Jit.patchAll [a0, a1, a2]) (xjcIn fi fb) rE.2).2 = sL at hbuf hL ⊢
  have hLl : sL.buf.length = rE.2.buf.length := by rw [hL]; simp [xjSet4]
  have hLs : sL.stype = s.stype := by rw [hL]; exact hst
  have hLg : sL.guards = s.guards := by rw [hL]; exact hgd
  clear hL
  obtain ⟨htl1, -⟩ := htl
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, -⟩ := hg
  replace hrip : g .RIP = 0x40ee1d#64 := hrip
  unfold xjoGoal
  simp only [Int.toNat_natCast]
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, hsz, hpo, hdx, -⟩ := hi
  simp [Int.toNat_natCast, FnCode.effect, hop, opSize, opArgBytes] at hsz hpo hdx
  simp [Sep.Op.CONST, Sep.Op.GET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.POP, Sep.Op.SET_LOCAL,
    Sep.Op.SET_GLOBAL, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.RETURN, Sep.Op.DUP, Sep.Op.DUP2,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.JMP, Sep.Op.CALL, Sep.Op.NEW_ARRAY, Sep.Op.GET_ELEM,
    Sep.Op.SET_ELEM, Sep.Op.NEW_OBJECT, Sep.Op.GET_PROP, Sep.Op.SET_PROP] at hpo
  have hd2 : 2 ≤ d := by omega
  have hpc2 : pc + 2 < fi.fc.len := by omega
  have hdm : d ≤ fi.fc.maxStack := by omega
  have hnl : fi.fc.nlocals ≤ 65535 := hwf.2.2.1
  have hmx : fi.fc.maxStack ≤ 30001 := hwf.2.2.2.1
  rw [xjo10_spF_model d _ rE.1 hd2] at hbuf ⊢
  have hcm : (sL.buf ++ Jit.callMB 13 80).length < 2 ^ 27 := by
    simp only [xjSet4, List.length_set, List.length_append] at hbuf ⊢
    omega
  have hlE : (xjSet4 (sL.buf ++ Jit.callMB 13 80) rE.1
      (Jit.relTo rE.1 (sL.buf ++ Jit.callMB 13 80).length)).length + 2048 < 2 ^ 29 := by
    simp only [xjSet4, List.length_set]; omega
  have hlE2 : rE.2.buf.length < 2 ^ 27 := by
    rw [List.length_append] at hcm; omega
  have hks : d - 1 < s.stype.length := by
    rw [htl1]; exact (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
  ihave ⟨%hty, Hst⟩ := xjo10_styLt $$ Hst
  have ht : s.stype.getD (d - 1) 0 < 256 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hks]
    exact hty _ (List.getElem_mem _)
  ihave #Hnl := xjo5_nlocals $$ Hfn
  have F := xjo10_fr_open (S := S) (f := fr) (p := p) 45 (by decide)
  simp only [Nat.reduceMul] at F
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := F $$ Hfr
  ihave ⟨H8, Hsp⟩ := (slots_split (a := S + 8#64) (b := S + 16#64) 1 10 (by bv_omega)).1 $$ Hsp
  ihave ⟨H16, Hsp⟩ := (slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)).1 $$ Hsp
  ihave ⟨H24, Hsp⟩ := (slots_split (a := S + 24#64) (b := S + 32#64) 1 8 (by bv_omega)).1 $$ Hsp
  ihave ⟨Hmid, Hsp⟩ := (slots_split (a := S + 32#64) (b := S + 80#64) 6 2 (by bv_omega)).1 $$ Hsp
  ihave ⟨H80, H88⟩ := (slots_split (a := S + 80#64) (b := S + 88#64) 1 1 (by bv_omega)).1 $$ Hsp
  ihave ⟨%w16, H16⟩ := xjo5_cell $$ H16
  ihave ⟨H8a, H8b⟩ := xjn_half $$ H8
  ihave ⟨H24a, H24b⟩ := xjn_half $$ H24
  ihave ⟨H80a, H84⟩ := xjn_half $$ H80
  ihave ⟨H88a, H92⟩ := xjn_half $$ H88
  ihave ⟨%w8, H8a⟩ := xjn_any4 $$ H8a
  ihave ⟨%w24, H24a⟩ := xjn_any4 $$ H24a
  ihave ⟨%w80, H80a⟩ := xjn_any4 $$ H80a
  ihave ⟨%w84, H84⟩ := xjn_any4 $$ H84
  ihave ⟨%w88, H88a⟩ := xjn_any4 $$ H88a
  rw [show S + 80#64 + 4#64 = S + 84#64 by bv_omega]
  rw [ptsN_eq_bytes 4 (S + 8#64), ptsN_eq_bytes 4 (S + 24#64)]
  iapply xjo10_disp (op := 44) (d := d) (w0 := w16) hcfg hrip h4 h13 h5 hn hop (by decide) (by decide)
    (fun _ => by omega) (by omega) $$ HR Hfn Hp H16
  iintro %g1 %w %⟨hcfg1, hrip1, hk1, -, h44⟩ Hp H16
  obtain ⟨g0, g15, rfl⟩ := h44 (by decide)
  rw [if_neg (by decide), if_neg (by decide)] at hrip1
  ihave ⟨⟨%v10, H16⟩, H17⟩ := xjo10_cell17 $$ H16
  -- SA1
  have A1 := xjo10_spA1 (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s)
    (nl := fi.fc.nlocals) (d := d) (w8 := w8) (w10 := v10) hcfg1 hrip1 (by rw [hk1 4 (by decide), h4]) g0 g15
    (by rw [hk1 5 (by decide), h5]) rfl hS hsl hd2 (by omega) hnl hks (by omega)
  ihave #Hc1 := (rtCtx_text.trans xjo10_sa_code) $$ HR
  iapply A1 $$ HR HΦ Hc1 Hs Hos Hst H8a H16
  iintro %f1 %⟨hcfg2, hrip2, h42, hk2⟩ Hs Hos Hst H8a H16
  clear A1
  -- SA2
  ihave #Hc2 := (rtCtx_text.trans xjo10_sa2_code) $$ HR
  iapply xjo10_spA2 (E := E) (Φ := Φ) (os := os) (pm := pm) (p := p) (pmp := pmp) (fi := fi) (fb := fb)
    (s := { s with buf := s.buf ++ Jit.emitB 0 1 0x8b 7 true 3 (((fi.fc.nlocals : Int) + ((d : Int) - 2)) * 8) })
    hcfg2 hrip2 h42 (by rw [hk2 13 (by simp [calleeSaved]), hk1 13 (by decide), h13]) hS hsl hpc2
    (by simp only [List.length_append]; omega) $$ HR HΦ Hfn Hc2 Hp Hs Hos Hst
  iintro %f2 %⟨hcfg3, hrip3, h43, hk3⟩ Hp Hs Hos Hst
  -- SA3
  generalize hs2 : ({ s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 7 true 3
      (((fi.fc.nlocals : Int) + ((d : Int) - 2)) * 8) ++ Jit.liB 6 (Jit.icAddr (xjcIn fi fb) pc)) } :
      Jit.JS) = s2
  have hs2l : s2.buf.length = s.buf.length + (Jit.emitB 0 1 0x8b 7 true 3
      (((fi.fc.nlocals : Int) + ((d : Int) - 2)) * 8)).length +
      (Jit.liB 6 (Jit.icAddr (xjcIn fi fb) pc)).length := by
    subst hs2; simp only [List.length_append]
  have eA : Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) (xjcIn fi fb)
      { s2 with buf := (s2.buf ++ Jit.emitB 0 1 0x8b 2 true 3
        ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) } = rA := by
    subst hs2; rw [← hA, Jit.xjo10_spA_model]; rfl
  have A3 := xjo10_spA3 (E := E) (Φ := Φ) (os := os) (pm := pm) (p := p) (pmp := pmp) (fi := fi) (fb := fb)
    (s := s2) (d := d) (w0 := w80) (w1 := w84) (w2 := w88) hcfg3 hrip3 h43
    (by rw [hk3 15 (by simp [calleeSaved]), hk2 15 (by simp [calleeSaved]), g15]) hS hsl (by omega)
    (by omega) hnl (by omega)
  rw [eA, hA1] at A3
  simp only [List.getD_cons_zero, List.getD_cons_succ] at A3
  ihave #Hc3 := (rtCtx_text.trans xjo10_sa3_code) $$ HR
  iapply A3 $$ HR HΦ Hfn Hc3 Hp Hs Hos Hst H80a H84 H88a
  iintro %f3 %⟨hcfg4, hrip4, h44, h54, h04, hk4⟩ Hp Hs Hos Hst H80a H84 H88a
  clear A3
  -- SB
  have B := xjo10_spB (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := rA.2)
    hcfg4 hrip4 h44 h04 hS hsl (by omega)
  rw [hB] at B
  ihave #HcB := (rtCtx_text.trans xjo10_sb_code) $$ HR
  iapply B $$ HR HΦ HcB Hs Hos Hst
  iintro %f4 %⟨hcfg5, hrip5, h45, h155, hk5⟩ Hs Hos Hst
  clear B
  -- SP
  ihave ⟨Hs26, Hs19⟩ := (slots_split (a := S - 360#64) (b := S - 152#64) 26 19 (by bv_omega)).1 $$ Hs
  ihave #HcP := (rtCtx_text.trans xjo10_spP_code) $$ HR
  ihave #HcG0 := (rtCtx_text.trans xjo10_spG0_code) $$ HR
  ihave #HcG1 := (rtCtx_text.trans xjo10_spG1_code) $$ HR
  iapply xjo10_spP (E := E) (Φ := Φ) (pm := pm) (os := os) (pmp := pmp) (s := sB) (w18 := w24)
    hcfg5 hrip5 h45 (by omega) (by omega) $$ HcP HcG0 HcG1 HR HΦ Hs19 Hos H24a Hst
  iintro %f5 %⟨hcfg6, hrip6, h46, h86, h96, hk6⟩ Hs19 Hos ⟨%w24', H24a⟩ Hst
  ihave Hs := (slots_split (a := S - 360#64) (b := S - 152#64) 26 19 (by bv_omega)).2 $$ [Hs26 Hs19]
  · iframe
  -- SC1
  ihave #HcC1 := (rtCtx_text.trans xjo10_sc1_code) $$ HR
  iapply xjo10_spC1 (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := { sB with buf := sB.buf ++ [3] }) hcfg6 hrip6 h46 h86 h96 hS hsl
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) $$ HR HΦ HcC1 Hs Hos Hst
  iintro %f6 %⟨hcfg7, hrip7, h47, hk7⟩ Hs Hos Hst
  -- SC2
  generalize hs1 : ({ sB with buf := (sB.buf ++ [3] ++ Jit.emitB 0 1 1 1 false 10 0 ++
      Jit.emitB 0 1 0x89 2 true 10 0) } : Jit.JS) = s1
  have eC : rC = ((s1.buf ++ Jit.emitB 0 1 0x8b 1 true 6 8 ++ Jit.emitB 0 1 0x85 1 false 1 0 ++
      Jit.branchFwdB (some 4)).length - 4, { s1 with buf := (s1.buf ++ Jit.emitB 0 1 0x8b 1 true 6 8 ++
      Jit.emitB 0 1 0x85 1 false 1 0 ++ Jit.branchFwdB (some 4)) }) := by
    subst hs1; rw [← hC, Jit.xjo10_spC_model]
  have hs1l : s1.buf.length + 2048 < 2 ^ 29 := by
    have := congrArg (fun r => r.2.buf.length) eC
    simp only [List.length_append] at this; omega
  ihave #HcC2 := (rtCtx_text.trans xjo10_sc2_code) $$ HR
  iapply xjo10_spC2 (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := s1) hcfg7 hrip7 h47 hS hsl hs1l $$ HR HΦ HcC2 Hs Hos Hst
  iintro %f7 %⟨hcfg8, hrip8, h48, h08, hk8⟩ Hs Hos Hst
  ihave Hst := xjo10_stConv (congrArg Prod.snd eC).symm $$ Hst
  replace h08 : (f7 .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 rC.1 := by rw [h08, eC]
  -- SD
  have D := xjo10_spD (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := rC.2)
    (done := rC.1) (w18 := w24') hcfg8 hrip8 h48 h08 hS hsl (by omega) hdC
  rw [← xjo10_spD_model, hD] at D
  ihave #HcD := (rtCtx_text.trans xjo10_sd_code) $$ HR
  iapply D $$ HR HΦ HcD H24a Hs Hos Hst
  iintro %f8 %⟨hcfg9, hrip9, h49, hk9⟩ H24a Hs Hos Hst
  clear D
  -- SE
  have SE := xjo10_spE (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := sD)
    hcfg9 hrip9 h49 hS hsl (by omega)
  rw [hE] at SE
  ihave #HcE := (rtCtx_text.trans xjo10_se_code) $$ HR
  iapply SE $$ HR HΦ HcE Hs Hos Hst
  iintro %f9 %⟨hcfg10, hrip10, h410, h010, hk10⟩ Hs Hos Hst
  clear SE
  -- SL
  have c10 : ∀ i ∈ calleeSaved, (f9 .GPR)[i]! = (f4 .GPR)[i]! := fun i hi =>
    (hk10 i hi).trans ((hk9 i hi).trans ((hk8 i hi).trans ((hk7 i hi).trans (hk6 i hi))))
  ihave #HcL := (rtCtx_text.trans xjo10_sl_code) $$ HR
  iapply xjo10_spL (E := E) (Φ := Φ) (pmp := pmp) (s := rE.2) (i := xjcIn fi fb) hcfg10 hrip10 h410
    (by rw [c10 5 (by simp [calleeSaved]), hk5 5 (by simp), h54])
    (by rw [c10 15 (by simp [calleeSaved]), h155]) ha0 ha1 ha2 $$ HcL Hst H80a H84 H88a
  iintro %f10 %⟨hcfg11, hrip11, h411, hk11⟩ Hst H80a H84 H88a
  rw [hsL]
  -- SF
  have g011 : gpr32 f10 0 = BitVec.ofNat 32 rE.1 := by
    simp only [gpr32]
    rw [hk11 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h010
  ihave #HcF := (rtCtx_text.trans xjo10_sf_code) $$ HR
  iapply xjo10_spF (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := sL)
    (done := rE.1) (w18 := BitVec.ofNat 32 rC.1) hcfg11 hrip11 h411 g011 hS hsl (by omega) (by omega)
    $$ HR HΦ HcF H24a Hs Hos Hst
  iintro %f11 %⟨hcfg12, hrip12, h412, hk12⟩ H24a Hs Hos Hst
  -- ST
  have cf : ∀ i ∈ [3, 12, 13, 14], (f11 .GPR)[i]! = (g .GPR)[i]! := by
    intro i hi
    have hc : i ∈ calleeSaved := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [calleeSaved]
    have h6 : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    have hk : i ∈ xjo10Kept := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    rw [hk12 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega),
      hk11 i h6.1 h6.2.1 h6.2.2.1 h6.2.2.2.1 h6.2.2.2.2.1 h6.2.2.2.2.2.1 h6.2.2.2.2.2.2.1
      h6.2.2.2.2.2.2.2, c10 i hc,
      hk5 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega),
      hk4 i hi, hk3 i hc, hk2 i hc, hk1 i hk]
  ihave #HcT := (rtCtx_text.trans xjo10_st_code) $$ HR
  iapply xjo10_spStore (E := E) (Φ := Φ) (os := os) (pm := pm) (p := p) (pmp := pmp) (i := xjcIn fi fb)
    (s := { sL with
      buf := xjSet4 (sL.buf ++ Jit.callMB 13 80) rE.1 (Jit.relTo rE.1 (sL.buf ++ Jit.callMB 13 80).length) })
    (k := d - 2) (nl := fi.fc.nlocals) (t := s.stype.getD (d - 1) 0) hcfg12 hrip12 h412 rfl hnl (by omega)
    (by show d - 2 < sL.stype.length; rw [hLs]; omega) ht hS hsl hlE
    $$ HR HΦ HcT Hnl Hp H8a H16 Hs Hos Hst
  iintro %f12 %⟨hcfg13, hR, h413, hk13⟩ Hp H8a H16 Hs Hos Hst
  have cf2 : ∀ i ∈ [3, 12, 13, 14], (f12 .GPR)[i]! = (g .GPR)[i]! := by
    intro i hi
    rw [hk13 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega), cf i hi]
  ihave H16 := xjo10_uncell17 $$ H16 H17
  ihave H8a := xjn_ab4 $$ H8a
  ihave H8 := xjn_unhalf $$ H8a H8b
  ihave H24a := xjn_ab4 $$ H24a
  ihave H24 := xjn_unhalf $$ H24a H24b
  rw [ptsN_eq_bytes 4 (S + 80#64), ptsN_eq_bytes 4 (S + 84#64), ptsN_eq_bytes 4 (S + 88#64)]
  ihave H80a := xjn_ab4 $$ H80a
  ihave H84 := xjn_ab4 $$ H84
  ihave H88a := xjn_ab4 $$ H88a
  rw [show S + 84#64 = S + 80#64 + 4#64 by bv_omega]
  ihave H80 := xjn_unhalf $$ H80a H84
  ihave H88 := xjn_unhalf $$ H88a H92
  ihave Hsp := (slots_split (a := S + 80#64) (b := S + 88#64) 1 1 (by bv_omega)).2 $$ [H80 H88]
  · iframe
  ihave Hsp := (slots_split (a := S + 32#64) (b := S + 80#64) 6 2 (by bv_omega)).2 $$ [Hmid Hsp]
  · iframe
  ihave Hsp := (slots_split (a := S + 24#64) (b := S + 32#64) 1 8 (by bv_omega)).2 $$ [H24 Hsp]
  · iframe
  ihave Hsp := (slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)).2 $$ [H16 Hsp]
  · iframe
  ihave Hsp := (slots_split (a := S + 8#64) (b := S + 16#64) 1 10 (by bv_omega)).2 $$ [H8 Hsp]
  · iframe
  ihave Hfr := Hfr $$ Hp Hsp Hs
  simp only [Nat.add_zero, show (xjcIn fi fb).fc = fi.fc from rfl]
  rcases hR with ⟨hr, hgl⟩ | ⟨hr, hgl⟩
  · iapply K $$ %f12 %⟨hcfg13, h413, (cf2 14 (by simp)).trans h14, (cf2 13 (by simp)).trans h13,
      (cf2 3 (by simp)).trans h3, (cf2 12 (by simp)).trans h12, .inr (.inr (.inl ⟨hr, hgl⟩))⟩
      Hpc Hfr Hos Hfb Hst
  · iapply K $$ %f12 %⟨hcfg13, h413, (cf2 14 (by simp)).trans h14, (cf2 13 (by simp)).trans h13,
      (cf2 3 (by simp)).trans h3, (cf2 12 (by simp)).trans h12, .inr (.inr (.inr (.inr ⟨hr, hgl⟩)))⟩
      Hpc Hfr Hos Hfb Hst
end

end SafeJIT.X86.Sep
