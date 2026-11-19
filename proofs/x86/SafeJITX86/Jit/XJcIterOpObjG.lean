import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjGF
import SafeJITX86.Jit.XJcIterOpObjD
import SafeJITX86.Jit.XJcIterModel
import SafeJITX86.Jit.XJcIterOpGlob
import SafeJITX86.Jit.XJcIterOpObjNT

/-! # `xji_case` for `GET_PROP` (`0x40d2b7`): the segments put together -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_gen_ic_check_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xjo10_getprop {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 43) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 43 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 43 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 43
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 43 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have htl := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  rw [Jit.xjo10_genInsn _ _ _ _ _ (by decide) (by decide), Jit.xjo10_gen43 _ _ _ _ hop] at hbuf ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  dsimp only at hbuf ⊢
  generalize hA : (Jit.jexec (Jit.xo10GpA pc d) (xjcIn fi fb) s).2 = sA at hbuf ⊢
  generalize hB : Jit.jexec Jit.xo10GpB (xjcIn fi fb) sA = rB at hbuf ⊢
  generalize hC : (Jit.jexec Jit.xo10GpC (xjcIn fi fb) rB.2).2 = sC at hbuf ⊢
  generalize hD : Jit.jexec Jit.xo10GpD (xjcIn fi fb) { sC with buf := sC.buf ++ [3] } = rD at hbuf ⊢
  obtain ⟨a0, a1, a2, hA1, ha0, ha1, ha2, ha3, hdn, l1, l2, l3, l4, l5, hst⟩ := xjo10_g43_facts hA hB hC hD
  rw [hA1] at hbuf ⊢
  simp only [List.cons_append, List.nil_append] at hbuf ⊢
  have hL := xjo10_patch4 a0 a1 a2 rB.1 (xjcIn fi fb) rD.2
  generalize hsL : (Jit.jexec (Jit.patchAll [a0, a1, a2, rB.1]) (xjcIn fi fb) rD.2).2 = sL at hbuf hL ⊢
  have hLl : sL.buf.length = rD.2.buf.length := by rw [hL]; simp [xjSet4]
  have hLs : sL.stype = s.stype := by rw [hL]; exact hst
  clear hL
  obtain ⟨htl1, -⟩ := htl
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, -⟩ := hg
  replace hrip : g .RIP = 0x40b91d#64 := hrip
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
  have hd1 : 1 ≤ d := by omega
  have hpc2 : pc + 2 < fi.fc.len := by omega
  have hdm : d ≤ fi.fc.maxStack := by omega
  have hcm : (sL.buf ++ Jit.callMB 13 72).length < 2 ^ 27 := by
    rw [xjo10_gpE_model d rD.1 hd1] at hbuf
    simp only [xjSet4, List.length_set, List.length_append] at hbuf ⊢
    omega
  have hlE : (xjSet4 (sL.buf ++ Jit.callMB 13 72) rD.1
      (Jit.relTo rD.1 (sL.buf ++ Jit.callMB 13 72).length)).length + 2048 < 2 ^ 29 := by
    simp only [xjSet4, List.length_set]; omega
  have hlD : rD.2.buf.length < 2 ^ 27 := by
    rw [List.length_append] at hcm; omega
  have hnl : fi.fc.nlocals ≤ 65535 := hwf.2.2.1
  have hmx : fi.fc.maxStack ≤ 30001 := hwf.2.2.2.1
  have hks : d - 1 < sL.stype.length := by
    rw [hLs, htl1]; exact (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
  ihave #Hnl := xjo5_nlocals $$ Hfn
  have F := xjo10_fr_open (S := S) (f := fr) (p := p) 45 (by decide)
  simp only [Nat.reduceMul] at F
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := F $$ Hfr
  ihave ⟨H8, Hsp⟩ := (slots_split (a := S + 8#64) (b := S + 16#64) 1 10 (by bv_omega)).1 $$ Hsp
  ihave ⟨H16, Hsp⟩ := (slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)).1 $$ Hsp
  ihave ⟨H24, Hsp⟩ := (slots_split (a := S + 24#64) (b := S + 32#64) 1 8 (by bv_omega)).1 $$ Hsp
  ihave ⟨H32, Hsp⟩ := (slots_split (a := S + 32#64) (b := S + 40#64) 1 7 (by bv_omega)).1 $$ Hsp
  ihave ⟨Hmid, Hsp⟩ := (slots_split (a := S + 40#64) (b := S + 80#64) 5 2 (by bv_omega)).1 $$ Hsp
  ihave ⟨H80, H88⟩ := (slots_split (a := S + 80#64) (b := S + 88#64) 1 1 (by bv_omega)).1 $$ Hsp
  ihave ⟨%w16, H16⟩ := xjo5_cell $$ H16
  ihave ⟨%w24, H24⟩ := xjo5_cell $$ H24
  ihave ⟨H8a, H8b⟩ := xjn_half $$ H8
  ihave ⟨H32a, H32b⟩ := xjn_half $$ H32
  ihave ⟨H80a, H84⟩ := xjn_half $$ H80
  ihave ⟨H88a, H92⟩ := xjn_half $$ H88
  ihave ⟨%w8, H8a⟩ := xjn_any4 $$ H8a
  ihave ⟨%w32, H32a⟩ := xjn_any4 $$ H32a
  ihave ⟨%w80, H80a⟩ := xjn_any4 $$ H80a
  ihave ⟨%w84, H84⟩ := xjn_any4 $$ H84
  ihave ⟨%w88, H88a⟩ := xjn_any4 $$ H88a
  ihave ⟨%w92, H92⟩ := xjn_any4 $$ H92
  rw [show S + 80#64 + 4#64 = S + 84#64 by bv_omega, show S + 88#64 + 4#64 = S + 92#64 by bv_omega]
  rw [ptsN_eq_bytes 4 (S + 8#64), ptsN_eq_bytes 4 (S + 32#64), ptsN_eq_bytes 4 (S + 92#64)]
  iapply xjo10_disp (op := 43) (d := d) (w0 := w16) hcfg hrip h4 h13 h5 hn hop (by decide) (by decide)
    (fun _ => hd1) (by omega) $$ HR Hfn Hp H16
  iintro %g1 %w %⟨hcfg1, hrip1, hk1, -, h43⟩ Hp H16
  obtain ⟨g0, g15, rfl⟩ := h43 (by decide)
  rw [if_neg (by decide), if_pos rfl] at hrip1
  have A := xjo10_gpA (E := E) (Φ := Φ) (os := os) (pm := pm) (p := p) (pmp := pmp) (fb := fb) (s := s)
    (w0 := w80) (w1 := w84) (w2 := w88) hcfg1 hrip1 (by rw [hk1 4 (by decide), h4]) g0 g15
    (by rw [hk1 13 (by decide), h13]) hS hsl hd1 (by omega) hnl hpc2 (by omega)
  rw [hA, hA1] at A
  simp only [List.getD_cons_zero, List.getD_cons_succ] at A
  ihave #HcA := (rtCtx_text.trans xjo10_gpA_code) $$ HR
  iapply A $$ HR HΦ Hfn HcA Hp Hs Hos Hst H80a H84 H88a
  iintro %f1 %⟨hcfg1', hrip1', h41, h51, h01, hk1'⟩ Hp Hs Hos Hst H80a H84 H88a
  clear A
  have B := xjo10_gpB (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := sA)
    (w8 := w8) hcfg1' hrip1' h41 h01 hS hsl (by omega)
  rw [hB] at B
  ihave #HcB := (rtCtx_text.trans xjo10_gpB_code) $$ HR
  iapply B $$ HR HΦ HcB Hs Hos Hst H8a
  iintro %f2 %⟨hcfg2, hrip2, h42, h02, hk2⟩ Hs Hos Hst H8a
  clear B
  have C := xjo10_gpC (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := rB.2)
    (w5c := w92) (w18 := w24) hcfg2 hrip2 h42 h02 hS hsl (by omega)
  rw [hC] at C
  ihave #HcC := (rtCtx_text.trans xjo10_gpC_code) $$ HR
  iapply C $$ HR HΦ HcC Hs Hos Hst H8a H24 H92
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs Hos Hst H8a H24 H92
  clear C
  ihave ⟨Hs26, Hs19⟩ := (slots_split (a := S - 360#64) (b := S - 152#64) 26 19 (by bv_omega)).1 $$ Hs
  ihave #HcP := (rtCtx_text.trans xjo10_gpP_code) $$ HR
  ihave #HcG := (rtCtx_text.trans xjo10_gpG_code) $$ HR
  iapply xjo10_gpP (E := E) (Φ := Φ) (pm := pm) (os := os) (pmp := pmp) (s := sC) (w20 := w32)
    hcfg3 hrip3 h43 l4 (by omega) $$ HcP HcG HR HΦ Hs19 Hos H32a Hst
  iintro %f4 %⟨hcfg4, hrip4, h44, h84, h94, hk4⟩ Hs19 Hos ⟨%w32', H32a⟩ Hst
  ihave Hs := (slots_split (a := S - 360#64) (b := S - 152#64) 26 19 (by bv_omega)).2 $$ [Hs26 Hs19]
  · iframe
  have D := xjo10_gpD (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := { sC with buf := sC.buf ++ [3] }) hcfg4 hrip4 h44 h84 h94 hS hsl
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  rw [hD] at D
  ihave #HcD := (rtCtx_text.trans xjo10_gpD_code) $$ HR
  iapply D $$ HR HΦ HcD Hs Hos Hst
  iintro %f5 %⟨hcfg5, hrip5, h45, h05, hk5⟩ Hs Hos Hst
  clear D
  have c5 : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = (f1 .GPR)[i]! := fun i hi =>
    (hk5 i hi).trans ((hk4 i hi).trans ((hk3 i hi).trans (hk2 i hi)))
  ihave #HcL := (rtCtx_text.trans xjo10_gl_code) $$ HR
  ihave H92 := ptsN_of_bytes $$ H92
  iapply xjo10_gpL (E := E) (Φ := Φ) (pmp := pmp) (s := rD.2) (i := xjcIn fi fb) hcfg5 hrip5 h45
    (by rw [c5 5 (by simp [calleeSaved]), h51]) ha0 ha1 ha2 ha3 $$ HcL Hst H8a H24 H80a H84 H88a H92
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ Hst H8a H24 H80a H84 H88a H92
  rw [hsL]
  have g06 : gpr32 f6 0 = BitVec.ofNat 32 rD.1 := by
    simp only [gpr32]
    rw [hk6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact h05
  ihave #HcE := (rtCtx_text.trans xjo10_ge_code) $$ HR
  iapply xjo10_geA (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := sL)
    (done := rD.1) hcfg6 hrip6 h46 g06 hS hsl (by omega) (by omega) $$ HR HΦ HcE H8a Hs Hos Hst
  iintro %f7 %⟨hcfg7, hrip7, h47, hk7⟩ H8a Hs Hos Hst
  have cg : ∀ i ∈ [3, 12, 13, 14, 15], (f7 .GPR)[i]! = (g1 .GPR)[i]! := by
    intro i hi
    have hc : i ∈ calleeSaved := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved]
    have h6 : i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 5 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8 ∧ i ≠ 9 ∧ i ≠ 10 := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hk7 i hc, hk6 i h6.1 h6.2.1 h6.2.2.1 h6.2.2.2.1 h6.2.2.2.2.1 h6.2.2.2.2.2.1 h6.2.2.2.2.2.2.1
      h6.2.2.2.2.2.2.2, c5 i hc, hk1' i hi]
  iapply xjo10_geT (E := E) (Φ := Φ) (os := os) (pm := pm) (p := p) (pmp := pmp) (i := xjcIn fi fb)
    (s := { sL with
      buf := xjSet4 (sL.buf ++ Jit.callMB 13 72) rD.1 (Jit.relTo rD.1 (sL.buf ++ Jit.callMB 13 72).length) })
    (k := d - 1) (nl := fi.fc.nlocals) hcfg7 hrip7 h47 ((cg 15 (by simp)).trans g15) rfl hnl (by omega)
    hks hS hsl hlE $$ HR HΦ HcE Hnl Hp H16 Hs Hos Hst
  iintro %f8 %⟨hcfg8, hrip8, h48, hk8, g08⟩ Hp H16 Hs Hos Hst
  have cf : ∀ i ∈ [3, 12, 13, 14], (f8 .GPR)[i]! = (g .GPR)[i]! := by
    intro i hi
    rw [hk8 i hi, cg i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega)]
    have hk : i ∈ xjo10Kept := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    exact hk1 i hk
  ihave H8a := xjn_ab4 $$ H8a
  ihave H8 := xjn_unhalf $$ H8a H8b
  ihave H32a := xjn_ab4 $$ H32a
  ihave H32 := xjn_unhalf $$ H32a H32b
  rw [ptsN_eq_bytes 4 (S + 80#64), ptsN_eq_bytes 4 (S + 84#64), ptsN_eq_bytes 4 (S + 88#64),
    ptsN_eq_bytes 4 (S + 92#64)]
  ihave H80a := xjn_ab4 $$ H80a
  ihave H84 := xjn_ab4 $$ H84
  ihave H88a := xjn_ab4 $$ H88a
  ihave H92 := xjn_ab4 $$ H92
  rw [show S + 84#64 = S + 80#64 + 4#64 by bv_omega, show S + 92#64 = S + 88#64 + 4#64 by bv_omega]
  ihave H80 := xjn_unhalf $$ H80a H84
  ihave H88 := xjn_unhalf $$ H88a H92
  ihave H16 := xjo5_uncell $$ H16
  ihave H24 := xjo5_uncell $$ H24
  ihave Hsp := (slots_split (a := S + 80#64) (b := S + 88#64) 1 1 (by bv_omega)).2 $$ [H80 H88]
  · iframe
  ihave Hsp := (slots_split (a := S + 40#64) (b := S + 80#64) 5 2 (by bv_omega)).2 $$ [Hmid Hsp]
  · iframe
  ihave Hsp := (slots_split (a := S + 32#64) (b := S + 40#64) 1 7 (by bv_omega)).2 $$ [H32 Hsp]
  · iframe
  ihave Hsp := (slots_split (a := S + 24#64) (b := S + 32#64) 1 8 (by bv_omega)).2 $$ [H24 Hsp]
  · iframe
  ihave Hsp := (slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)).2 $$ [H16 Hsp]
  · iframe
  ihave Hsp := (slots_split (a := S + 8#64) (b := S + 16#64) 1 10 (by bv_omega)).2 $$ [H8 Hsp]
  · iframe
  ihave Hfr := Hfr $$ Hp Hsp Hs
  rw [xjo10_gpE_model d rD.1 hd1]
  simp only [Nat.add_zero, show (xjcIn fi fb).fc = fi.fc from rfl]
  iapply K $$ %f8 %⟨hcfg8, h48, (cf 14 (by simp)).trans h14, (cf 13 (by simp)).trans h13,
    (cf 3 (by simp)).trans h3, (cf 12 (by simp)).trans h12, .inr (.inl ⟨hrip8, g08⟩)⟩ Hpc Hfr Hos Hfb Hst
end

end SafeJIT.X86.Sep
