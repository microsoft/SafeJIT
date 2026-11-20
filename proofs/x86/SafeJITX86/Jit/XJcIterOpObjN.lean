import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjD
import SafeJITX86.Jit.XJcIterModel
import SafeJITX86.Jit.XJcIterOpGlob
import SafeJITX86.Jit.XJcIterOpObjNT

/-! # `xji_case` for `NEW_OBJECT` (`0x410a98`) -/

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
  [SafeJIT.Holds SafeJIT.X86.Sep.call_m_spec.Stmt]

set_option maxHeartbeats 16000000 in
theorem xjo10_newobj {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hn : pc < fi.fc.len) (hop : fi.fc.byte pc = 42) (hd : fi.fc.depthAt pc = (d : Int))
    (hbuf : (Jit.jexec (Jit.genInsn pc 42 d) (xjcIn fi fb)
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)).2.buf.length < 2 ^ 27)
    (hg : XJiC g S p pmp fi.codeP pc 42 d) :
    ⊢ xjoGoal E Φ fr g os pm S p pmp fi fb pc 42
      (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)
      (Jit.jexec (Jit.genInsn pc 42 d) (xjcIn fi fb)
        (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2)) := by
  have hbl := Jit.xjo5_len_le pc 42 d (xjcIn fi fb) n
  have htl := Jit.xji_TL_preInsn pc (xjcIn fi fb) _ (Jit.xji_traj_TL (xjcIn fi fb) n)
  rw [Jit.xjo10_genInsn _ _ _ _ _ (by decide) (by decide), Jit.xjo10_gen42 _ _ _ _ hop] at hbuf hbl ⊢
  generalize Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2 = s at *
  simp only [List.length_append] at hbuf hbl
  obtain ⟨htl1, -⟩ := htl
  obtain ⟨hcfg, hrip, h4, h14, h13, h3, h12, h5, h0, h1, h6, h10, h15, -⟩ := hg
  replace hrip : g .RIP = 0x40ee1d#64 := hrip
  unfold xjoGoal
  simp only [Int.toNat_natCast]
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %⟨hwf, -⟩ := xjo5_fnro $$ Hfn
  ihave #Hc := (rtCtx_text.trans xjo10_no_code) $$ HR
  have hi := (hwf.2.2.2.2.2 pc (by omega))
  rw [hd] at hi
  obtain ⟨-, -, -, -, hdm, -⟩ := hi
  simp only [Int.toNat_natCast, FnCode.effect, hop] at hdm
  simp [Sep.Op.CONST, Sep.Op.GET_LOCAL, Sep.Op.GET_GLOBAL, Sep.Op.POP, Sep.Op.SET_LOCAL,
    Sep.Op.SET_GLOBAL, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.RETURN, Sep.Op.DUP, Sep.Op.DUP2,
    Sep.Op.ADD, Sep.Op.SNE, Sep.Op.JMP, Sep.Op.CALL, Sep.Op.NEW_ARRAY, Sep.Op.GET_ELEM,
    Sep.Op.SET_ELEM] at hdm
  have hmx : fi.fc.maxStack ≤ 30001 := hwf.2.2.2.1
  have hnl : fi.fc.nlocals ≤ 65535 := hwf.2.2.1
  have hsd : d < s.stype.length := by rw [htl1]; exact (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
  ihave #Hnl := xjo5_nlocals $$ Hfn
  ihave ⟨Hp, Hsp, Hs, Hfr⟩ := xjo10_fr_open 33 (by decide) $$ Hfr
  ihave ⟨H8, Hsp⟩ := (slots_split (a := S + 8#64) (b := S + 16#64) 1 10 (by bv_omega)).1 $$ Hsp
  ihave ⟨H16, Hsp⟩ := (slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)).1 $$ Hsp
  ihave ⟨%w16, H16⟩ := xjo5_cell $$ H16
  iapply xjo10_disp (op := 42) (d := d) (w0 := w16) hcfg hrip h4 h13 h5 hn hop (by decide) (by decide)
    (fun h => absurd rfl h) (by omega) $$ HR Hfn Hp H16
  iintro %g1 %w %⟨hcfg1, hrip1, hk1, h42, -⟩ Hp H16
  obtain ⟨h0', rfl⟩ := h42 rfl
  simp only [↓reduceIte] at hrip1
  have g4 : (g1 .GPR)[4]! = S := by rw [hk1 4 (by decide), h4]
  have g5 : (g1 .GPR)[5]! = BitVec.ofNat 64 d := by rw [hk1 5 (by decide), h5]
  have g0 : (g1 .GPR)[0]! = BitVec.ofNat 64 d := by rw [h0', h0]
  have gk : ∀ i ∈ [3, 12, 13, 14], (g1 .GPR)[i]! = (g .GPR)[i]! := fun i hi =>
    hk1 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl <;> decide)
  clear hcfg hrip hk1 h0'
  ihave ⟨H8a, H8b⟩ := xjn_half $$ H8
  ihave ⟨%w8, H8a⟩ := xjn_any4 $$ H8a
  rw [ptsN_eq_bytes 4 (S + 8#64)]
  have L := xjo10_layc (S := S) 33 1 24 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs24, ⟨%wa, Ha⟩, Hz⟩ := L $$ Hs
  ihave ⟨Hb, Hst⟩ := xjo5_st_buf $$ Hst
  generalize hG1 : g1 .GPR = G1 at *
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g4]
  have hax : (f .GPR)[0]! = BitVec.ofNat 64 d := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, g0]
  have hax32 : gpr32 f 0 = BitVec.ofNat 32 d := by
    simp only [gpr32, hax]; apply BitVec.eq_of_toNat_eq; simp
  generalize hF : f .GPR = F1 at *
  xstep Hc with H8a writes (bytesOf 4 (BitVec.ofNat 32 d))
  all_goals try (rw [hsp]; (try rw [hax32]))
  all_goals try pside
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by rw [hgpr, hsp]; rfl
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, g4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G1[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear eF
  generalize hF2 : f .GPR = F2 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x410aab#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have M := call_m_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (bs := s.buf) (off := 64) hcfg hrip rfl
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7c])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6c])
    (by decide) (by decide) (by omega)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  rw [h4c, show S - 8#64 - 192 = S - 200#64 by bv_omega] at M
  have hk2 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G1[i]! := by
    intro i hi
    have := hk1 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply M $$ HR HΦ Hs24 Hos Hb Ha
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs24, Hos, Hb⟩ Ha
  subst hra1
  ihave Ha := xji_slot $$ Ha
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G1[i]! := fun i hi => (hk3 i hi).trans (hk2 i hi)
  have h4' : (f3 .GPR)[4]! = S := by rw [h43]; bv_omega
  clear hk3 hk2 hk1 h7c h6c h4c hs8 hcfg hrip h43 M
  ihave Hs := (slots_split (a := S - 200#64) (b := S - 8#64) 24 1 (by bv_omega)).2 $$ [Hs24 Ha]
  · iframe
  have U := xjo10_unlayc (S := S) 33 1 24 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs Hz]
  · iframe
  ihave Hst := Hst $$ %_ Hb
  have L := xjo5_lay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG3 : f3 .GPR = G3 at *
  xstep Hc with Hp (v := p)
  all_goals try rw [h4']
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have g5' : gpr32 f 5 = BitVec.ofNat 32 d := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk3' 5 (by simp [calleeSaved]), g5]; apply BitVec.eq_of_toNat_eq; simp
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have hbp : gpr32 f 5 = BitVec.ofNat 32 (fi.fc.nlocals + d) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, g5']
    apply BitVec.eq_of_toNat_eq; simp; omega
  xstep Hc
  have hdx : gpr32 f 2 = BitVec.ofNat 32 (fi.fc.nlocals + d) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hbp]
    apply BitVec.eq_of_toNat_eq; simp
  xstep Hc
  have hrdx : (f .GPR)[2]! = BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hdx]
    exact xjo5_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8)))
  all_goals try (rw [hsp]; (try rw [hrdx]); rw [show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x410ada#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk4 : ∀ i ∈ [3, 12, 13, 14], (f .GPR)[i]! = G3[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8)).setWidth 32 =
      BitVec.ofInt 32 ((((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8) := by
    rw [show (((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8 = (((fi.fc.nlocals + d) * 8 : Nat) : Int) by
      simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := { s with buf := s.buf ++ Jit.callMB Jit.R_HELPERS 64 })
    (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + d) * 8)) (rm := 3)
    (disp := (((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega) (by simp only [List.length_append]; omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra2
  have hk5 : ∀ i ∈ [3, 12, 13, 14], (f4 .GPR)[i]! = (g .GPR)[i]! := by
    intro i hi
    rw [hk4' i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [calleeSaved]), hk4 i hi,
      hk3' i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [calleeSaved])]
    exact gk i hi
  have h4'' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  clear hk4' hk4 hk3' h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h44 M
  have es : (Jit.jexec (Jit.emit 0 1 137 0 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8)) (xjcIn fi fb)
      { s with buf := s.buf ++ Jit.callMB Jit.R_HELPERS 64 }).2 =
      { s with buf := (s.buf ++ Jit.callMB Jit.R_HELPERS 64 ++
        Jit.emitB 0 1 137 0 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8)) } := by
    rw [Jit.jexec_emit]
  rw [es]
  generalize hs2 : ({ s with buf := (s.buf ++ Jit.callMB Jit.R_HELPERS 64 ++
        Jit.emitB 0 1 137 0 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + (d : Int)) * 8)) } : Jit.JS) = s2
  have hsd2 : d < s2.stype.length := by rw [← hs2]; exact hsd
  iapply xjo10_no_tail (s2 := s2) hcfg4 hrip4 h4'' (by omega) hsd2 $$ Hc H8a Hst Hs31
  iintro %f5 %⟨hcfg5, hrip5, q4, hcs, g0⟩ H8a Hst Hs31
  ihave H8a := xjn_ab4 $$ H8a
  ihave H8 := xjn_unhalf $$ H8a H8b
  ihave H16 := xjo5_uncell $$ H16
  ihave Hsp := (slots_split (a := S + 16#64) (b := S + 24#64) 1 9 (by bv_omega)).2 $$ [H16 Hsp]
  · iframe
  ihave Hsp := (slots_split (a := S + 8#64) (b := S + 16#64) 1 10 (by bv_omega)).2 $$ [H8 Hsp]
  · iframe
  have U := xjo5_unlay (S := S) 33 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  ihave Hfr := Hfr $$ Hp Hsp Hs
  subst hs2
  simp only [Nat.add_zero, show (xjcIn fi fb).fc = fi.fc from rfl]
  iapply K $$ %f5 %⟨hcfg5, q4, (hcs 14 (by simp)).trans ((hk5 14 (by simp)).trans h14),
    (hcs 13 (by simp)).trans ((hk5 13 (by simp)).trans h13), (hcs 3 (by simp)).trans ((hk5 3 (by simp)).trans h3),
    (hcs 12 (by simp)).trans ((hk5 12 (by simp)).trans h12), .inr (.inl ⟨hrip5, g0⟩)⟩ Hpc Hfr Hos Hfb Hst
end

end SafeJIT.X86.Sep
