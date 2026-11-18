import SafeJITX86.Jit.XJcIterOpUnDblU4

/-! # `xji_case`, unary operators with double feedback, `TONUM`: `tag_of(j, RAX)` and
`emit(j, 0, 0, 0x81, 7, 0, 11, 0)` (`0x40d15e`) -/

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
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xrealloc_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.tag_of_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40d15e` (after `load_stack`, `rsp = S - 16`): `tag_of(j, RAX)`, `emit(j, 0, 0, 0x81, 7, 0, 11, 0)`,
then `put32` and `deopt_if`. -/
theorem xjo15_tB {E : CoPset} {Φ : Byte → IP} {fr g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {pc op : Nat} {v : BitVec 32} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40d15e#64) (h4 : (g .GPR)[4]! = S - 16#64) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize op)) (hnx : pc + opSize op < 2 ^ 32)
    (hl : s.buf.length + 200 < 2 ^ 29) (hn : s.guards.length < 64) :
    ⊢ xjoGoal8 E Φ fr g os pm S p pmp fi fb pc op v s
      (0, (Jit.jexec (Jit.deoptIf (some 7)) (xjcIn fi fb)
        { (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) (xjcIn fi fb) (Jit.jexec (Jit.tagOf 0) (xjcIn fi fb) s).2).2 with
          buf := (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) (xjcIn fi fb)
            (Jit.jexec (Jit.tagOf 0) (xjcIn fi fb) s).2).2.buf ++ [0xf9#8, 0xff#8, 0#8, 0#8] }).2) := by
  unfold xjoGoal8
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave #Hc := (rtCtx_text.trans xjo15_tn_code) $$ HR
  ihave ⟨Hp, H8, Hs, Kfr⟩ := xjo14_fr8_open 40 (by decide) $$ Hfr
  rw [show BitVec.ofNat 64 (8 * 40) = 320#64 from rfl]
  ihave ⟨Hs37, Hs3⟩ := (slots_split (a := S - 320#64) (b := S - 24#64) 37 3 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs1, Hs2⟩ := (slots_split (a := S - 24#64) (b := S - 16#64) 1 2 (by bv_omega)).1 $$ Hs3
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ Hs1
  generalize hG : g .GPR = G0 at *
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hF : f .GPR = F0 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d16a#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, h4])
  all_goals try (rw [show S - 16#64 - 8 = S - 24#64 by bv_omega])
  all_goals try (subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 16#64 - 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, e1, vector_set!_getElem!_ne, h4]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : xpK G0 f := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo15_tag (E := E) (Φ := Φ) (V := G0) (os := os) (pm := pm) (a := S - 320#64) (n := 37)
    (s := S - 16#64) (ra := ra1) (j := S + 0x60#64) (pmp := pmp) (i := xjcIn fi fb) (st := s) (r := 0)
    hcfg hrip h4c hk1 (by bv_omega) (by omega) (by omega) (by bv_omega) (by bv_omega) h7c h6c (by decide)
    (by omega)
  rw [show S - 16#64 - 8 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs37 H0 Hos Hst
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ Hs38 Hos Hst
  subst hra1
  clear M hcfg hrip hk1 h4c h7c h6c e1
  ihave Hs := (slots_split (a := S - 320#64) (b := S - 16#64) 38 2 (by bv_omega)).2 $$ [Hs38 Hs2]
  · iframe
  have L := xjo5_lay (S := S) 40 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz0⟩ := L $$ Hs
  rw [show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega]
  have q4 : (f2 .GPR)[4]! = S - 16#64 := h42
  generalize hG3 : f2 .GPR = G3 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [q4, show S - 16#64 - 8 = S - 24#64 by bv_omega]; mside)
  have hsp : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, q4]; bv_omega
  have e1 := hgpr
  generalize hG4 : f .GPR = G4 at *
  xstep Hc
  xstep Hc
  have e2 := hgpr
  have hsp' : (f .GPR)[4]! - 8 = S - 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  generalize hG5 : f .GPR = G5 at *
  xstep Hc with Hb writes (bytesOf 8 (0xb#64))
  all_goals try (rw [hsp']; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp3 : (f .GPR)[4]! = S - 32#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp']
  generalize hF2 : f .GPR = F2 at *
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d18d#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp3, show S - 32#64 - 8 = S - 40#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp3]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp']; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x81 := by
    rw [hgpr, eF, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eF, e2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have hk := hk2 i hi
    rw [hG3] at hk
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, e2, e1, ← hk]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have ht1 := xp_emitB_len 0 1 137 0 false Jit.T0 0
  have ht2 := xp_emitB_len 0 1 193 Jit.SH_SHR false Jit.T0 0
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := (Jit.jexec (Jit.tagOf 0) (xjcIn fi fb) s).2)
    (ra := ra2) (va := 0xb#64) (vd := 0#64) (rm := 11) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [Jit.jexec_tagOf]; simp [Jit.tagOfB]; omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega,
    show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ Hs31 Hos Hst
  subst hra2
  have U := xjo5_unlay (S := S) 40 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz0]
  · iframe
  ihave Hfr := Kfr $$ Hp H8 Hs
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have hb : ((Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) (xjcIn fi fb)
      (Jit.jexec (Jit.tagOf 0) (xjcIn fi fb) s).2).2).buf =
      s.buf ++ Jit.tagOfB 0 ++ Jit.emitB 0 0 0x81 7 false 11 0 := by
    rw [Jit.jexec_emit, Jit.jexec_tagOf]
  have hel := xp_emitB_len 0 0 0x81 7 false 11 0
  have hep : 0 < (Jit.emitB 0 0 0x81 7 false 11 0).length := by decide
  have T := xjo15_tC (E := E) (Φ := Φ) (fr := fr) (os := os) (pm := pm) (pmp := pmp) (fb := fb) (op := op)
    (S := S) (p := p) (pc := pc) (fi := fi) (v := v)
    (s := (Jit.jexec (Jit.emit 0 0 0x81 7 false 11 0) (xjcIn fi fb) (Jit.jexec (Jit.tagOf 0) (xjcIn fi fb) s).2).2)
    hS hsl hcfg3 hrip3 (by rw [h43]; bv_omega)
    (by rw [hk3' 14 (by decide), h14]) (by rw [hk3' 13 (by decide), h13]) (by rw [hk3' 3 (by decide), h3])
    (by rw [hk3' 12 (by decide), h12]) hnx
    (by rw [hb]; simp; omega) (by rw [hb]; simp [Jit.tagOfB]; omega)
    (by rw [Jit.jexec_emit, Jit.jexec_tagOf]; exact hn)
  unfold xjoGoal8 at T
  iapply T $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end

end SafeJIT.X86.Sep
