import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjSA2

/-! # `xji_case` for `SET_PROP`: `loadStack RDX (d - 1)` and `gen_ic_check` (`0x40b9bb`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoSa3Code : List Byte :=
  [0x48, 0x8b, 0x44, 0x24, 0x70, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x02, 0x00, 0x00,
   0x00, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x44, 0x03, 0x78,
   0x14, 0x44, 0x89, 0xf8, 0xc1, 0xe0, 0x03, 0x50, 0x6a, 0x03, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00,
   0x00, 0x00, 0xe8, 0xce, 0xce, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x20, 0x48, 0x8d, 0x6c, 0x24, 0x50,
   0x48, 0x8d, 0x7c, 0x24, 0x60, 0x48, 0x89, 0xee, 0xe8, 0x48, 0xdf, 0xff, 0xff]

theorem xjo10_sa3_code : textCode ⊢ codeAt 0x40b9bb#64 xjoSa3Code := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_gen_ic_check_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40b9bb` → `0x40ba08`: `loadStack RDX (d - 1); gen_ic_check(j, miss)`. -/
theorem xjo10_spA3 {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {s : Jit.JS} {d : Nat} {w0 w1 w2 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40b9bb#64) (h4 : (f .GPR)[4]! = S - 16#64)
    (h15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 1))
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hd1 : 1 ≤ d) (hd2 : d < 2 ^ 16)
    (hnl : fi.fc.nlocals ≤ 65535) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ □ codeAt 0x40b9bb#64 xjoSa3Code -∗
      bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S - 360#64) 45 -∗ xjOs os -∗
      xjSt (S + 0x60#64) pmp s -∗
      ptsN (S + 0x50#64) (.own 1) rwPerm 4 w0 -∗ ptsN (S + 0x54#64) (.own 1) rwPerm 4 w1 -∗
      ptsN (S + 0x58#64) (.own 1) rwPerm 4 w2 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40ba08#64 ∧ (f' .GPR)[4]! = S ∧
          (f' .GPR)[5]! = S + 0x50#64 ∧ (f' .GPR)[0]!.setWidth 32 = 3#32 ∧
          (∀ i ∈ [3, 12, 13, 14], (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S - 360#64) 45 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp (Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) (xjcIn fi fb)
          { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 2 true 3
            ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) }).2 -∗
        ptsN (S + 0x50#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ((Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI)
          (xjcIn fi fb) { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 2 true 3
            ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) }).1.getD 0 0)) -∗
        ptsN (S + 0x54#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ((Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI)
          (xjcIn fi fb) { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 2 true 3
            ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) }).1.getD 1 0)) -∗
        ptsN (S + 0x58#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 ((Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI)
          (xjcIn fi fb) { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 2 true 3
            ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) }).1.getD 2 0)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn #Hc Hp Hs Hos Hst Hm0 Hm1 Hm2 K
  ihave #Hnl := xjo5_nlocals $$ Hfn
  have L := xjo5_lay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG0 : f .GPR = G0 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4, show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  have eP := hgpr
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have q1' : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have e6 := hgpr
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try rw [q1']
  all_goals try pside
  have hax : gpr32 f 15 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, e6, h15]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  have hax0 : (f .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_self, hax]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hax0]
    exact xjo5_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); rw [show S - 16#64 - 8 = S - 40#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 40#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40b9f2#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 2 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ [3, 12, 13, 14], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)).setWidth 32 =
      BitVec.ofInt 32 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8) := by
    rw [show (((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8 = (((fi.fc.nlocals + (d - 1)) * 8 : Nat) : Int) by
      simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega]
    apply BitVec.eq_of_toNat_eq; simp; omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb)
    (s := s) (ra := ra2) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)) (rm := 3)
    (disp := (((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) hvd (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega)
    (by simp only [show (xjcIn fi fb).fc = fi.fc from rfl]; omega) (by omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra2
  have hk5 : ∀ i ∈ [3, 12, 13, 14], (f4 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hk4' i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl <;> simp [calleeSaved]), hk1 i hi]
  have h4' : (f4 .GPR)[4]! = S - 32#64 := by rw [h44]; bv_omega
  clear hk4' hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h44 M hsp hrax hax hax0 q1' eP e6
  have es : (Jit.jexec (Jit.emit 0 1 0x8b 2 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8))
      (xjcIn fi fb) s).2 = { s with buf := (s.buf ++
        Jit.emitB 0 1 0x8b 2 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) } := by
    rw [Jit.jexec_emit]
  rw [es]
  have hb1 := xp_emitB_len 0 1 0x8b 2 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)
  have U := xjo5_unlay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L3 := xjo10_layc (S := S) 45 1 42 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L3
  ihave ⟨Hs0, Hs42, ⟨%wa, Ha⟩, Hz⟩ := L3 $$ Hs
  ihave ⟨Hbuf, Hstc⟩ := xjo10_xjB $$ Hst
  generalize hG6 : f4 .GPR = G6 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have h7q : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have h6q : (f .GPR)[6]! = S + 0x50#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have h5q : (f .GPR)[5]! = S + 0x50#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have hk9 : ∀ i ∈ [3, 12, 13, 14], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk5 i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF7 : f .GPR = F7 at *
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40ba08#64 := ⟨_, rfl⟩
  have hs8 : F7[4]! - 8 = S - 8#64 := by rw [hsp]; bv_omega
  xstep Hc with Ha writes (bytesOf 8 ra4)
  all_goals try (rw [hs8])
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have M := xh_gen_ic_check_spec (E := E) (Φ := Φ) (ra := ra4) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (m := S + 0x50#64) (w0 := w0) (w1 := w1) (w2 := w2) (i := xjcIn fi fb)
    (s := { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 2 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) })
    hcfg hrip rfl
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7q])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6q])
    (by simp only [List.length_append]; omega)
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  rw [h4c, show S - 8#64 - 336 = S - 344#64 by bv_omega, show S + 0x50#64 + 4#64 = S + 0x54#64 by bv_omega,
    show S + 0x50#64 + 8#64 = S + 0x58#64 by bv_omega] at M
  have hk10 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F7[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply M $$ HR HΦ Hs42 Hos Hbuf Hm0 Hm1 Hm2 Ha
  iintro %f8 %⟨hcfg8, hrip8, h48, hk8'⟩ ⟨%h0, Hs42, Hos, Hbuf, Hm0, Hm1, Hm2⟩ Ha
  subst hra4
  have hk11 : ∀ i ∈ [3, 5, 12, 13, 14], (f8 .GPR)[i]! = F7[i]! := by
    intro i hi
    have hi' : i ∈ calleeSaved := by
      simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved]
    rw [hk8' i hi', hk10 i hi']
  ihave Ha := xji_slot $$ Ha
  ihave Hs43 := (slots_split (a := S - 344#64) (b := S - 8#64) 42 1 (by bv_omega)).2 $$ [Hs42 Ha]
  · iframe
  have U3 := xjo10_unlayc (S := S) 45 1 42 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U3
  ihave Hs := U3 $$ [Hs0 Hs43 Hz]
  · iframe
  ihave Hst := Hstc $$ %_ Hbuf
  have hst : ∀ s' : Jit.JS, (Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) (xjcIn fi fb) s').2 =
      { s' with buf := (Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) (xjcIn fi fb) s').2.buf } := by
    intro s'; rw [xic_model]
  rw [hst]
  iapply K $$ %f8 %⟨hcfg8, hrip8, by rw [h48]; bv_omega, by rw [hk11 5 (by simp), h5q], h0,
    fun i hi => (hk11 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega)).trans
      (hk9 i hi)⟩ Hp Hs Hos Hst Hm0 Hm1 Hm2
end

end SafeJIT.X86.Sep
