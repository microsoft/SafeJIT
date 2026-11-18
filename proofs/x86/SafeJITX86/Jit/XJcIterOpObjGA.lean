import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjM
import SafeJITX86.Jit.XJcIterOpObjB
import SafeJITX86.Jit.XJcIterOpGlob
import SafeJITX86.Jit.XhIcCheck
import SafeJITX86.Jit.Intf.XGen
import SafeJITX86.Jit.XJcIterStub2

/-! # `xji_case` for `GET_PROP` (`0x40d2b7`): `loadStack`, `LI` and `gen_ic_check` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem xjo10_gpA_model (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    jexec (xo10GpA pc d) i s = jexec (genIcCheck RDI RSI) i
      { s with buf := (s.buf ++ emitB 0 1 0x8b 7 true 3 (((i.fc.nlocals : Int) + (d - 1)) * 8) ++
        liB 6 (icAddr i pc)) } := by
  simp only [xo10GpA, loadStack, LOAD, stackOff, jexec_bind, jexec_emit, jexec_LI, RDI, RSI, R_SLOTS, RBX]
  rfl

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoGpACode : List Byte :=
  [0x44, 0x01, 0xf8, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x31, 0xf6,
   0xc1, 0xe0, 0x03, 0x41, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x50, 0x6a,
   0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0x48, 0x8d, 0x6c, 0x24, 0x60, 0xe8, 0xd9, 0xb5, 0xff, 0xff,
   0x48, 0x8b, 0x44, 0x24, 0x70, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xbe, 0x06, 0x00, 0x00, 0x00, 0x48,
   0x8b, 0x50, 0x20, 0x48, 0x8b, 0x40, 0x78, 0x42, 0x0f, 0xb7, 0x54, 0x2a, 0x01, 0x48, 0x8d, 0x14,
   0x52, 0x48, 0x8d, 0x14, 0xd0, 0xe8, 0xbf, 0xba, 0xff, 0xff, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0x48,
   0x89, 0xee, 0xe8, 0x32, 0xc6, 0xff, 0xff]

theorem xjo10_gpA_code : textCode ⊢ codeAt 0x40d2b7#64 xjoGpACode := textCode_code (by decide +kernel)

theorem xjo10_ics (x : Addr) (u : Nat) (hu : u < 2 ^ 16) :
    x + (BitVec.setWidth 64 (BitVec.ofNat 16 u) + BitVec.setWidth 64 (BitVec.ofNat 16 u) <<< 1#2) <<< 3#2 =
      BitVec.ofInt 64 (x + BitVec.ofNat 64 (Jit.IC_SIZE * u)).toInt := by
  rw [BitVec.ofInt_toInt]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Jit.IC_SIZE, Nat.shiftLeft_eq]
  have : u % 65536 = u := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega : 24 * u < 18446744073709551616),
    Nat.mod_eq_of_lt (by omega : u * 8 + u * 16 < 18446744073709551616)]
  omega

theorem xjo10_xjB {j pmp : Addr} {s : Jit.JS} :
    xjSt j pmp s ⊢ xjBuf j s.buf ∗ (∀ bs, xjBuf j bs -∗ xjSt j pmp { s with buf := bs }) := by
  unfold xjSt
  iintro ⟨%h, H1, H2, H3, H4, H5, HT, H6⟩
  iframe H1
  iintro %bs H1
  iframe
  ipureintro; exact h

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_gen_ic_check_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40d2b7` → `0x40d31e`: `loadStack RDI (d - 1); LI RSI ic; gen_ic_check(j, miss)`. -/
theorem xjo10_gpA {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {s : Jit.JS} {pc d : Nat} {w0 w1 w2 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d2b7#64) (h4 : (f .GPR)[4]! = S)
    (h0 : (f .GPR)[0]! = BitVec.ofNat 64 fi.fc.nlocals) (h15 : (f .GPR)[15]! = BitVec.ofNat 64 (d - 1))
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 pc)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hd1 : 1 ≤ d) (hd2 : d < 2 ^ 16)
    (hnl : fi.fc.nlocals ≤ 65535) (hpc : pc + 2 < fi.fc.len) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ □ codeAt 0x40d2b7#64 xjoGpACode -∗
      bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S - 360#64) 45 -∗ xjOs os -∗
      xjSt (S + 0x60#64) pmp s -∗
      ptsN (S + 0x50#64) (.own 1) rwPerm 4 w0 -∗ ptsN (S + 0x54#64) (.own 1) rwPerm 4 w1 -∗
      ptsN (S + 0x58#64) (.own 1) rwPerm 4 w2 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40d31e#64 ∧ (f' .GPR)[4]! = S - 16#64 ∧
          (f' .GPR)[5]! = S + 0x50#64 ∧ (f' .GPR)[0]!.setWidth 32 = 3#32 ∧
          (∀ i ∈ [3, 12, 13, 14, 15], (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S - 360#64) 45 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp (Jit.jexec (Jit.xo10GpA pc d) (xjcIn fi fb) s).2 -∗
        ptsN (S + 0x50#64) (.own 1) rwPerm 4
          (BitVec.ofNat 32 ((Jit.jexec (Jit.xo10GpA pc d) (xjcIn fi fb) s).1.getD 0 0)) -∗
        ptsN (S + 0x54#64) (.own 1) rwPerm 4
          (BitVec.ofNat 32 ((Jit.jexec (Jit.xo10GpA pc d) (xjcIn fi fb) s).1.getD 1 0)) -∗
        ptsN (S + 0x58#64) (.own 1) rwPerm 4
          (BitVec.ofNat 32 ((Jit.jexec (Jit.xo10GpA pc d) (xjcIn fi fb) s).1.getD 2 0)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn #Hc Hp Hs Hos Hst Hm0 Hm1 Hm2 K
  rw [Jit.xjo10_gpA_model]
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  have gk : ∀ i ∈ [3, 12, 13, 14, 15], ∀ g : Regs, (∀ i ∈ calleeSaved, (g .GPR)[i]! = (f .GPR)[i]!) →
      (g .GPR)[i]! = (f .GPR)[i]! := fun i hi g h => h i (by
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide)
  generalize hG0 : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hax : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 1)) := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, gpr32, hG0, h0, h15]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  xstep Hc
  xstep Hc
  have hrax : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hax]
    exact xjo5_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 1)) * 8)))
  all_goals try (rw [hsp]; (try rw [hrax]); rw [show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d2e7#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h5c : (f .GPR)[5]! = S + 0x50#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 7 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ [3, 12, 13, 14, 15], (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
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
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra2
  have hk5 : ∀ i ∈ [3, 12, 13, 14, 15], (f4 .GPR)[i]! = G0[i]! := by
    intro i hi
    rw [hk4' i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved]), hk1 i hi]
  have h5' : (f4 .GPR)[5]! = S + 0x50#64 := by rw [hk4' 5 (by simp [calleeSaved]), h5c]
  have h4' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  clear hk4' hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h44 M h5c hsp hrax hax
  have es : (Jit.jexec (Jit.emit 0 1 0x8b 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8))
      (xjcIn fi fb) s).2 = { s with buf := (s.buf ++
        Jit.emitB 0 1 0x8b 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)) } := by
    rw [Jit.jexec_emit]
  rw [es]
  have hb1 := xp_emitB_len 0 1 0x8b 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8)
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo10_layc (S := S) 45 3 38 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs38, ⟨%wa, Ha⟩, Hz⟩ := L2 $$ Hs
  ihave ⟨Hbuf, Hstc⟩ := xjo10_xjB $$ Hst
  ihave #Hcp := xjo10_codeP $$ Hfn
  ihave #Hic := xjo10_icsP $$ Hfn
  ihave #Hu := xjo5_code_u16 (i := pc + 1) (by omega) $$ Hfn
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4', show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  have eP := hgpr
  xstep Hc
  xstep Hc
  xstep Hc with Hcp (v := fi.codeP)
  all_goals try (rw [hgpr, eP]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  xstep Hc with Hic (v := fi.icsP)
  all_goals try (rw [hgpr, eP]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self])
  all_goals try pside
  have eQ := hgpr
  have h13' : G4[13]! = BitVec.ofNat 64 pc := by rw [hk5 13 (by simp), h13]
  have hcp1 : fi.codeP + BitVec.ofNat 64 pc + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13'])
  all_goals try rw [h13']
  all_goals try rw [hcp1]
  all_goals try pside
  have hu16 := Jit.xjo5_u16_lt fi.fc (pc + 1)
  xstep Hc
  xstep Hc
  have hrdx : (f .GPR)[2]! = BitVec.ofInt 64 (Jit.icAddr (xjcIn fi fb) pc) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo10_ics _ _ hu16
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']
  have h7q : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have h6q : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 6 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk6 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G4[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear eP eQ hgpr
  generalize hF5 : f .GPR = F5 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40d311#64 := ⟨_, rfl⟩
  have hs8 : F5[4]! - 8 = S - 24#64 := by rw [hsp]; bv_omega
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [hs8])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have hv := BitVec.toInt_lt (x := (xjcIn fi fb).ics + BitVec.ofNat 64 (Jit.IC_SIZE * (xjcIn fi fb).fc.u16 (pc + 1)))
  have hv' := BitVec.le_toInt (x := (xjcIn fi fb).ics + BitVec.ofNat 64 (Jit.IC_SIZE * (xjcIn fi fb).fc.u16 (pc + 1)))
  have M := li_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64)
    (bs := s.buf ++ Jit.emitB 0 1 0x8b 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8))
    (d := 6) (v := Jit.icAddr (xjcIn fi fb) pc) hcfg hrip rfl
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7q])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6q])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hrdx])
    (by decide) (by simp only [Jit.icAddr]; omega) (by simp only [Jit.icAddr]; omega)
    (by simp only [List.length_append]; omega)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  rw [h4c, show S - 24#64 - 304 = S - 328#64 by bv_omega] at M
  have hk7 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = F5[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply M $$ HR HΦ Hs38 Hos Hbuf Ha
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6'⟩ ⟨Hs38, Hos, Hbuf⟩ Ha
  subst hra3
  have hk8 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f6 .GPR)[i]! = G4[i]! := by
    intro i hi
    rw [hk6' i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved]),
      hk7 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved]), hk6 i hi]
  have h4'' : (f6 .GPR)[4]! = S - 16#64 := by rw [h46]; bv_omega
  clear hk6' hk7 hk6 h4c hcfg hrip h46 M h6q h7q hrdx hsp hs8
  ihave Ha := xji_slot $$ Ha
  ihave Hs39 := (slots_split (a := S - 328#64) (b := S - 24#64) 38 1 (by bv_omega)).2 $$ [Hs38 Ha]
  · iframe
  have U2 := xjo10_unlayc (S := S) 45 3 38 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U2
  ihave Hs := U2 $$ [Hs0 Hs39 Hz]
  · iframe
  have L3 := xjo10_layc (S := S) 45 3 42 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L3
  ihave ⟨Hs0, Hs42, ⟨%wa, Ha⟩, Hz⟩ := L3 $$ Hs
  generalize hG6 : f6 .GPR = G6 at *
  xstep Hc
  xstep Hc
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']
  have h7q : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']; bv_omega
  have h6q : (f .GPR)[6]! = S + 0x50#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    rw [hk8 5 (by simp), h5']
  have hk9 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f .GPR)[i]! = G4[i]! := by
    intro i hi
    have := hk8 i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF7 : f .GPR = F7 at *
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40d31e#64 := ⟨_, rfl⟩
  have hs8 : F7[4]! - 8 = S - 24#64 := by rw [hsp]; bv_omega
  xstep Hc with Ha writes (bytesOf 8 ra4)
  all_goals try (rw [hs8])
  all_goals try (subst hra4; mside)
  rw [bytesOf_qword ra4]
  have hb2 := xji_liB_len 6 (Jit.icAddr (xjcIn fi fb) pc)
  have M := xh_gen_ic_check_spec (E := E) (Φ := Φ) (ra := ra4) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (m := S + 0x50#64) (w0 := w0) (w1 := w1) (w2 := w2) (i := xjcIn fi fb)
    (s := { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8) ++
        Jit.liB 6 (Jit.icAddr (xjcIn fi fb) pc)) }) hcfg hrip rfl
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7q])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6q])
    (by simp only [List.length_append]; omega)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  rw [h4c, show S - 24#64 - 336 = S - 360#64 by bv_omega, show S + 0x50#64 + 4#64 = S + 0x54#64 by bv_omega,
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
  have hk11 : ∀ i ∈ [3, 5, 12, 13, 14, 15], (f8 .GPR)[i]! = G4[i]! := by
    intro i hi
    rw [hk8' i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved]),
      hk10 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [calleeSaved]), hk9 i hi]
  ihave Ha := xji_slot $$ Ha
  ihave Hs43 := (slots_split (a := S - 360#64) (b := S - 24#64) 42 1 (by bv_omega)).2 $$ [Hs42 Ha]
  · iframe
  have U3 := xjo10_unlayc (S := S) 45 3 42 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U3
  ihave Hs := U3 $$ [Hs0 Hs43 Hz]
  · iframe
  ihave Hst := Hstc $$ %_ Hbuf
  have hst : (Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) (xjcIn fi fb)
      { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8) ++
        Jit.liB 6 (Jit.icAddr (xjcIn fi fb) pc)) }).2 =
      { s with buf := (Jit.jexec (Jit.genIcCheck Jit.RDI Jit.RSI) (xjcIn fi fb)
      { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 7 true 3 ((((xjcIn fi fb).fc.nlocals : Int) + ((d : Int) - 1)) * 8) ++
        Jit.liB 6 (Jit.icAddr (xjcIn fi fb) pc)) }).2.buf } := by
    rw [xic_model]
  rw [hst]
  iapply K $$ %f8 %⟨hcfg8, hrip8, by rw [h48]; bv_omega, by rw [hk11 5 (by simp), h5'], h0,
    fun i hi => (hk11 i (by simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi ⊢; omega)).trans
      (hk5 i hi)⟩ Hp Hs Hos Hst Hm0 Hm1 Hm2
end

end SafeJIT.X86.Sep
