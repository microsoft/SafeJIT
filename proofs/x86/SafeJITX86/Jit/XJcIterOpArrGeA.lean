import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpArrGeT
import SafeJITX86.Jit.XJcIterOpArrGeM

/-! # `xji_case` for `GET_ELEM`: the array path (`0x40cec6`)

`guard_array(j, RDI, d - 2)`, `guard_int(j, RSI, d - 1)`, `elem_addr(j)`, the `LOAD` of the element
and the `STORE` of the result (then the tail `xjo12_ta`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjo12GeACode : List Byte :=
  [0x48, 0x8d, 0x7c, 0x24, 0x60, 0x44, 0x89, 0xfe, 0xe8, 0x8d, 0xcd, 0xff, 0xff, 0x48, 0x8d, 0x7c,
   0x24, 0x60, 0x89, 0xea, 0xbe, 0x06, 0x00, 0x00, 0x00, 0xe8, 0x6c, 0xc6, 0xff, 0xff, 0x48, 0x8d,
   0x7c, 0x24, 0x60, 0xe8, 0xc2, 0xc7, 0xff, 0xff, 0x6a, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00,
   0x45, 0x31, 0xc0, 0x6a, 0x0b, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x31,
   0xf6, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0xaf, 0xb9, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24, 0x70,
   0x45, 0x31, 0xc0, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00,
   0xba, 0x01, 0x00, 0x00, 0x00, 0x44, 0x03, 0x78, 0x14, 0x44, 0x89, 0xf8, 0xc1, 0xe0, 0x03, 0x50,
   0x6a, 0x03, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8, 0x7b, 0xb9, 0xff, 0xff]

theorem xjo12_pa_code : textCode ⊢ codeAt 0x40cec6#64 xjo12GeACode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_array_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.xh_guard_int_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.xh_elem_addr_spec.Stmt]

set_option maxHeartbeats 8000000 in
/-- The array path of `GET_ELEM` (`0x40cec6`, `rsp = S`, `r15d = d - 2`, `ebp = d - 1`). -/
theorem xjo12_pa {E : CoPset} {Φ : Byte → IP} {g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {d : Nat} {s : Jit.JS}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40cec6#64) (h4 : (g .GPR)[4]! = S)
    (h15 : (g .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 2))
    (h5 : (g .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 (d - 1))
    (hd : 2 ≤ d) (hdm : d ≤ fi.fc.maxStack) (hnl : fi.fc.nlocals + d < 2 ^ 20)
    (hTL : Jit.XJiTL (xjcIn fi fb) s) (hl : s.buf.length < 2 ^ 28) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗
      slots (S - 360#64) 45 -∗ bytesAt (S + 8#64) rwPerm (bytesOf 8 (BitVec.ofNat 64 (d - 2))) -∗
      xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40b720#64 ∧ (f' .GPR)[4]! = S ∧
          gpr32 f' 0 = BitVec.ofNat 32 (Jit.xjo12GeA (xjcIn fi fb) d s).guards.length ∧
          ∀ i ∈ calleeSaved, i ≠ 15 → (f' .GPR)[i]! = (g .GPR)[i]!⌝ -∗
        bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S - 360#64) 45 -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 8 (BitVec.ofNat 64 (d - 2))) -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp (Jit.xjo12GeA (xjcIn fi fb) d s) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hfc : (xjcIn fi fb).fc = fi.fc := rfl
  simp only [Jit.xjo12GeA, Jit.xjo12Sst, hfc]
  generalize hG : g .GPR = G0 at *
  iintro #HR #HΦ #Hfn Hp Hs Hr Hos Hst K
  ihave #Hc := (rtCtx_text.trans xjo12_pa_code) $$ HR
  ihave #Hnl := xjo5_nlocals $$ Hfn
  have hst0 : s.stype.length = fi.fc.maxStack := hTL.1
  ihave ⟨Hs44, H1⟩ := (slots_split (a := S - 360#64) (b := S - 8#64) 44 1 (by bv_omega)).1 $$ Hs
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ H1
  ihave ⟨Hs2, Hs42⟩ := (slots_split (a := S - 360#64) (b := S - 344#64) 2 42 (by bv_omega)).1 $$ Hs44
  -- `guard_array(j, RDI, d - 2)`
  xstep Hc
  have g15 : gpr32 f 15 = BitVec.ofNat 32 (d - 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h15]
  xstep Hc
  rw [g15] at hgpr
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]; rfl
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40ced3#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs8])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 (d - 2) := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xh_guard_array_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (pmp := pmp) (i := xjcIn fi fb) (s := s) (k := d - 2)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c (by omega) (by omega)
  rw [h4c, show S - 8#64 - 336 = S - 344#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs42 Hos Hst H0
  iintro %f2 %⟨hcfg2, hrip2, h42, hk2⟩ ⟨Hs42, Hos, Hst⟩ H0
  subst hra1
  ihave H0 := xji_slot $$ H0
  have hk2' : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G0[i]! := fun i hi => (hk2 i hi).trans (hk1 i hi)
  have h4' : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  clear hk2 hk1 h6c h7c h4c hs8 e1 hcfg hrip h42 M
  ihave Hs44 := (slots_split (a := S - 360#64) (b := S - 344#64) 2 42 (by bv_omega)).2 $$ [Hs2 Hs42]
  · iframe
  have tl1 := Jit.xji_TL_jexec (Jit.XJiTL.guardArray_spec Jit.RDI ((d - 2 : Nat) : Int)) _ _ hTL
  have b1 := (Jit.xg_guardArray Jit.RDI ((d - 2 : Nat) : Int)).le (xjcIn fi fb) s
  generalize (Jit.jexec (Jit.guardArray Jit.RDI ((d - 2 : Nat) : Int)) (xjcIn fi fb) s).2 = s1 at *
  have hst1 : s1.stype.length = fi.fc.maxStack := tl1.1
  -- `guard_int(j, RSI, d - 1)`
  generalize hG2 : f2 .GPR = G2 at *
  xstep Hc
  have g5 : gpr32 f 5 = BitVec.ofNat 32 (d - 1) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk2' 5 (by simp [calleeSaved])]; exact h5
  xstep Hc
  rw [g5] at hgpr
  xstep Hc
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4']; rfl
  generalize hG3 : f .GPR = G3 at *
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ H0
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40cee4#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra2)
  all_goals try (rw [hs8])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 6 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 (d - 1) := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk2' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xh_guard_int_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (pmp := pmp) (i := xjcIn fi fb) (s := s1) (r := 6) (k := d - 1)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c (by decide) (by omega) (by omega)
  rw [h4c, show S - 8#64 - 352 = S - 360#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs44 Hos Hst H0
  iintro %f3 %⟨hcfg3, hrip3, h43, hk3⟩ ⟨Hs44, Hos, Hst⟩ H0
  subst hra2
  ihave H0 := xji_slot $$ H0
  have hk3' : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G0[i]! := fun i hi => (hk3 i hi).trans (hk1 i hi)
  have h4'' : (f3 .GPR)[4]! = S := by rw [h43]; bv_omega
  clear hk3 hk1 h6c h7c h4c h2c hs8 e1 hcfg hrip h43 M hk2' h4'
  have tl2 := Jit.xji_TL_jexec (Jit.XJiTL.guardInt_spec 6 ((d - 1 : Nat) : Int)) _ _ tl1
  have b2 := (Jit.xg_guardInt 6 ((d - 1 : Nat) : Int)).le (xjcIn fi fb) s1
  generalize (Jit.jexec (Jit.guardInt 6 ((d - 1 : Nat) : Int)) (xjcIn fi fb) s1).2 = s2 at *
  -- `elem_addr(j)`
  ihave ⟨Hs4, Hs40⟩ := (slots_split (a := S - 360#64) (b := S - 328#64) 4 40 (by bv_omega)).1 $$ Hs44
  generalize hG4 : f3 .GPR = G4 at *
  xstep Hc
  have e1 := hgpr
  have hs8 : (f .GPR)[4]! - 8 = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']; rfl
  generalize hG5 : f .GPR = G5 at *
  ihave ⟨%w0, H0⟩ := xjo5_cell $$ H0
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40ceee#64 := ⟨_, rfl⟩
  xstep Hc with H0 writes (bytesOf 8 ra3)
  all_goals try (rw [hs8])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have h4c : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk3' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, e1, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xh_elem_addr_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (pmp := pmp) (i := xjcIn fi fb) (s := s2)
    hcfg hrip rfl (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c (by omega)
  rw [h4c, show S - 8#64 - 320 = S - 328#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs40 Hos Hst H0
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4⟩ ⟨Hs40, Hos, Hst⟩ H0
  subst hra3
  ihave H0 := xji_slot $$ H0
  have hk4' : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4 i hi).trans (hk1 i hi)
  have h4' : (f4 .GPR)[4]! = S := by rw [h44]; bv_omega
  clear hk4 hk1 h7c h4c hs8 e1 hcfg hrip h44 M hk3' h4''
  ihave Hs44 := (slots_split (a := S - 360#64) (b := S - 328#64) 4 40 (by bv_omega)).2 $$ [Hs4 Hs40]
  · iframe
  ihave Hs := (slots_split (a := S - 360#64) (b := S - 8#64) 44 1 (by bv_omega)).2 $$ [Hs44 H0]
  · iframe
  have tl3 := Jit.xji_TL_jexec Jit.XJiTL.elemAddr_spec _ _ tl2
  have b3 := Jit.xg_elemAddr.le (xjcIn fi fb) s2
  generalize (Jit.jexec Jit.elemAddr (xjcIn fi fb) s2).2 = s3 at *
  have hst3 : s3.stype.length = fi.fc.maxStack := tl3.1
  -- `emit(j, 0, 1, 0x8b, T0, 1, R11, 0)`: the element
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega, show S - 24#64 + 16#64 = S - 8#64 by bv_omega]
  generalize hG6 : f4 .GPR = G6 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [h4']; mside)
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']
    all_goals bv_omega
  generalize hF1 : f .GPR = F1 at *
  xstep Hc with Hb writes (bytesOf 8 (11#64))
  all_goals try (rw [hsp, show S - 8#64 - 8 = S - 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have eF2 := hgpr
  have hsp2 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    all_goals bv_omega
  generalize hF2 : f .GPR = F2 at *
  obtain ⟨ra4, hra4⟩ : ∃ v : BitVec 64, v = 0x40cf11#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra4)
  all_goals try (rw [hsp2, show S - 16#64 - 8 = S - 24#64 by bv_omega]; subst hra4; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp2]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr, eF2]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]
    all_goals bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    simp (disch := decide) only [hgpr, eF2, eF, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    simp (disch := decide) only [hgpr, eF2, eF, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    simp (disch := decide) only [hgpr, eF2, eF, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    simp (disch := decide) only [hgpr, eF2, eF, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    simp (disch := decide) only [hgpr, eF2, eF, vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk4' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF2, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s3)
    (ra := ra4) (va := 11#64) (vd := 0#64) (rm := 11) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega, show S - 24#64 + 8#64 = S - 16#64 by bv_omega,
    show S - 24#64 + 16#64 = S - 8#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5⟩ Hs31 Hos Hst
  subst hra4
  have hk5' : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := fun i hi => (hk5 i hi).trans (hk1 i hi)
  have h4'' : (f5 .GPR)[4]! = S - 16#64 := by rw [h45]; bv_omega
  clear hk5 hk1 h6c h7c h4c h2c h1c h8c h9c eF eF2 hsp hsp2 hcfg hrip h45 M hk4' h4'
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have tl4 := Jit.xji_TL_jexec (Jit.XJiTL.emit_spec 0 1 0x8b 0 true 11 0) _ _ tl3
  have b4 := (Jit.xg_emit 0 1 0x8b 0 true 11 0).le (xjcIn fi fb) s3
  generalize (Jit.jexec (Jit.emit 0 1 0x8b 0 true 11 0) (xjcIn fi fb) s3).2 = s4 at *
  -- `STORE(j, T0, d - 2)`
  have L2 := xjo5_lay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  rw [show S - 40#64 + 8#64 = S - 32#64 by bv_omega, show S - 40#64 + 16#64 = S - 24#64 by bv_omega]
  generalize hG7 : f5 .GPR = G7 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4'']; rw [show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
  all_goals try pside
  have hrax : (f .GPR)[0]! = p := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have g15 : gpr32 f 15 = BitVec.ofNat 32 (d - 2) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hk5' 15 (by simp [calleeSaved])]; exact h15
  xstep Hc with Hnl (v := BitVec.ofNat 32 fi.fc.nlocals)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hrax])
  all_goals try pside
  rw [g15] at hgpr
  have g15' : gpr32 f 15 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 2)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g15'] at hgpr
  have g0 : gpr32 f 0 = BitVec.ofNat 32 (fi.fc.nlocals + (d - 2)) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  xstep Hc
  rw [g0] at hgpr
  have hrdx : (f .GPR)[0]! = BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo14_shl3 _ (by omega)
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']
  generalize hF : f .GPR = F4 at *
  xstep Hc with Hcc writes (bytesOf 8 (BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8)))
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 24#64 by bv_omega]; (try rw [hrdx]); mside)
  xstep Hc with Hb writes (bytesOf 8 (3#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 32#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra5, hra5⟩ : ∃ v : BitVec 64, v = 0x40cf45#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra5)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra5; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> rfl
  have hk1 : ∀ i ∈ calleeSaved, i ≠ 15 → (f .GPR)[i]! = G0[i]! := by
    intro i hi h15'
    have := hk5' i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl h15' | simp (disch := decide) only [vector_set!_getElem!_ne]
  have hvd : ∀ x : Nat, x < 2 ^ 31 → (BitVec.ofNat 64 x).setWidth 32 = BitVec.ofInt 32 (x : Int) := by
    intro x hx; apply BitVec.eq_of_toNat_eq; simp <;> omega
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := xjcIn fi fb) (s := s4)
    (ra := ra5) (va := 3#64) (vd := BitVec.ofNat 64 ((fi.fc.nlocals + (d - 2)) * 8)) (rm := 3)
    (disp := (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int))
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (hvd _ (by omega)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega, show S - 40#64 + 8#64 = S - 32#64 by bv_omega,
    show S - 40#64 + 16#64 = S - 24#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6⟩ Hs31 Hos Hst
  subst hra5
  have hk6' : ∀ i ∈ calleeSaved, i ≠ 15 → (f6 .GPR)[i]! = G0[i]! :=
    fun i hi h => (hk6 i hi).trans (hk1 i hi h)
  have h4' : (f6 .GPR)[4]! = S - 32#64 := by rw [h46]; bv_omega
  clear hk6 hk1 h6c h7c h4c h2c h1c h8c h9c eF hsp hrdx hcfg hrip h46 M hk5' h4''
  have tl5 := Jit.xji_TL_jexec (Jit.XJiTL.emit_spec 0 1 0x89 0 true 3
    (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int)) _ _ tl4
  generalize (Jit.jexec (Jit.emit 0 1 0x89 0 true 3 (((fi.fc.nlocals + (d - 2)) * 8 : Nat) : Int))
    (xjcIn fi fb) s4).2 = s5 at *
  have hk : d - 2 < s5.stype.length := by have := tl5.1; rw [hfc] at this; omega
  iapply (xjo12_ta (E := E) (Φ := Φ) (S := S) (pm := pm) (pmp := pmp) (k := d - 2) hcfg6 hrip6 h4' hk)
    $$ HR Hst Hr
  iintro %f7 %⟨hcfg7, hrip7, h47, hg7, hk7⟩ Hr Hst
  have U := xjo5_unlay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have hpure : Cfg f7 ∧ f7 .RIP = 0x40b720#64 ∧ (f7 .GPR)[4]! = S ∧
      gpr32 f7 0 = BitVec.ofNat 32 s5.guards.length ∧
      ∀ i ∈ calleeSaved, i ≠ 15 → (f7 .GPR)[i]! = G0[i]! := by
    refine ⟨hcfg7, hrip7, h47, hg7, fun i hi h15' => ?_⟩
    have hi' := hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi'
    exact (hk7 i (by omega) (by omega) (by omega)).trans (hk6' i hi h15')
  iapply K $$ %f7 %hpure Hp Hs Hr Hos Hst

end

end SafeJIT.X86.Sep
