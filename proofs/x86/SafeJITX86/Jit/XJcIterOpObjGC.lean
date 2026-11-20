import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjGB

/-! # `xji_case` for `GET_PROP`: `LOAD32 RCX RSI IC_SLOT; LOAD T0 T0 OB_SLOTS; shl rcx` (`0x410881`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem xjo10_gpC_model (i : JIn) (s : JS) :
    jexec xo10GpC i s =
      ((), { s with buf := (s.buf ++ emitB 0 0 0x8b 1 true 6 20 ++ emitB 0 1 0x8b 11 true 11 16 ++
          emitB 0 1 0xc1 4 false 1 0) }) := by
  simp only [xo10GpC, LOAD, LOAD32, jexec_bind, jexec_emit, RCX, RSI, T0, R11, IC_SLOT, OB_SLOTS, SH_SHL]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoGpCCode : List Byte :=
  [0x48, 0x63, 0x4c, 0x24, 0x18, 0x31, 0xd2, 0x31, 0xf6, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41,
   0xb8, 0x01, 0x00, 0x00, 0x00, 0x89, 0x44, 0x8c, 0x60, 0x48, 0x89, 0x4c, 0x24, 0x28, 0xb9, 0x8b,
   0x00, 0x00, 0x00, 0x6a, 0x14, 0x6a, 0x06, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8,
   0x0b, 0xb5, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x20, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x6a,
   0x10, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x0b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00,
   0x00, 0x00, 0x6a, 0x0b, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0xe1, 0xb4, 0xff, 0xff, 0x6a, 0x00,
   0xba, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x6a, 0x01, 0x41, 0xb8, 0x04, 0x00, 0x00, 0x00,
   0xb9, 0xc1, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8,
   0xbb, 0xb4, 0xff, 0xff]

theorem xjo10_gpC_code : textCode ⊢ codeAt 0x410881#64 xjoGpCCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x410881` → `0x410905`: `m[3] = eax; save count; LOAD32 RCX RSI IC_SLOT; LOAD T0 T0 OB_SLOTS;
shl rcx` (up to the immediate). -/
theorem xjo10_gpC {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S pmp : Addr} {i : Jit.JIn} {s : Jit.JS} {m4 w5c : BitVec 32} {w18 : BitVec 64}
    (hcfg : Cfg f) (hrip : f .RIP = 0x410881#64) (h4 : (f .GPR)[4]! = S - 16#64)
    (h0 : (f .GPR)[0]!.setWidth 32 = m4)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ codeAt 0x410881#64 xjoGpCCode -∗
      slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 (3#32)) -∗ bytesAt (S + 0x18#64) rwPerm (bytesOf 8 w18) -∗
      bytesAt (S + 0x5c#64) rwPerm (bytesOf 4 w5c) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x410905#64 ∧ (f' .GPR)[4]! = S - 32#64 ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp (Jit.jexec Jit.xo10GpC i s).2 -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 4 (3#32)) -∗ bytesAt (S + 0x18#64) rwPerm (bytesOf 8 (3#64)) -∗
        bytesAt (S + 0x5c#64) rwPerm (bytesOf 4 m4) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc Hs Hos Hst H8 H18 H5c K
  rw [Jit.xjo10_gpC_model]
  have L := xjo5_lay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG0 : f .GPR = G0 at *
  xstep Hc with H8 (v := 3#32)
  all_goals try (rw [h4, show S - 16#64 + 24#64 = S + 8#64 by bv_omega])
  all_goals try pside
  have hrcx : (f .GPR)[1]! = 3#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hrcx' : (f .GPR)[1]! = 3#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have hax : gpr32 f 0 = m4 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0]
  xstep Hc with H5c writes (bytesOf 4 m4)
  all_goals try (rw [h4, show (3#64 <<< 2#2 : BitVec 64) = 12#64 by decide,
    show S - 16#64 + 12#64 + 96#64 = S + 0x5c#64 by bv_omega]; (try rw [hax]))
  all_goals try pside
  xstep Hc with H18 writes (bytesOf 8 (3#64))
  all_goals try (rw [h4, show S - 16#64 + 40#64 = S + 0x18#64 by bv_omega])
  all_goals try pside
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hk0 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hrcx hrcx' hax
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc with Hcc writes (bytesOf 8 (0x14#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 40#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (6#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 40#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4108b5#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk0 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := s) (ra := ra1) (va := 6#64) (vd := 0x14#64) (rm := 6) (disp := 20)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra1
  have hk5 : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4' i hi).trans (hk1 i hi)
  have h4' : (f4 .GPR)[4]! = S - 32#64 := by rw [h44]; bv_omega
  clear hk4' hk1 hk0 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h44 M hsp
  have es : (Jit.jexec (Jit.emit 0 0 0x8b 1 true 6 20) i s).2 =
      { s with buf := (s.buf ++ Jit.emitB 0 0 0x8b 1 true 6 20) } := by
    rw [Jit.jexec_emit]
  rw [es]
  have hb1 := xp_emitB_len 0 0 0x8b 1 true 6 20
  have U := xjo5_unlay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have eA := hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  xstep Hc with Hcc writes (bytesOf 8 (0x10#64))
  all_goals try (rw [hsp, show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (0xb#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x4108df#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 8 - 8 - 8 = S - 24#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 0xb := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk5 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eA, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := { s with buf := (s.buf ++ Jit.emitB 0 0 0x8b 1 true 6 20) }) (ra := ra2) (va := 0xb#64) (vd := 0x10#64)
    (rm := 11) (disp := 16)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp only [List.length_append]; omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5'⟩ Hs31 Hos Hst
  subst hra2
  have hk6 : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := fun i hi => (hk5' i hi).trans (hk1 i hi)
  have h4'' : (f5 .GPR)[4]! = S - 16#64 := by rw [h45]; bv_omega
  clear hk5' hk1 hk5 h6c h7c h4c h2c h1c h8c h9c eA hcfg hrip h45 M hsp h4'
  have es2 : (Jit.jexec (Jit.emit 0 1 0x8b 11 true 11 16) i { s with buf := (s.buf ++ Jit.emitB 0 0 0x8b 1 true 6 20) }).2 =
      { s with buf := (s.buf ++ Jit.emitB 0 0 0x8b 1 true 6 20 ++ Jit.emitB 0 1 0x8b 11 true 11 16) } := by
    rw [Jit.jexec_emit]
  rw [es2]
  have hb2 := xp_emitB_len 0 1 0x8b 11 true 11 16
  have U2 := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U2
  ihave Hs := U2 $$ [Hs0 Hs31 Hz]
  · iframe
  have L3 := xjo5_lay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L3
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L3 $$ Hs
  generalize hG5 : f5 .GPR = G5 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [h4'', show S - 16#64 - 8 = S - 40#64 + 16#64 by bv_omega]; mside)
  have hsp : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4'']; bv_omega
  have eA := hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (1#64))
  all_goals try (rw [hsp, show S - 24#64 - 8 = S - 40#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x410905#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [hsp, show S - 24#64 - 8 - 8 = S - 40#64 by bv_omega]; subst hra3; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0xc1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 4 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk6 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eA, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := { s with buf := (s.buf ++ Jit.emitB 0 0 0x8b 1 true 6 20 ++ Jit.emitB 0 1 0x8b 11 true 11 16) })
    (ra := ra3) (va := 1#64) (vd := 0#64) (rm := 1) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp only [List.length_append]; omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f6 %⟨hcfg6, hrip6, h46, hk6'⟩ Hs31 Hos Hst
  subst hra3
  have es3 : (Jit.jexec (Jit.emit 0 1 0xc1 4 false 1 0) i
      { s with buf := (s.buf ++ Jit.emitB 0 0 0x8b 1 true 6 20 ++ Jit.emitB 0 1 0x8b 11 true 11 16) }).2 =
      { s with buf := (s.buf ++ Jit.emitB 0 0 0x8b 1 true 6 20 ++ Jit.emitB 0 1 0x8b 11 true 11 16 ++
        Jit.emitB 0 1 0xc1 4 false 1 0) } := by
    rw [Jit.jexec_emit]
  rw [es3]
  have U3 := xjo5_unlay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U3
  ihave Hs := U3 $$ [Hs0 Hs31 Hz]
  · iframe
  iapply K $$ %f6 %⟨hcfg6, hrip6, by rw [h46]; bv_omega, fun i hi => (hk6' i hi).trans (hk1 i hi)⟩
    Hs Hos Hst H8 H18 H5c

end

end SafeJIT.X86.Sep
