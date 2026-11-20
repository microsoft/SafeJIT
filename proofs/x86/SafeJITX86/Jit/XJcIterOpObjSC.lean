import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjSP

/-! # `xji_case` for `SET_PROP`: `add T1, rcx; mov [T1], rdx` (`0x40efad`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem xjo10_spC_model (i : JIn) (s : JS) :
    jexec xo10SpC i s =
      ((s.buf ++ emitB 0 1 1 1 false 10 0 ++ emitB 0 1 0x89 2 true 10 0 ++ emitB 0 1 0x8b 1 true 6 8 ++
          emitB 0 1 0x85 1 false 1 0 ++ branchFwdB (some 4)).length - 4,
        { s with buf := (s.buf ++ emitB 0 1 1 1 false 10 0 ++ emitB 0 1 0x89 2 true 10 0 ++
          emitB 0 1 0x8b 1 true 6 8 ++ emitB 0 1 0x85 1 false 1 0 ++ branchFwdB (some 4)) }) := by
  simp only [xo10SpC, ALU, STORE, LOAD, TEST, jexec_bind, jexec_emit, jexec_branchFwdB, RCX, RSI, RDX, T1,
    IC_NEXT, CC_E, ALU_ADD]
  rfl

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoSc1Code : List Byte :=
  [0xba, 0x01, 0x00, 0x00, 0x00, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x6a, 0x00, 0x6a, 0x0a,
   0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0xf9, 0xcd, 0xff, 0xff, 0x6a, 0x00, 0x41, 0xb9, 0x01, 0x00,
   0x00, 0x00, 0x31, 0xf6, 0x6a, 0x0a, 0x41, 0xb8, 0x02, 0x00, 0x00, 0x00, 0xb9, 0x89, 0x00, 0x00,
   0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8, 0xd0,
   0xcd, 0xff, 0xff, 0x48, 0x83, 0xc4, 0x20]

theorem xjo10_sc1_code : textCode ⊢ codeAt 0x40efad#64 xjoSc1Code := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40efad` → `0x40eff4`: `add T1, rcx; mov [T1], rdx`. -/
theorem xjo10_spC1 {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S pmp : Addr} {i : Jit.JIn} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40efad#64) (h4 : (f .GPR)[4]! = S)
    (h8 : (f .GPR)[8]! = 1#64) (h9 : (f .GPR)[9]! = 0#64)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ codeAt 0x40efad#64 xjoSc1Code -∗
      slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40eff4#64 ∧ (f' .GPR)[4]! = S ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        slots (S - 360#64) 45 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp { s with buf := (s.buf ++ Jit.emitB 0 1 1 1 false 10 0 ++
          Jit.emitB 0 1 0x89 2 true 10 0) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc Hs Hos Hst K
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG0 : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have eA := hgpr
  have hs0 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  generalize hF0 : f .GPR = F0 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [hs0, show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  have hsp : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs0]; bv_omega
  have eB := hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hb writes (bytesOf 8 (0xa#64))
  all_goals try (rw [hsp, show S - 8#64 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40efc7#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 8#64 - 8 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eB, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eB, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eB, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eB, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, h8]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eB, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, h9]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eB, eA]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := s) (ra := ra1) (va := 0xa#64) (vd := 0#64) (rm := 10) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra1
  have hk5 : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4' i hi).trans (hk1 i hi)
  have h4' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  clear hk4' hk1 h6c h7c h4c h2c h1c h8c h9c eA eB hcfg hrip h44 M hsp hs0
  have es : (Jit.jexec (Jit.emit 0 1 1 1 false 10 0) i s).2 =
      { s with buf := (s.buf ++ Jit.emitB 0 1 1 1 false 10 0) } := by
    rw [Jit.jexec_emit]
  rw [es]
  have hb1 := xp_emitB_len 0 1 1 1 false 10 0
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [h4', show S - 16#64 - 8 = S - 40#64 + 16#64 by bv_omega]; mside)
  have hsp : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4']; bv_omega
  have eA := hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (0xa#64))
  all_goals try (rw [hsp, show S - 24#64 - 8 = S - 40#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40eff0#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra2)
  all_goals try (rw [hsp, show S - 24#64 - 8 - 8 = S - 40#64 by bv_omega]; subst hra2; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x89 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 2 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eA]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk5 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eA, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := { s with buf := (s.buf ++ Jit.emitB 0 1 1 1 false 10 0) }) (ra := ra2) (va := 0xa#64) (vd := 0#64)
    (rm := 10) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp only [List.length_append]; omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5'⟩ Hs31 Hos Hst
  subst hra2
  have hk6 : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := fun i hi => (hk5' i hi).trans (hk1 i hi)
  have h4'' : (f5 .GPR)[4]! = S - 32#64 := by rw [h45]; bv_omega
  clear hk5' hk1 hk5 h6c h7c h4c h2c h1c h8c h9c eA hcfg hrip h45 M hsp h4'
  have es2 : (Jit.jexec (Jit.emit 0 1 0x89 2 true 10 0) i { s with buf := (s.buf ++ Jit.emitB 0 1 1 1 false 10 0) }).2 =
      { s with buf := (s.buf ++ Jit.emitB 0 1 1 1 false 10 0 ++ Jit.emitB 0 1 0x89 2 true 10 0) } := by
    rw [Jit.jexec_emit]
  rw [es2]
  have U2 := xjo5_unlay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U2
  ihave Hs := U2 $$ [Hs0 Hs31 Hz]
  · iframe
  generalize hG5 : f5 .GPR = G5 at *
  xstep Hc
  iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4'']; bv_omega,
    fun i hi => by
      have := hk6 i hi
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rw [hgpr, ← this]
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp (disch := decide) only [vector_set!_getElem!_ne]⟩ Hs Hos Hst

end

end SafeJIT.X86.Sep
