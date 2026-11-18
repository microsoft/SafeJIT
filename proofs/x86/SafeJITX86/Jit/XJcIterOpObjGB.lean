import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjGA

/-! # `xji_case` for `GET_PROP`: `LOAD RCX RSI IC_NEXT; TEST RCX RCX; jne` (`0x40d31e`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem xjo10_gpB_model (i : JIn) (s : JS) :
    jexec xo10GpB i s =
      ((s.buf ++ emitB 0 1 0x8b 1 true 6 8 ++ emitB 0 1 0x85 1 false 1 0 ++ branchFwdB (some 5)).length - 4,
        { s with buf := (s.buf ++ emitB 0 1 0x8b 1 true 6 8 ++ emitB 0 1 0x85 1 false 1 0 ++
          branchFwdB (some 5)) }) := by
  simp only [xo10GpB, LOAD, TEST, jexec_bind, jexec_emit, jexec_branchFwdB, RCX, RSI, IC_NEXT, CC_NE]

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoGpBCode : List Byte :=
  [0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x89, 0x44,
   0x24, 0x18, 0xb9, 0x8b, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x08, 0x6a, 0x06,
   0x48, 0x8d, 0xbc, 0x24, 0x80, 0x00, 0x00, 0x00, 0xe8, 0x75, 0xb5, 0xff, 0xff, 0x48, 0x83, 0xc4,
   0x20, 0x45, 0x31, 0xc9, 0x31, 0xf6, 0x6a, 0x00, 0x41, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xb9, 0x85,
   0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x01, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8,
   0x4e, 0xb5, 0xff, 0xff, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xbe, 0x05, 0x00, 0x00, 0x00, 0xe8, 0xcf,
   0xb1, 0xff, 0xff]

theorem xjo10_gpB_code : textCode ⊢ codeAt 0x40d31e#64 xjoGpBCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40d31e` → `0x40d381`: `count = 3; LOAD RCX RSI IC_NEXT; TEST RCX RCX; m4 = branch_fwd(jne)`. -/
theorem xjo10_gpB {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S pmp : Addr} {i : Jit.JIn} {s : Jit.JS} {w8 : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d31e#64) (h4 : (f .GPR)[4]! = S - 16#64)
    (h0 : (f .GPR)[0]!.setWidth 32 = 3#32)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ codeAt 0x40d31e#64 xjoGpBCode -∗
      slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      bytesAt (S + 8#64) rwPerm (bytesOf 4 w8) -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40d381#64 ∧ (f' .GPR)[4]! = S - 16#64 ∧
          (f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (Jit.jexec Jit.xo10GpB i s).1 ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp (Jit.jexec Jit.xo10GpB i s).2 -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 4 (3#32)) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc Hs Hos Hst H8 K
  rw [Jit.xjo10_gpB_model]
  have L := xjo5_lay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG0 : f .GPR = G0 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have hax32 : gpr32 f 0 = 3#32 := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h0]
  generalize hF : f .GPR = F1 at *
  xstep Hc with H8 writes (bytesOf 4 (3#32))
  all_goals try (rw [hsp, show S - 16#64 + 24#64 = S + 8#64 by bv_omega]; (try rw [hax32]))
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc with Hcc writes (bytesOf 8 (8#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 = S - 40#64 + 16#64 by bv_omega]; mside)
  xstep Hc with Hb writes (bytesOf 8 (6#64))
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 = S - 40#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40d34b#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 16#64 - 8 - 8 - 8 = S - 40#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 40#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hsp]; bv_omega
  have h7c : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hsp]; bv_omega
  have h6c : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 0 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h2c : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x8b := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if true then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := s) (ra := ra1) (va := 6#64) (vd := 8#64) (rm := 6) (disp := 8)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega)
  rw [h4c, show S - 40#64 - 224#64 = S - 264#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra1
  have hk5 : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4' i hi).trans (hk1 i hi)
  have h4' : (f4 .GPR)[4]! = S - 32#64 := by rw [h44]; bv_omega
  clear hk4' hk1 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h44 M hsp hax32
  have es : (Jit.jexec (Jit.emit 0 1 0x8b 1 true 6 8) i s).2 =
      { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 1 true 6 8) } := by
    rw [Jit.jexec_emit]
  rw [es]
  have hb1 := xp_emitB_len 0 1 0x8b 1 true 6 8
  have U := xjo5_unlay (S := S) 45 5 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L2 := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L2 $$ Hs
  generalize hG4 : f4 .GPR = G4 at *
  xstep Hc
  xstep Hc
  xstep Hc
  have eF := hgpr
  have hsp : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  generalize hF : f .GPR = F1 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [hsp, show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (1#64))
  all_goals try (rw [hsp, show S - 8 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40d372#64 := ⟨_, rfl⟩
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
  have h1c : (f .GPR)[1]!.setWidth 32 = BitVec.ofNat 32 0x85 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h8c : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 1 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr, eF]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk5 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eF, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 1 true 6 8) }) (ra := ra2) (va := 1#64) (vd := 0#64)
    (rm := 1) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp only [List.length_append]; omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f5 %⟨hcfg5, hrip5, h45, hk5'⟩ Hs31 Hos Hst
  subst hra2
  have hk6 : ∀ i ∈ calleeSaved, (f5 .GPR)[i]! = G0[i]! := fun i hi => (hk5' i hi).trans (hk1 i hi)
  have h4'' : (f5 .GPR)[4]! = S - 16#64 := by rw [h45]; bv_omega
  clear hk5' hk1 hk5 h6c h7c h4c h2c h1c h8c h9c eF hcfg hrip h45 M hsp h4'
  have es2 : (Jit.jexec (Jit.emit 0 1 0x85 1 false 1 0) i { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 1 true 6 8) }).2 =
      { s with buf := (s.buf ++ Jit.emitB 0 1 0x8b 1 true 6 8 ++ Jit.emitB 0 1 0x85 1 false 1 0) } := by
    rw [Jit.jexec_emit]
  rw [es2]
  have hb2 := xp_emitB_len 0 1 0x85 1 false 1 0
  have U2 := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U2
  ihave Hs := U2 $$ [Hs0 Hs31 Hz]
  · iframe
  have L3 := xjo10_layc (S := S) 45 3 24 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L3
  ihave ⟨Hs0, Hs24, ⟨%wa, Ha⟩, Hz⟩ := L3 $$ Hs
  ihave ⟨Hbuf, Hstc⟩ := xjo10_xjB $$ Hst
  generalize hG5 : f5 .GPR = G5 at *
  xstep Hc
  xstep Hc
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4'']
  have h7q : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']; bv_omega
  have h6q : (f .GPR)[6]!.setWidth 32 = (match some 5 with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk7 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk6 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF7 : f .GPR = F7 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40d381#64 := ⟨_, rfl⟩
  have hs8 : F7[4]! - 8 = S - 24#64 := by rw [hsp]; bv_omega
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [hs8])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (cc := some 5)
    (bs := s.buf ++ Jit.emitB 0 1 0x8b 1 true 6 8 ++ Jit.emitB 0 1 0x85 1 false 1 0) hcfg hrip rfl
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7q])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6q])
    (by intro c hc; cases hc; decide)
    (by simp only [List.length_append]; omega)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]
  rw [h4c, show S - 24#64 - 192 = S - 216#64 by bv_omega] at M
  have hk8 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk7 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  iapply M $$ HR HΦ Hs24 Hos Hbuf Ha
  iintro %f8 %⟨hcfg8, hrip8, h48, hk8'⟩ ⟨%h0', Hs24, Hos, Hbuf⟩ Ha
  subst hra3
  ihave Ha := xji_slot $$ Ha
  ihave Hs25 := (slots_split (a := S - 216#64) (b := S - 24#64) 24 1 (by bv_omega)).2 $$ [Hs24 Ha]
  · iframe
  have U3 := xjo10_unlayc (S := S) 45 3 24 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U3
  ihave Hs := U3 $$ [Hs0 Hs25 Hz]
  · iframe
  ihave Hst := Hstc $$ Hbuf
  iapply K $$ %f8 %⟨hcfg8, hrip8, by rw [h48]; bv_omega, h0', fun i hi => (hk8' i hi).trans (hk8 i hi)⟩
    Hs Hos Hst H8

end

end SafeJIT.X86.Sep
