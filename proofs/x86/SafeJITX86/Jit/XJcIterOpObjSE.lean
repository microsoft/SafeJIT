import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjSD

/-! # `xji_case` for `SET_PROP`: `MOV RAX RDX; done = jumpFwd` (`0x40f0ab` → `0x40f0df`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit

theorem xjo10_spE_model (i : JIn) (s : JS) :
    jexec xo10SpE i s =
      ((s.buf ++ emitB 0 1 0x89 2 false 0 0 ++ branchFwdB none).length - 4,
        { s with buf := (s.buf ++ emitB 0 1 0x89 2 false 0 0 ++ branchFwdB none) }) := by
  simp only [xo10SpE, MOV, jumpFwd, jexec_bind, jexec_emit, jexec_branchFwdB, RAX, RDX]


end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoSeCode : List Byte :=
  [0x6a, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00, 0xba, 0x01, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x6a,
   0x00, 0x41, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0xf2,
   0xcc, 0xff, 0xff, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xbe, 0xff, 0xff, 0xff, 0xff, 0xe8, 0x73, 0xc9,
   0xff, 0xff, 0x5a, 0x59]

theorem xjo10_se_code : textCode ⊢ codeAt 0x40f0ab#64 xjoSeCode := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.emit_os_spec.Stmt]
  [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40f0ab` → `0x40f0df`: `MOV RAX RDX; done = jumpFwd` (result in `eax`). -/
theorem xjo10_spE {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S pmp : Addr} {i : Jit.JIn} {s : Jit.JS}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40f0ab#64) (h4 : (f .GPR)[4]! = S)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ codeAt 0x40f0ab#64 xjoSeCode -∗
      slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40f0df#64 ∧ (f' .GPR)[4]! = S ∧
          (f' .GPR)[0]!.setWidth 32 = BitVec.ofNat 32 (Jit.jexec Jit.xo10SpE i s).1 ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        slots (S - 360#64) 45 -∗ xjOs os -∗ xjSt (S + 0x60#64) pmp (Jit.jexec Jit.xo10SpE i s).2 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hc Hs Hos Hst K
  rw [Jit.xjo10_spE_model]
  have L := xjo5_lay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L
  ihave ⟨Hs0, Hs28, ⟨%wa, Ha⟩, ⟨%wb, Hb⟩, ⟨%wc, Hcc⟩, Hz⟩ := L $$ Hs
  generalize hG0 : f .GPR = G0 at *
  xstep Hc with Hcc writes (bytesOf 8 (0#64))
  all_goals try (rw [h4, show S - 8 = S - 24#64 + 16#64 by bv_omega]; mside)
  have hsp : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, h4]; bv_omega
  have eA := hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc with Hb writes (bytesOf 8 (0#64))
  all_goals try (rw [hsp, show S - 8#64 - 8 = S - 24#64 + 8#64 by bv_omega]; mside)
  xstep Hc
  xstep Hc
  xstep Hc
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40f0ce#64 := ⟨_, rfl⟩
  xstep Hc with Ha writes (bytesOf 8 ra1)
  all_goals try (rw [hsp, show S - 8#64 - 8 - 8 = S - 24#64 by bv_omega]; subst hra1; mside)
  have h4c : (f .GPR)[4]! = S - 24#64 := by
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
  have h9c : (f .GPR)[9]!.setWidth 8 = if false then 1#8 else 0#8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk1 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eA]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  have M := xjo5_emit (E := E) (Φ := Φ) (os := os) (pm := pm) (pmp := pmp) (i := i)
    (s := s) (ra := ra1) (va := 0#64) (vd := 0#64) (rm := 0) (disp := 0)
    hcfg hrip (by rw [h4c]; bv_omega) (by rw [h4c]; bv_omega) h7c h6c h2c h1c h8c h9c
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega)
  rw [h4c, show S - 24#64 - 224#64 = S - 248#64 by bv_omega] at M
  iapply M $$ HR HΦ Hs28 Hos Hst Ha Hb Hcc
  iintro %f4 %⟨hcfg4, hrip4, h44, hk4'⟩ Hs31 Hos Hst
  subst hra1
  have hk5 : ∀ i ∈ calleeSaved, (f4 .GPR)[i]! = G0[i]! := fun i hi => (hk4' i hi).trans (hk1 i hi)
  have h4' : (f4 .GPR)[4]! = S - 16#64 := by rw [h44]; bv_omega
  clear hk4' hk1 h6c h7c h4c h2c h1c h8c h9c eA hcfg hrip h44 M hsp
  have es : (Jit.jexec (Jit.emit 0 1 0x89 2 false 0 0) i s).2 =
      { s with buf := (s.buf ++ Jit.emitB 0 1 0x89 2 false 0 0) } := by
    rw [Jit.jexec_emit]
  rw [es]
  have hb1 := xp_emitB_len 0 1 0x89 2 false 0 0
  have U := xjo5_unlay (S := S) 45 3 (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U
  ihave Hs := U $$ [Hs0 Hs31 Hz]
  · iframe
  have L3 := xjo10_layc (S := S) 45 3 24 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L3
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega] at L3
  ihave ⟨Hs0, Hs24, ⟨%wa, Ha⟩, Hz⟩ := L3 $$ Hs
  ihave ⟨Hbuf, Hstc⟩ := xjo10_xjB $$ Hst
  generalize hG5 : f4 .GPR = G5 at *
  xstep Hc
  xstep Hc
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']
  have h7q : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4']; bv_omega
  have h6q : (f .GPR)[6]!.setWidth 32 = (match (none : Option Nat) with | none => 0xffffffff#32 | some c => BitVec.ofNat 32 c) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk7 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G0[i]! := by
    intro i hi
    have := hk5 i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, ← this]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear hgpr
  generalize hF7 : f .GPR = F7 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40f0dd#64 := ⟨_, rfl⟩
  have hs8 : F7[4]! - 8 = S - 24#64 := by rw [hsp]; bv_omega
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [hs8])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have M := branch_fwd_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (cc := none)
    (bs := s.buf ++ Jit.emitB 0 1 0x89 2 false 0 0) hcfg hrip rfl
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7q])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6q])
    (by intro c hc; cases hc)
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
  ihave Hst := Hstc $$ Hbuf
  have hk9 : ∀ i ∈ calleeSaved, (f8 .GPR)[i]! = G0[i]! := fun i hi => (hk8' i hi).trans (hk8 i hi)
  have h4'' : (f8 .GPR)[4]! = S - 16#64 := by rw [h48]; bv_omega
  clear hk8' hk8 hk7 hk5 hgpr h4c M hs8 hsp h7q h6q h4' hrip hcfg h48
  ihave ⟨Hd, He⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hz
  ihave ⟨%wd, Hd⟩ := xjo5_cell $$ Hd
  ihave ⟨%we, He⟩ := xjo5_cell $$ He
  generalize hG8 : f8 .GPR = G8 at *
  xstep Hc with Hd (v := wd)
  all_goals try (rw [h4''])
  all_goals try pside
  have hs6 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4'']; bv_omega
  have e6 := hgpr
  generalize hF6 : f .GPR = F6 at *
  xstep Hc with He (v := we)
  all_goals try (rw [hs6])
  all_goals try pside
  have r4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs6]; bv_omega
  have rk : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 4 → (f .GPR)[i]! = G8[i]! := by
    intro i _ _ _; rw [hgpr, e6]; simp (disch := omega) only [vector_set!_getElem!_ne]
  ihave Hd := xjo5_uncell $$ Hd
  ihave He := xjo5_uncell $$ He
  ihave Hz := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).2 $$ [Hd He]
  · iframe
  have U3 := xjo10_unlayc (S := S) 45 3 24 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U3
  rw [show S - 24#64 + 8#64 = S - 16#64 by bv_omega] at U3
  ihave Hs := U3 $$ [Hs0 Hs25 Hz]
  · iframe
  iapply K $$ %f %⟨hcfg, hrip, r4, by rw [rk 0 (by decide) (by decide) (by decide)]; exact h0',
    fun i hi => by
      rw [rk i (by simp [calleeSaved] at hi; omega) (by simp [calleeSaved] at hi; omega)
        (by simp [calleeSaved] at hi; omega)]
      exact hk9 i hi⟩ Hs Hos Hst

end

end SafeJIT.X86.Sep
