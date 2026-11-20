import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjSA

/-! # `xji_case` for `SET_PROP`: `LI RSI ic` (`0x40ee91`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoSa2Code : List Byte :=
  [0x48, 0x8b, 0x44, 0x24, 0x70, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xbe, 0x06, 0x00, 0x00, 0x00, 0x48,
   0x8b, 0x50, 0x20, 0x48, 0x8b, 0x40, 0x78, 0x42, 0x0f, 0xb7, 0x54, 0x2a, 0x01, 0x48, 0x8d, 0x14,
   0x52, 0x48, 0x8d, 0x14, 0xd0, 0xe8, 0x15, 0xd4, 0xff, 0xff]

theorem xjo10_sa2_code : textCode ⊢ codeAt 0x40ee91#64 xjoSa2Code := textCode_code (by decide +kernel)

section
variable [HG : HeapGS] [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

set_option maxHeartbeats 16000000 in
/-- `0x40ee91` → `0x40eebb`: `LI RSI ic`. -/
theorem xjo10_spA2 {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {s : Jit.JS} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ee91#64) (h4 : (f .GPR)[4]! = S - 16#64)
    (h13 : (f .GPR)[13]! = BitVec.ofNat 64 pc)
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hpc : pc + 2 < fi.fc.len) (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗ □ codeAt 0x40ee91#64 xjoSa2Code -∗
      bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S - 360#64) 45 -∗ xjOs os -∗
      xjSt (S + 0x60#64) pmp s -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40eebb#64 ∧ (f' .GPR)[4]! = S - 16#64 ∧
          (∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]!)⌝ -∗
        bytesAt (S + 0x60#64) rwPerm (bytesOf 8 p) -∗ slots (S - 360#64) 45 -∗ xjOs os -∗
        xjSt (S + 0x60#64) pmp { s with buf := s.buf ++ Jit.liB 6 (Jit.icAddr (xjcIn fi fb) pc) } -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HR #HΦ #Hfn #Hc Hp Hs Hos Hst K
  have L2 := xjo10_layc (S := S) 45 3 38 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at L2
  ihave ⟨Hs0, Hs38, ⟨%wa, Ha⟩, Hz⟩ := L2 $$ Hs
  ihave ⟨Hbuf, Hstc⟩ := xjo10_xjB $$ Hst
  ihave #Hcp := xjo10_codeP $$ Hfn
  ihave #Hic := xjo10_icsP $$ Hfn
  ihave #Hu := xjo5_code_u16 (i := pc + 1) (by omega) $$ Hfn
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with Hp (v := p)
  all_goals try (rw [h4, show S - 16#64 + 112#64 = S + 0x60#64 by bv_omega])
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
  have hcp1 : fi.codeP + BitVec.ofNat 64 pc + 1#64 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h13])
  all_goals try rw [h13]
  all_goals try rw [hcp1]
  all_goals try pside
  have hu16 := Jit.xjo5_u16_lt fi.fc (pc + 1)
  xstep Hc
  xstep Hc
  have hrdx : (f .GPR)[2]! = BitVec.ofInt 64 (Jit.icAddr (xjcIn fi fb) pc) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    exact xjo10_ics _ _ hu16
  have hsp : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have h7q : (f .GPR)[7]! = S + 0x60#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, h4]; bv_omega
  have h6q : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 6 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]; rfl
  have hk6 : ∀ i ∈ calleeSaved, (f .GPR)[i]! = G4[i]! := by
    intro i hi
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr]
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne]
  clear eP eQ hgpr
  generalize hF5 : f .GPR = F5 at *
  obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x40eebb#64 := ⟨_, rfl⟩
  have hs8 : F5[4]! - 8 = S - 24#64 := by rw [hsp]; bv_omega
  xstep Hc with Ha writes (bytesOf 8 ra3)
  all_goals try (rw [hs8])
  all_goals try (subst hra3; mside)
  rw [bytesOf_qword ra3]
  have hv := BitVec.toInt_lt (x := (xjcIn fi fb).ics + BitVec.ofNat 64 (Jit.IC_SIZE * (xjcIn fi fb).fc.u16 (pc + 1)))
  have hv' := BitVec.le_toInt (x := (xjcIn fi fb).ics + BitVec.ofNat 64 (Jit.IC_SIZE * (xjcIn fi fb).fc.u16 (pc + 1)))
  have M := li_spec (E := E) (Φ := Φ) (ra := ra3) (dq' := .own 1) (pm' := rwPerm) (os := os)
    (pm := pm) (j := S + 0x60#64) (bs := s.buf)
    (d := 6) (v := Jit.icAddr (xjcIn fi fb) pc) hcfg hrip rfl
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hs8]; bv_omega)
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h7q])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h6q])
    (by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hrdx])
    (by decide) (by simp only [Jit.icAddr]; omega) (by simp only [Jit.icAddr]; omega)
    (by omega)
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
  ihave Ha := xji_slot $$ Ha
  ihave Hs39 := (slots_split (a := S - 328#64) (b := S - 24#64) 38 1 (by bv_omega)).2 $$ [Hs38 Ha]
  · iframe
  have U2 := xjo10_unlayc (S := S) 45 3 38 (by decide) (by decide) (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub] at U2
  ihave Hs := U2 $$ [Hs0 Hs39 Hz]
  · iframe
  ihave Hst := Hstc $$ %_ Hbuf
  iapply K $$ %f6 %⟨hcfg6, hrip6, by rw [h46]; bv_omega,
    fun i hi => ((hk6' i hi).trans (hk7 i hi)).trans (hk6 i hi)⟩ Hp Hs Hos Hst
end

end SafeJIT.X86.Sep
