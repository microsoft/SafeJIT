import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpObjD
import SafeJITX86.Jit.XJcIterModel
import SafeJITX86.Jit.XJcIterOpGlob

/-! # `xji_case` for `NEW_OBJECT` (`0x40d598`): code and the tail after `emit` -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoNoCode : List Byte :=
  [0x48, 0x8d, 0x7c, 0x24, 0x60, 0xbe, 0x40, 0x00, 0x00, 0x00, 0x89, 0x44, 0x24, 0x08, 0xe8, 0xb5,
   0xb1, 0xff, 0xff, 0x48, 0x8b, 0x54, 0x24, 0x60, 0x45, 0x31, 0xc0, 0x31, 0xf6, 0x41, 0xb9, 0x01,
   0x00, 0x00, 0x00, 0xb9, 0x89, 0x00, 0x00, 0x00, 0x03, 0x6a, 0x14, 0x89, 0xea, 0xc1, 0xe2, 0x03,
   0x52, 0xba, 0x01, 0x00, 0x00, 0x00, 0x6a, 0x03, 0x48, 0x8d, 0x7c, 0x24, 0x70, 0xe8, 0xe6, 0xb2,
   0xff, 0xff, 0x8b, 0x44, 0x24, 0x18, 0x48, 0x8b, 0x94, 0x24, 0xb0, 0x01, 0x00, 0x00, 0x48, 0x0f,
   0xbf, 0xc0, 0xc6, 0x04, 0x02, 0x00, 0x48, 0x8b, 0x94, 0x24, 0xb8, 0x01, 0x00, 0x00, 0xc7, 0x04,
   0x82, 0xff, 0xff, 0xff, 0xff, 0x8b, 0x84, 0x24, 0xa8, 0x01, 0x00, 0x00, 0x41, 0x58, 0x41, 0x59,
   0xe9, 0x13, 0xe1, 0xff, 0xff]

theorem xjo10_no_code : textCode ⊢ codeAt 0x40d598#64 xjoNoCode := textCode_code (by decide +kernel)

theorem xjo10_sx (d : Nat) (h : d < 2 ^ 15) :
    BitVec.signExtend 64 (BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.ofNat 32 d))) = BitVec.ofNat 64 d := by
  have e : BitVec.setWidth 16 (BitVec.setWidth 64 (BitVec.ofNat 32 d)) = BitVec.ofNat 16 d := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · simp [BitVec.msb_eq_decide]; omega

theorem xjo10_shl2 (d : Nat) : BitVec.ofNat 64 d <<< (2#2) = BitVec.ofNat 64 (4 * d) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem xjo10_m1 : (4294967295#32) = BitVec.ofInt 32 (-1) := by decide

section
variable [HG : HeapGS]

set_option maxHeartbeats 16000000 in
/-- `NEW_OBJECT`'s tail (`0x40d5da`–`0x40d60d`): record the result's type and source, reload the
number of guards, pop `emit`'s arguments and jump to the loop's tail. -/
theorem xjo10_no_tail {E : CoPset} {Φ : Byte → IP} {f : Regs} {S pmp : Addr} {s2 : Jit.JS} {d : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40d5da#64) (h4 : (f .GPR)[4]! = S - 16#64) (hd : d < 2 ^ 15)
    (hsd : d < s2.stype.length) :
    ⊢ □ codeAt 0x40d598#64 xjoNoCode -∗ bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 d)) -∗
      xjSt (S + 0x60#64) pmp s2 -∗ slots (S - 248#64) 31 -∗
      (∀ g', ⌜Cfg g' ∧ g' .RIP = 0x40b720#64 ∧ (g' .GPR)[4]! = S ∧
          (∀ i ∈ [3, 12, 13, 14], (g' .GPR)[i]! = (f .GPR)[i]!) ∧
          gpr32 g' 0 = BitVec.ofNat 32 s2.guards.length⌝ -∗
        bytesAt (S + 8#64) rwPerm (bytesOf 4 (BitVec.ofNat 32 d)) -∗
        xjSt (S + 0x60#64) pmp { s2 with stype := s2.stype.set d 0, ssrc := s2.ssrc.set d (-1) } -∗
        slots (S - 248#64) 31 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H8a Hst Hs31 K
  ihave ⟨%ps, %pq, Hps, Hpq, ⟨%v1, H1⟩, ⟨%v4, H4⟩, Hst⟩ := xjo10_sst (k := d) hsd $$ Hst
  rw [show S + 0x60#64 + 320#64 = S + 0x1a0#64 by bv_omega, show S + 0x60#64 + 328#64 = S + 0x1a8#64 by bv_omega]
  generalize hG4 : f .GPR = G4 at *
  xstep Hc with H8a (v := BitVec.ofNat 32 d)
  all_goals try (rw [h4, show S - 16#64 + 24#64 = S + 8#64 by bv_omega])
  all_goals try pside
  xstep Hc with Hps (v := ps)
  all_goals try (rw [h4, show S - 16#64 + 432#64 = S + 0x1a0#64 by bv_omega])
  all_goals try pside
  xstep Hc
  have hax : (f .GPR)[0]! = BitVec.ofNat 64 d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact xjo10_sx d (by omega)
  have hdx : (f .GPR)[2]! = ps := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have e6 := hgpr
  generalize hF : f .GPR = F1 at *
  xstep Hc with H1 writes (bytesOf 1 (0#8 : BitVec (8 * 1)))
  all_goals try (rw [hdx, hax])
  all_goals try pside
  have hs6 : F1[4]! = S - 16#64 := by
    rw [e6]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  xstep Hc with Hpq (v := pq)
  all_goals try (rw [hs6, show S - 16#64 + 440#64 = S + 0x1a8#64 by bv_omega])
  all_goals try pside
  have hdx : (f .GPR)[2]! = pq := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
  have hax' : (f .GPR)[0]! = BitVec.ofNat 64 d := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hax]
  have hs7 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hs6]
  have e7 := hgpr
  generalize hF2 : f .GPR = F2 at *
  have ha4 : F2[2]! + F2[0]! <<< (2#2) = pq + BitVec.ofNat 64 (4 * d) := by rw [hdx, hax', xjo10_shl2]
  rw [← ha4]
  obtain ⟨w1, hw1⟩ : ∃ w : BitVec 32, w = 0xffffffff#32 := ⟨_, rfl⟩
  xstep Hc with H4 writes (bytesOf 4 w1)
  all_goals try pside
  all_goals try (subst hw1; pside)
  rw [ha4, hw1.trans xjo10_m1]
  ihave Hst := Hst $$ Hps Hpq H1 H4
  ihave ⟨Hn, Hst⟩ := xjo5_ng $$ Hst
  rw [show S + 0x60#64 + 312#64 = S + 0x198#64 by bv_omega]
  ihave ⟨Hs29, Hs2⟩ := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).1 $$ Hs31
  ihave ⟨Hs16, Hs8⟩ := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).1 $$ Hs2
  ihave ⟨%wd, Hd⟩ := xjo5_cell $$ Hs16
  ihave ⟨%we, He⟩ := xjo5_cell $$ Hs8
  have hs8 : F2[4]! = S - 16#64 := hs7
  xstep Hc with Hn (v := BitVec.ofNat 32 s2.guards.length)
  all_goals try (rw [hs8, show S - 16#64 + 424#64 = S + 0x198#64 by bv_omega])
  all_goals try pside
  have e9 := hgpr
  have hs9 : (f .GPR)[4]! = S - 16#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hs8]
  generalize hF3 : f .GPR = F3 at *
  xstep Hc with Hd (v := wd)
  all_goals try (rw [hs9])
  all_goals try pside
  have eP := hgpr
  have hs10 : (f .GPR)[4]! = S - 8#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs9]; bv_omega
  generalize hF4 : f .GPR = F4 at *
  xstep Hc with He (v := we)
  all_goals try (rw [hs10])
  all_goals try pside
  have eQ := hgpr
  xstep Hc
  have q4 : (f .GPR)[4]! = S := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs10]; bv_omega
  have hcs : ∀ i ∈ [3, 12, 13, 14], (f .GPR)[i]! = G4[i]! := by
    intro i hi
    simp only [List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rw [hgpr, eP, e9, e7, e6]
    rcases hi with rfl | rfl | rfl | rfl <;> simp (disch := decide) only [vector_set!_getElem!_ne]
  have g0 : gpr32 f 0 = BitVec.ofNat 32 s2.guards.length := by
    simp only [gpr32]; rw [hgpr, eP, e9]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  ihave Hd := xjo5_uncell $$ Hd
  ihave He := xjo5_uncell $$ He
  ihave Hs2 := (slots_split (a := S - 16#64) (b := S - 8#64) 1 1 (by bv_omega)).2 $$ [Hd He]
  · iframe
  ihave Hs31 := (slots_split (a := S - 248#64) (b := S - 16#64) 29 2 (by bv_omega)).2 $$ [Hs29 Hs2]
  · iframe
  ihave Hst := Hst $$ Hn
  iapply K $$ %f %⟨hcfg, hrip, q4, hcs, g0⟩ H8a Hst Hs31
end
