import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpEm
import SafeJIT.Sep.Model.Object

/-! # `xji_case` for `CONST`: loading the constant and its type (`0x40fe0d`)

`v = fn->consts[u16]`; `r15d` is the type of `v` and `rdx` the value `LI` loads (`constVal v`),
at `0x40fe54` (both paths of `if (tag == 0xfff9)` join there). -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit

/-- The type `CONST` records for the constant `v`. -/
def xjoCT (v : BitVec 64) : Nat :=
  if v >>> 48 = 0xFFF9#64 then AT_INT else if v >>> 48 < 0xFFF9#64 then AT_DOUBLE
  else if v = V_TRUE ∨ v = V_FALSE then AT_BOOL else AT_UNKNOWN

end SafeJIT.X86.Jit

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

def xjoCstHCode : List Byte :=
  [0x41, 0x0f, 0xb7, 0x0b, 0x49, 0x8b, 0x56, 0x30, 0x48, 0x8b, 0x14, 0xca, 0x48, 0x89, 0xd1, 0x48,
   0xc1, 0xe9, 0x30, 0x48, 0x81, 0xf9, 0xf9, 0xff, 0x00, 0x00, 0x0f, 0x84, 0x13, 0x09, 0x00, 0x00,
   0x41, 0xbf, 0x02, 0x00, 0x00, 0x00, 0x48, 0x81, 0xf9, 0xf8, 0xff, 0x00, 0x00, 0x76, 0x18, 0x48,
   0xb9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x06, 0x00, 0x48, 0x01, 0xd1, 0x48, 0x83, 0xf9, 0x02,
   0x45, 0x19, 0xff, 0x41, 0x83, 0xe7, 0x03]

theorem xjo5_csth_code : textCode ⊢ codeAt 0x40fe0d#64 xjoCstHCode := textCode_code (by decide +kernel)

def xjoCstICode : List Byte :=
  [0x89, 0xd2, 0x41, 0xbf, 0x01, 0x00, 0x00, 0x00, 0x48, 0xb9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0xf9, 0xff, 0x48, 0x09, 0xca, 0xe9, 0xfa, 0xf6, 0xff, 0xff]

theorem xjo5_csti_code : textCode ⊢ codeAt 0x410740#64 xjoCstICode := textCode_code (by decide +kernel)

theorem xjo5_constsP {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ bytesQ (p + 48#64) .discard rwPerm (bytesOf 8 fi.constsP) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, H, -⟩
  rw [ptsN_eq_bytes]
  iexact H

theorem xjo5_ct_bool (v : BitVec 64) (hI : ¬ v >>> 48 = 0xFFF9#64) (hD : ¬ v >>> 48 ≤ 0xFFF8#64) :
    BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (0#32 - BitVec.setWidth 32 (BitVec.ofBool ((1688849860263936#64 + v).usubOverflow 2#64)))) &&& 3#32)) =
    BitVec.ofNat 8 (Jit.xjoCT v) := by
  unfold Jit.xjoCT
  rw [if_neg hI, if_neg (by bv_decide)]
  simp only [Jit.V_TRUE, Jit.V_FALSE, Jit.AT_BOOL, Jit.AT_UNKNOWN]
  split
  · next h => rcases h with h | h <;> subst h <;> decide
  · next h =>
    simp only [not_or] at h
    obtain ⟨h1, h2⟩ := h
    bv_decide

theorem xjo5_ct_dbl (v : BitVec 64) (hI : ¬ v >>> 48 = 0xFFF9#64) (hD : v >>> 48 ≤ 0xFFF8#64) :
    BitVec.setWidth 8 2#64 = BitVec.ofNat 8 (Jit.xjoCT v) := by
  unfold Jit.xjoCT
  rw [if_neg hI, if_pos (by bv_decide)]
  rfl

variable [HG : HeapGS]

theorem xjo5_const_w {p : Addr} {fi : FnInfo} {i : Nat} (h : i < fi.consts.length) :
    fnRo p fi ⊢ bytesQ (fi.constsP + BitVec.ofNat 64 (8 * i)) .discard rwPerm (bytesOf 8 fi.consts[i]) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, -, H, -⟩
  have e := arr_elem (dq := .discard) (p := rwPerm) fi.consts [] i fi.constsP h
  rw [List.append_nil] at e
  ihave ⟨H, -⟩ := e $$ H
  rw [ptsN_eq_bytes]
  iexact H


set_option maxHeartbeats 8000000 in
theorem xjo5_csth {E : CoPset} {Φ : Byte → IP} {f : Regs} {pm : Perm} {p : Addr} {fi : FnInfo} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40fe0d#64) (h11 : (f .GPR)[11]! = fi.codeP + BitVec.ofNat 64 (pc + 1))
    (h14 : (f .GPR)[14]! = p) (hpc : pc + 2 < fi.fc.len) (hu : fi.fc.u16 (pc + 1) < fi.consts.length) :
    ⊢ □ rtCtx pm -∗ □ fnRo p fi -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x40fe54#64 ∧
          (f' .GPR)[2]! = Jit.constVal (fi.consts.getD (fi.fc.u16 (pc + 1)) 0) ∧
          (f' .GPR)[15]!.setWidth 8 = BitVec.ofNat 8 (Jit.xjoCT (fi.consts.getD (fi.fc.u16 (pc + 1)) 0)) ∧
          ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 15 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HR #Hfn K
  ihave #Hc := (rtCtx_text.trans xjo5_csth_code) $$ HR
  ihave #Hi := (rtCtx_text.trans xjo5_csti_code) $$ HR
  ihave #Hu := xjo5_code_u16 (i := pc + 1) (by omega) $$ Hfn
  ihave #Hcp := xjo5_constsP $$ Hfn
  ihave #Hv := xjo5_const_w hu $$ Hfn
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
  generalize hv : fi.consts[fi.fc.u16 (pc + 1)] = v at *
  xstep Hc with Hu (v := BitVec.ofNat 16 (fi.fc.u16 (pc + 1)))
  all_goals try rw [h11]
  all_goals try pside
  xstep Hc with Hcp (v := fi.constsP)
  all_goals try (simp (disch := decide) only [hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self, h14])
  all_goals try pside
  have hu16 := Jit.xjo5_u16_lt fi.fc (pc + 1)
  have ha : fi.constsP + BitVec.setWidth 64 (BitVec.ofNat 16 (fi.fc.u16 (pc + 1))) <<< 3#2 =
      fi.constsP + BitVec.ofNat 64 (8 * fi.fc.u16 (pc + 1)) := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  xstep Hc with Hv (v := v)
  all_goals try (rw [ha])
  all_goals try pside
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have h48 : v >>> (48#8 &&& 63#8) = v >>> 48 := rfl
  rw [h48] at hrip hgpr
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  by_cases hI : v >>> 48 = 0xFFF9#64
  · rw [hI] at hrip
    simp at hrip
    have hx2 : gpr32 f 2 = v.setWidth 32 := by
      simp only [gpr32]; rw [hG1, e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    xstep Hi
    xstep Hi
    xstep Hi
    xstep Hi
    xstep Hi
    rw [hx2] at hgpr
    iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_⟩
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      unfold Jit.constVal; rw [if_pos hI, BitVec.or_comm]; rfl
    · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      simp [Jit.xjoCT, hI, Jit.AT_INT]
    · intro i h1 h2 h15
      rw [hgpr]
      simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2),
        vector_set!_getElem!_ne _ _ _ _ (Ne.symm h15), e1]
  · have hz : (v >>> 48 - 65529#64 == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact hI (by bv_omega)
    rw [hz] at hrip
    simp at hrip
    xstep Hc
    xstep Hc
    have hx1 : G1[1]! = v >>> 48 := by
      rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    xstep Hc
    rw [hx1] at hrip
    by_cases hD : v >>> 48 ≤ 0xFFF8#64
    · rw [if_pos (by bv_decide)] at hrip
      iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
        rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
        unfold Jit.constVal; rw [if_neg hI]
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        exact xjo5_ct_dbl v hI hD
      · intro i h1 h2 h15
        rw [hgpr]
        simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h15), e1, vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1),
          vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2)]
    · rw [if_neg (by bv_decide)] at hrip
      have hv2 : G1[2]! = v := by
        rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
      xstep Hc
      xstep Hc
      xstep Hc
      xstep Hc
      have hA : gpr32 f 15 = BitVec.setWidth 32 (BitVec.setWidth 64
          (0#32 - BitVec.setWidth 32 (BitVec.ofBool ((1688849860263936#64 + v).usubOverflow 2#64)))) := by
        simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, hv2, BitVec.sub_self]
      have e2 := hgpr
      xstep Hc
      rw [hA] at hgpr
      iapply K $$ %f %⟨hcfg, hrip, ?_, ?_, ?_⟩
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, hv2]
        unfold Jit.constVal; rw [if_neg hI]
      · rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
        exact xjo5_ct_bool v hI hD
      · intro i h1 h2 h15
        rw [hgpr]
        simp only [vector_set!_getElem!_ne _ _ _ _ (Ne.symm h15), vector_set!_getElem!_ne _ _ _ _ (Ne.symm h1), e1,
          vector_set!_getElem!_ne _ _ _ _ (Ne.symm h2)]

end SafeJIT.X86.Sep
