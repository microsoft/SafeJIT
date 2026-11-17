import SafeJITX86.Jit.XPro
import SafeJITX86.Jit.XPcMap
import SafeJITX86.Sep.Intf.JitEntry
import SafeJITX86.Sep.BignumLemmas
import SafeJITX86.Sep.Text

/-! # Entering x86 JIT code: `jit_has_entry` and `jit_enter`

`jit_has_entry(jc, pc)` (`0x40ddb0`) tests the sign of `jc->pc_map[pc]`; `jit_enter(jc, fr, pc)`
(`0x40ddc0`) tail-jumps to the prologue with `rdi = fr` and `rsi = jc->mem + jc->pc_map[pc]`. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86

def xjHasEntryCode : List Byte :=
  [0x48, 0x8b, 0x47, 0x10, 0x48, 0x63, 0xf6, 0x8b, 0x04, 0xb0, 0xf7, 0xd0, 0xc1, 0xe8, 0x1f, 0xc3]
def xjEnterCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0x63, 0xd2, 0x48, 0x89, 0xf7, 0x48, 0x8b, 0x08, 0x48, 0x8b, 0x40, 0x10,
   0x48, 0x63, 0x34, 0x90, 0x48, 0x01, 0xce, 0xff, 0xe1]

section
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
variable [G : EngineGS]

theorem xj_has_entry_code : textCode ⊢ codeAt 0x40ddb0#64 xjHasEntryCode := textCode_code (by decide +kernel)
theorem xj_enter_code : textCode ⊢ codeAt 0x40ddc0#64 xjEnterCode := textCode_code (by decide +kernel)

/-- The `pc_map` address of `pc` as `jit_has_entry`/`jit_enter` compute it. -/
theorem xj_pm_addr (pmA : Addr) {pc : Nat} (h : pc < 2 ^ 31) :
    pmA + BitVec.signExtend 64 ((BitVec.ofNat 64 pc).setWidth 32) <<< 2#2 = pmA + BitVec.ofNat 64 (4 * pc) := by
  congr 1
  have e : BitVec.signExtend 64 ((BitVec.ofNat 64 pc).setWidth 32) = BitVec.ofNat 64 pc := by
    have hm : ((BitVec.ofNat 64 pc).setWidth 32).msb = false := by
      rw [BitVec.msb_eq_decide]; simp; omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false hm]
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e, shl2_ofNat (by omega)]

set_option maxHeartbeats 4000000 in
/-- **`jit_has_entry(jc, pc)`**, for any JIT model: nonzero in `al` only at an entry. -/
theorem xjit_has_entry [J : JitModel] {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {p : Addr} {fi : FnInfo} {pc : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = 0x40ddb0#64) (hpr' : pm'.r = true)
    (hpc : (f .GPR)[6]! = BitVec.ofNat 64 pc) (hl : pc < fi.fc.len) (h31 : pc < 2 ^ 31) :
    ⊢ textCode -∗ jitCode p fi (f .GPR)[7]! -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' =>
        iprop(⌜(f' .GPR)[0]!.setWidth 8 = 0⌝ ∨ jitEntry p fi (f .GPR)[7]! pc)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = Gr at *
  iintro #Ht HJ Hr K
  ihave #Hc := xj_has_entry_code $$ Ht
  have hcs := keep_refl Gr
  unfold jitCode
  icases HJ with ⟨%i, %mem, %pmA, %⟨-, hj, hpm⟩, -, #Hp, -, #Hmap⟩
  ihave #He : ptsN (pmA + BitVec.ofNat 64 (4 * pc)) .discard rwPerm 4 (J.pcMap i pc) $$ []
  · iapply Hmap; ipureintro; exact hl
  rw [ptsN_eq_bytes 8 (Gr[7]! + 16#64) pmA]
  xstep Hc with Hp (v := pmA)
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (exact hdat.load8' hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  have e1 := hgpr
  have hs6 : BitVec.signExtend 64 (gpr32 f 6) <<< 2#2 = BitVec.ofNat 64 (4 * pc) := by
    have := xj_pm_addr 0#64 h31
    simp only [gpr32]; rw [e1]; simp (disch := decide) only [vector_set!_getElem!_ne]
    rw [hpc]; simpa using this
  xstep Hc
  have e2 := hgpr
  rw [ptsN_eq_bytes 4 _ (J.pcMap i pc)]
  xstep Hc with He (v := J.pcMap i pc)
  all_goals try (rw [hs6])
  all_goals try (simpa using (huser 0 (by simp)).canonical)
  all_goals try (exact hdat.load4 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp))
  have hv0 : gpr32 f 0 = J.pcMap i pc := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    apply BitVec.eq_of_toNat_eq; simp
  have e3 := hgpr
  xstep Hc
  have hv1 : gpr32 f 0 = ~~~(J.pcMap i pc) := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [hv0]; apply BitVec.eq_of_toNat_eq; simp
  have e4 := hgpr
  xstep Hc
  have hv2 : (f .GPR)[0]!.setWidth 8 = (~~~(J.pcMap i pc) >>> 31#8).setWidth 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
    rw [hv1]; apply BitVec.eq_of_toNat_eq; simp
    have := (J.pcMap i pc).isLt
    have h1 : (4294967295 - (J.pcMap i pc).toNat) >>> 31 < 256 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [Nat.mod_eq_of_lt (show 4294967295 - (J.pcMap i pc).toNat < 18446744073709551616 by omega)]
    try rw [Nat.mod_eq_of_lt h1]
  have e5 := hgpr
  have h4 : (f .GPR)[4]! = Gr[4]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  have hcs : Keep Gr (f .GPR) := by
    rw [hgpr]; repeat (first | refine keep_set _ ?_ | exact keep_refl _)
  clear e1 e2 e3 e4
  generalize hG1 : f .GPR = G1 at *
  rw [← h4]
  xstep Hc with Hr (v := ra)
  · exact hdat.load8 hfit
  · simpa using hdat.readable hfit hpr' (n := 8) (off := 0) (by simp [Sep.qword])
  iapply K $$ %f %(by xret_k) [] Hr
  have hr0 : (f .GPR)[0]!.setWidth 8 = (~~~(J.pcMap i pc) >>> 31#8).setWidth 8 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact hv2
  simp only []
  generalize J.pcMap i pc = v at *
  by_cases hv : 0 ≤ v.toInt
  · iright; unfold jitEntry; iexists pmA, v
    rw [ptsN_eq_bytes, ptsN_eq_bytes]
    isplitr; · iexact Hp
    isplitr; · iexact He
    ipureintro; exact ⟨hj, hpm, hv⟩
  · ileft; ipureintro
    have hm : v.msb = true := by
      rw [BitVec.msb_eq_toInt]; simp; omega
    rw [hr0]; apply BitVec.eq_of_getElem_eq; intro j hj8
    simp [BitVec.msb_eq_getLsbD_last] at hm ⊢
    rcases j with _ | j
    · simpa using hm
    · intro h; omega
