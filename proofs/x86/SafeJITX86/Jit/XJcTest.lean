import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XJc
import SafeJITX86.Sep.Lemmas
import SafeJITX86.Bridges

/-! # `jit_compile`'s main loop test (`0x40b78c`): `if (fn->len > pc) goto head` -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `mov (%rsp),%eax; cmp %eax,0x28(%r14); jg 0x40b650`. -/
def xjcTestCode : List Byte := [0x8b, 0x04, 0x24, 0x41, 0x39, 0x46, 0x28, 0x0f, 0x8f, 0xb7, 0xfe, 0xff, 0xff]

variable [G : EngineGS]

theorem xjc_test_code : textCode ⊢ codeAt 0x40b78c#64 xjcTestCode := textCode_code (by decide +kernel)

omit G in
theorem xjc_jg (a b : BitVec 32) (ha : a < 0x80000000#32) (hb : b < 0x80000000#32) :
    (BitVec.ofBool (a - b == 0) = 0#1 ∧ BitVec.ofBool (a - b).msb = BitVec.ofBool (a.ssubOverflow b)) ↔
      b < a := by
  bv_decide

variable [HG : HeapGS]

set_option maxRecDepth 10000 in
spec_holds xjc_test := by
  iintro #HC #Hfn Hpc K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HC
  have hcode := xjc_test_code (G := G)
  ihave #Hc := hcode $$ Ht
  obtain ⟨hcfg, h4, h14, h1⟩ := hg
  unfold fnRo
  icases Hfn with ⟨%hf, -, -, -, -, #H40, -⟩
  unfold xjcPc
  icases Hpc with ⟨Hp, Ha⟩
  generalize hG : g .GPR = G0 at *
  rw [ptsN_eq_bytes 4 S (BitVec.ofNat 32 pc)]
  xstep Hc with Hp (v := BitVec.ofNat 32 pc)
  all_goals try rw [h4]
  all_goals try first | (simpa using (huser 0 (by simp)).canonical) | (exact hdat.load4 hfit) | (have := hdat.load4 (by simpa [bytesOf] using hfit); simpa using this) | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  have t0 : gpr32 f 0 = BitVec.ofNat 32 pc := by simp [gpr32, hgpr]
  rw [ptsN_eq_bytes 4 _ (BitVec.ofNat 32 fi.fc.len)]
  xstep Hc with H40 (v := BitVec.ofNat 32 fi.fc.len)
  all_goals try rw [hgpr]
  all_goals try simp only [h14]
  all_goals try first | (simpa using (huser 0 (by simp)).canonical) | (exact hdat.load4 hfit) | (have := hdat.load4 (by simpa [bytesOf] using hfit); simpa using this) | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
  xstep Hc
  rw [t0] at hrip
  have hL := hf.1.2.1
  have g4 : (f .GPR)[4]! = S := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h4]
  have g14 : (f .GPR)[14]! = p := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h14]
  have g1 : (f .GPR)[1]! = pmp := by rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, h1]
  have hr : f .RIP = if pc < fi.fc.len then 0x40b650#64 else 0x40b799#64 := by
    rw [hrip]
    have hc := xjc_jg (BitVec.ofNat 32 fi.fc.len) (BitVec.ofNat 32 pc)
      (by rw [BitVec.lt_def]; simp; omega) (by rw [BitVec.lt_def]; simp; omega)
    have key : BitVec.ofNat 32 pc < BitVec.ofNat 32 fi.fc.len ↔ pc < fi.fc.len := by
      rw [BitVec.lt_def]; simp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    by_cases h : pc < fi.fc.len
    · rw [if_pos h, if_pos (hc.2 (key.2 h))]
    · rw [if_neg h, if_neg (mt (fun x => key.1 (hc.1 x)) h)]
  iapply K $$ %f %⟨⟨hcfg, g4, g14, g1⟩, hr⟩ [Hp Ha]
  isplitl [Hp]
  · iexact Hp
  · iexact Ha

end SafeJIT.X86.Sep
