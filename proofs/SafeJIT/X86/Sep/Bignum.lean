import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.BignumLemmas

/-!
`strtod`'s bignum helpers (`src/libc/bignum.c`) in the separation logic: each keeps
its bignums (`bnAt`) well formed.  Only memory safety is specified.
-/
namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option linter.unusedSectionVars false

/-- The bytes of `__bn_set`, `0x408440`–`0x40845f`. -/
def bnSetCode : List Byte :=
  [0x48, 0x89, 0xf2, 0x48, 0x89, 0x37, 0xb8, 0x02, 0x00, 0x00, 0x00, 0x48, 0xc1, 0xea, 0x20, 0x75,
   0x07, 0x31, 0xc0, 0x85, 0xf6, 0x0f, 0x95, 0xc0, 0x89, 0x87, 0x00, 0x02, 0x00, 0x00, 0xc3]

variable [G : EngineGS]

theorem bn_set_code : textCode ⊢ codeAt 0x408440#64 bnSetCode := textCode_code (by decide +kernel)

set_option maxHeartbeats 4000000 in
spec_holds bn_set_spec := by
  replace hrip : f .RIP = 0x408440#64 := hrip
  generalize hG : f .GPR = Gr at *
  iintro #Ht ⟨%ha, HL, ⟨%k, %hk, HN⟩⟩ Hr K
  ihave #Hc := bn_set_code $$ Ht
  xstep Hc
  ihave ⟨⟨%w, H0⟩, HW⟩ := limbs_word (b := Gr[7]!) 0 8 (by omega) (by simp) $$ HL
  rw [ptsN_eq_bytes 8 Gr[7]! w]
  xstep Hc with H0 writes (bytesOf 8 Gr[6]!)
  wstore 8
  ihave HL := HW $$ %_ [H0]
  · rw [ptsN_eq_bytes]; iexact H0
  xstep Hc; xstep Hc; xstep Hc
  split at hrip
  · have hv : (gpr32 f 0).toNat ≤ 128 := by
      simp (disch := decide) only [gpr32, hgpr, vector_set!_getElem!_ne, vector_set!_getElem!_self]
      decide
    rw [ptsN_eq_bytes]
    xstep Hc with HN writes (bytesOf 4 (gpr32 f 0))
    wstore 4
    xret
    iapply K $$ %f %(by xret_ok) [HL HN] Hr
    iapply (bn_pack ha hv) $$ HL HN
  · xstep Hc
    xstep Hc
    have e := hgpr
    xstep Hc
    have hv : (gpr32 f 0).toNat ≤ 128 := by
      apply toNat_le128
      simp (disch := decide) only [gpr32, gprAt, hgpr, e, vector_set!_getElem!_ne,
        vector_set!_getElem!_self]
      split <;> decide
    rw [ptsN_eq_bytes]
    xstep Hc with HN writes (bytesOf 4 (gpr32 f 0))
    wstore 4
    xret
    iapply K $$ %f %(by xret_ok) [HL HN] Hr
    iapply (bn_pack ha hv) $$ HL HN
end SafeJIT.X86.Sep
