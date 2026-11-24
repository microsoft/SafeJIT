/-
`lex` (`0x401430`): the prologue saves six registers and loads the lexer's position and line,
then the blank and comment skipping of `SafeJIT.X86.Sep.CompLexSkip` takes over.
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompLexSkip
import SafeJIT.X86.Sep.Intf.CompLex

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xmalloc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strtod_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strtoull_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.strncmp_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.strlen_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
spec_holds lex_spec := by
  replace hrip : f .RIP = 0x401430#64 := hrip
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ #Hsrc Hs HT HV HW HL Hra K
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, #Ht, #Hro, -⟩
  ihave #Hc := lex_code $$ Ht
  ihave ⟨Hs, Hs6⟩ := (slots_split (a := G0[4]! - 1888) (b := G0[4]! - 48) 230 6 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs, Hs5⟩ := (slots_split (a := G0[4]! - 1888) (b := G0[4]! - 88) 225 5 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w1, H1⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w2, H2⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w3, H3⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w4, H4⟩, Hs6⟩ := slots_succ.1 $$ Hs6
  ihave ⟨⟨%w5, H5⟩, -⟩ := slots_succ.1 $$ Hs6
  have a40 : G0[4]! - (48 : Addr) + (8 : Addr) = G0[4]! - (40 : Addr) := by bv_omega
  have a32 : G0[4]! - (40 : Addr) + (8 : Addr) = G0[4]! - (32 : Addr) := by bv_omega
  have a24 : G0[4]! - (32 : Addr) + (8 : Addr) = G0[4]! - (24 : Addr) := by bv_omega
  have a16 : G0[4]! - (24 : Addr) + (8 : Addr) = G0[4]! - (16 : Addr) := by bv_omega
  have a8 : G0[4]! - (16 : Addr) + (8 : Addr) = G0[4]! - (8 : Addr) := by bv_omega
  rw [a40, a32, a24, a16, a8]
  rw [ptsN_eq_bytes 8 (G0[4]! - 8) w5]
  xstep Hc with H5 writes (bytesOf 8 G0[15]!)
  all_goals try mside
  have b16 : G0[4]! - (8 : Addr) - (8 : Addr) = G0[4]! - (16 : Addr) := by bv_omega
  have b24 : G0[4]! - (8 : Addr) - (8 : Addr) - (8 : Addr) = G0[4]! - (24 : Addr) := by bv_omega
  have b32 : G0[4]! - (8 : Addr) - (8 : Addr) - (8 : Addr) - (8 : Addr) = G0[4]! - (32 : Addr) := by
    bv_omega
  have b40 : G0[4]! - (8 : Addr) - (8 : Addr) - (8 : Addr) - (8 : Addr) - (8 : Addr) =
      G0[4]! - (40 : Addr) := by bv_omega
  have b48 : G0[4]! - (8 : Addr) - (8 : Addr) - (8 : Addr) - (8 : Addr) - (8 : Addr) - (8 : Addr) =
      G0[4]! - (48 : Addr) := by bv_omega
  rw [ptsN_eq_bytes 8 (G0[4]! - 16) w4]
  xstep Hc with H4 writes (bytesOf 8 G0[14]!)
  all_goals try (rw [b16])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (G0[4]! - 24) w3]
  xstep Hc with H3 writes (bytesOf 8 G0[13]!)
  all_goals try (rw [b24])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (G0[4]! - 32) w2]
  xstep Hc with H2 writes (bytesOf 8 G0[12]!)
  all_goals try (rw [b32])
  all_goals try mside
  xstep Hc
  rw [ptsN_eq_bytes 8 (G0[4]! - 40) w1]
  xstep Hc with H1 writes (bytesOf 8 G0[5]!)
  all_goals try (rw [b40])
  all_goals try mside
  rw [ptsN_eq_bytes 8 (G0[4]! - 48) w0]
  xstep Hc with H0 writes (bytesOf 8 G0[3]!)
  all_goals try (rw [b48])
  all_goals try mside
  xstep Hc
  have e0 := hgpr
  have g6 : (f .GPR)[6]! = G0[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]
  iunfold lxAt at HL
  icases HL with ⟨%hol, Hpos, Hln⟩
  rw [ptsN_eq_bytes 8 (G0[6]! + 8#64)]
  xstep Hc with Hpos (v := src + BitVec.ofNat 64 o)
  all_goals try rw [g6]
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.lxLoad8 hfit)
  all_goals try (simpa using hdat.readable hfit rfl (n := 8) (off := 0) (by simp))
  have e1 := hgpr
  have g6' : (f .GPR)[6]! = G0[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, e0]
  rw [ptsN_eq_bytes 4 (G0[6]! + 24#64)]
  xstep Hc with Hln (v := ln)
  all_goals try rw [g6']
  all_goals try (exact (user_canonical0 (by simp) huser))
  all_goals try (exact hdat.load4 hfit)
  all_goals try (exact hdat.readable4 hfit rfl)
  have e2 := hgpr
  have g5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, e1]
  ihave Hs' := lx_cstr $$ Hsrc
  xstep Hc with Hs' (v := (bs ++ [0]).getD o 0)
  all_goals try (simp (disch := decide) only [BitVec.add_zero]; rw [g5])
  all_goals try rw [BitVec.add_zero, g5]
  all_goals try rw [g5]
  all_goals try rw [BitVec.add_zero]
  all_goals try exact (huser o (by simp; omega)).canonical
  all_goals try exact hdat.load1 (by simp; omega)
  all_goals try exact hdat.readable hfit rfl (by simp; omega)
  iclear Hs'
  have hP : LInv G0 (f .GPR) := by
    constructor <;> rw [hgpr] <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self] <;> bv_omega
  have h3 : BitVec.setWidth 8 (f .GPR)[3]! = (bs ++ [0]).getD o 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; bv_decide
  have h5 : (f .GPR)[5]! = src + BitVec.ofNat 64 o := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have h13 : gpr32 f 13 = ln := by
    simp only [gpr32]; rw [hgpr]
    simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, lx_sw32]
  ihave H0 := ptsN_of_bytes $$ H0
  ihave H1 := ptsN_of_bytes $$ H1
  ihave H2 := ptsN_of_bytes $$ H2
  ihave H3 := ptsN_of_bytes $$ H3
  ihave H4 := ptsN_of_bytes $$ H4
  ihave H5 := ptsN_of_bytes $$ H5
  ihave Hpos := ptsN_of_bytes $$ Hpos
  ihave Hln := ptsN_of_bytes $$ Hln
  ihave HF : lxFr E Φ ra dq' pm' fa src bs G0 $$ [H0 H1 H2 H3 H4 H5 Hs5 Hs Hra K]
  · unfold lxFr; iframe H0 H1 H2 H3 H4 H5 Hs5 Hs Hra; iexact K
  ihave HL : lxAt G0[6]! src bs o ln $$ [Hpos Hln]
  · iunfold lxAt; isplitr [Hpos Hln]
    · ipureintro; exact hol
    isplitl [Hpos]
    · iexact Hpos
    · iexact Hln
  have hal' : G0[4]!.toNat % 16 = 8 := hal
  have hsl' : 1896 ≤ G0[4]!.toNat := hsl
  iapply ((lx_all hpr' hal' hsl' hbs (bs.length + 1) o (by omega)).2.2 f ln hcfg hrip hP hol h3 h5 h13)
    $$ Hc HC HΦ Hsrc HF HT HV HW HL

end

end SafeJIT.X86.Sep
