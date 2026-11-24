/-
`compile_program` (`0x404c90`): the two `lex` calls (`0x404d87`, `0x404dcc`) that prime the
current and next tokens, and the first token copy.
-/
import SafeJIT.X86.Sep.CompProgL
import SafeJIT.X86.Sep.CompTok

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section
variable {E : CoPset} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr}
  {bs : List Byte} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `call lex` at `0x404d87` or `0x404dcc` (`lex(tmp, c)`), into the scratch token at `rsp`. -/
theorem xcp_lex (hsl : 8 * cpW ≤ G0[4]!.toNat) (hal : G0[4]!.toNat % 16 = 8)
    (hbs : bs.length ≤ 2 ^ 30) {pc ret : Addr}
    (hpc : (pc = 0x404d87#64 ∧ ret = 0x404d8c#64) ∨ (pc = 0x404dcc#64 ∧ ret = 0x404dd1#64))
    {o : Nat} {ln : BitVec 32} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = pc)
    (h4 : (f .GPR)[4]! = G0[4]! - 24936) (h7 : (f .GPR)[7]! = G0[4]! - 24936)
    (h6 : (f .GPR)[6]! = xcpC G0) (hG : XcpG G0 (f .GPR)) :
    ⊢ codeAt 0x404c90#64 xcpCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗
      □ cstrQ src .discard rwPerm bs -∗ xcpLo G0 -∗ slots (G0[4]! - 24936) 6 -∗ cpVarsF fa -∗
      rtWorld -∗ lxAt (xcpC G0) src bs o ln -∗
      (∀ (f' : Regs) (o' : Nat) (ln' : BitVec 32) (tk : Tok), ⌜Cfg f' ∧ f' .RIP = ret ∧
          (f' .GPR)[4]! = G0[4]! - 24936 ∧ XcpG G0 (f' .GPR)⌝ -∗
        xcpLo G0 -∗ tokAtX (G0[4]! - 24936) src bs tk -∗ cpVarsF fa -∗ rtWorld -∗
        lxAt (xcpC G0) src bs o' ln' -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hsrc Lo H6 HV HW HL K
  have hc : cpW = 2000000 := rfl
  ihave Htw := (slots_tokW _).1 $$ H6
  ihave ⟨Hb, Hsp, S1⟩ := xcp_lo_open 236 (by rw [hc]; omega) hsl (a := G0[4]! - 24944 - 1888)
    (by bv_omega) $$ Lo
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24944) w0]
  rw [hc] at hsl
  generalize hG' : f .GPR = Gr at *
  rcases hpc with ⟨rfl, hret⟩ | ⟨rfl, hret⟩ <;>
  · xstep Hc with S0 writes (bytesOf 8 ret)
    all_goals try (rw [h4])
    all_goals try (rw [show G0[4]! - (24936 : BitVec 64) - (8 : Addr) = G0[4]! - (24944 : Addr) by
      bv_omega])
    all_goals try (subst hret; mside)
    rw [bytesOf_qword]
    have hG1 : XcpG G0 (f .GPR) := by
      rw [hgpr]; repeat (first | exact hG | refine XcpG.set ?_ (by decide) _)
    have c4 : (f .GPR)[4]! = G0[4]! - 24944 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]
      rw [h4]; bv_omega
    have c7 : (f .GPR)[7]! = G0[4]! - 24936 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h7
    have c6 : (f .GPR)[6]! = xcpC G0 := by
      rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h6
    have M := lex_spec (E := E) (Φ := Φ) (ra := ret) (dq' := .own 1) (pm' := rwPerm)
      (pm := pm) (fa := fa) (fn := fn) (src := src) (bs := bs) (o := o) (ln := ln) hcfg hrip rfl
      (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) hbs
    rw [c4, c7, c6] at M
    ihave Hsp := slots_mv (b := G0[4]! - 24944 - 1888) (by bv_omega) $$ Hsp
    iapply M $$ HC HΦ Hsrc Hsp Htw HV HW HL S0
    iintro %f2 %⟨hcfg2, hrip2, hsp2, hcs2⟩ ⟨%-, Hsp, HV, HW, %o', %ln', %tk, HL, HT⟩ S0
    have hG2 : XcpG G0 (f2 .GPR) := hG1.ret hcs2
    ihave S0 := p_slot_of_qword $$ S0
    ihave Lo := xcp_lo_close 236 (by rw [hc]; omega) (by rw [hc]; omega)
      (a := G0[4]! - 24944 - 1888) (by bv_omega) $$ Hb Hsp S0
    iapply K $$ %f2 %o' %ln' %tk %⟨hcfg2, hrip2, by rw [hsp2]; bv_omega, hG2⟩ Lo HT HV HW HL

theorem xcp_al {Gr : Vector (BitVec 64) 16} (hal : G0[4]!.toNat % 16 = 8)
    (h4 : Gr[4]! = G0[4]! - 24936) (k : Nat) (hk : k % 16 = 0) :
    BitVec.extractLsb' 0 4 (Gr[4]! + BitVec.ofNat 64 k) = 0#4 := by
  rw [h4]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_add,
    Nat.shiftRight_zero]
  have : (24936 : BitVec 64).toNat = 24936 := rfl
  omega

set_option hygiene false in
/-- Side goals of a 16-byte store to the frame (`g4` gives `rsp`). -/
macro "xcpq" : tactic => `(tactic| first
  | exact xcp_al hal g4 _ (by decide)
  | qside g4)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404d8c`: copy the first token from the scratch token to `c->peek` (left unused) and
`c->cur`, and set up `lex(tmp, c)` again. -/
theorem xcp_cp1 (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * cpW ≤ G0[4]!.toNat) {tk : Tok} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404d8c#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24936) (hG : XcpG G0 (f .GPR)) :
    ⊢ codeAt 0x404c90#64 xcpCode -∗ tokAtX (G0[4]! - 24936) src bs tk -∗
      tokW (xcpC G0 + 32#64) -∗ tokW (xcpC G0 + 80#64) -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x404dcc#64 ∧ (f' .GPR)[4]! = G0[4]! - 24936 ∧
          (f' .GPR)[7]! = G0[4]! - 24936 ∧ (f' .GPR)[6]! = xcpC G0 ∧ XcpG G0 (f' .GPR)⌝ -∗
        slots (G0[4]! - 24936) 6 -∗ tokAtX (xcpC G0 + 32#64) src bs tk -∗
        tokW (xcpC G0 + 80#64) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HT T1 T2 K
  have hc : cpW = 2000000 := rfl
  rw [hc] at hsl
  generalize hG' : f .GPR = Gr at *
  ihave ⟨%L, %hL, B, W⟩ := tkX_open $$ HT
  ihave ⟨%v0, %v1, %v2, %hv, C0, C1, C2⟩ := blk_open hL $$ B
  ihave ⟨%L1, %hL1, B1⟩ := tokW_open $$ T1
  ihave ⟨%u0, %u1, %u2, -, D0, D1, D2⟩ := blk_open hL1 $$ B1
  ihave ⟨%L2, %hL2, B2⟩ := tokW_open $$ T2
  ihave ⟨%x0, %x1, %x2, -, E0, E1, E2⟩ := blk_open hL2 $$ B2
  xstep Hc with C0 (v := v0)
  all_goals try qside h4
  have z1 := hzmm
  xstep Hc with C1 (v := v1)
  all_goals try qside h4
  have z2 := hzmm
  xstep Hc
  have r1 := hgpr
  have z3 := hzmm
  xstep Hc with C2 (v := v2)
  all_goals try qside h4
  have z4 := hzmm
  xstep Hc
  have hz : ∀ i, i < 3 → (f .ZMM)[i]!.extractLsb' 0 128 = [v2, v1, v0][i]! := by
    intro i hi; rw [hzmm]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
        tk_setXmm_lo] <;> rfl
  have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide); have hz2 := hz 2 (by decide)
  clear hz hzmm z1 z2 z3 z4
  have g4 : (f .GPR)[4]! = G0[4]! - 24936 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have g7 : (f .GPR)[7]! = G0[4]! - 24936 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
    exact h4
  have g6 : (f .GPR)[6]! = xcpC G0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rw [h4]; bv_omega
  have gG : XcpG G0 (f .GPR) := by
    rw [hgpr]; repeat (first | exact hG | refine XcpG.set ?_ (by decide) _)
  clear r1 hgpr
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with E0 writes (bytesOf 16 v0)
  all_goals try (erw [hz2])
  all_goals try xcpq
  xstep Hc with E1 writes (bytesOf 16 v1)
  all_goals try (erw [hz1])
  all_goals try xcpq
  xstep Hc with E2 writes (bytesOf 16 v2)
  all_goals try (erw [hz0])
  all_goals try xcpq
  xstep Hc with D0 writes (bytesOf 16 v0)
  all_goals try (erw [hz2])
  all_goals try xcpq
  xstep Hc with D1 writes (bytesOf 16 v1)
  all_goals try (erw [hz1])
  all_goals try xcpq
  xstep Hc with D2 writes (bytesOf 16 v2)
  all_goals try (erw [hz0])
  all_goals try xcpq
  ihave B := blk_close $$ [D0 D1 D2]
  · isplitl [D0]; iexact D0; isplitl [D1]; iexact D1; iexact D2
  rw [← hv]
  ispecialize W $$ %(xcpC G0 + 32#64) B
  ihave B2 := blk_close $$ [E0 E1 E2]
  · isplitl [E0]; iexact E0; isplitl [E1]; iexact E1; iexact E2
  ihave T2 := tokW_close (by simp) $$ B2
  ihave B := blk_close $$ [C0 C1 C2]
  · isplitl [C0]; iexact C0; isplitl [C1]; iexact C1; iexact C2
  rw [← hv]
  ihave Ht := tokW_close hL $$ B
  ihave Ht := (slots_tokW _).2 $$ Ht
  iapply K $$ %f %⟨hcfg, hrip, by rw [hgpr]; exact g4, by rw [hgpr]; exact g7,
    by rw [hgpr]; exact g6, by rw [hgpr]; exact gG⟩ Ht W T2

end

end SafeJIT.X86.Sep
