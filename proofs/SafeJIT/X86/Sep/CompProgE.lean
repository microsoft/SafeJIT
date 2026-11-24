/-
`compile_program` (`0x404c90`): after the second `lex` (`0x404dd1`): the next token's copy,
`cur_line`, and into the main loop or straight to the end; and the whole `lex`-to-end part from
`0x404d87`.
-/
import SafeJIT.X86.Sep.CompProgD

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
variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
  {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr}
  {bs : List Byte} {G0 : Vector (BitVec 64) 16}
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.lex_spec.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 64000000 in
/-- `0x404dd1`: copy the second token to `c->peek`, set `cur_line`, load the nesting (`0`) and
test the current token for the end of the input. -/
theorem xcp_cp2 (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * cpW ≤ G0[4]!.toNat) {tk1 tk2 : Tok}
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404dd1#64)
    (h4 : (f .GPR)[4]! = G0[4]! - 24936) (hG : XcpG G0 (f .GPR)) :
    ⊢ codeAt 0x404c90#64 xcpCode -∗ tokAtX (G0[4]! - 24936) src bs tk2 -∗
      tokAtX (xcpC G0 + 32#64) src bs tk1 -∗ tokW (xcpC G0 + 80#64) -∗ cpVarsF fa -∗
      nestAt (xcpC G0) 0 -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ (f' .RIP = 0x404e18#64 ∨ f' .RIP = 0x404e4c#64) ∧
          (f' .GPR)[4]! = G0[4]! - 24936 ∧ (f' .GPR)[0]! = 0 ∧ XcpG G0 (f' .GPR)⌝ -∗
        slots (G0[4]! - 24936) 6 -∗ tokAtX (xcpC G0 + 32#64) src bs tk1 -∗
        tokAtX (xcpC G0 + 80#64) src bs tk2 -∗ cpVarsF fa -∗ nestAt (xcpC G0) 0 -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HT T1 T2 HV HN K
  have hc : cpW = 2000000 := rfl
  rw [hc] at hsl
  generalize hG' : f .GPR = Gr at *
  ihave ⟨%L, %hL, B, W⟩ := tkX_open $$ HT
  ihave ⟨%v0, %v1, %v2, %hv, C0, C1, C2⟩ := blk_open hL $$ B
  ihave ⟨%L2, %hL2, B2⟩ := tokW_open $$ T2
  ihave ⟨%x0, %x1, %x2, -, E0, E1, E2⟩ := blk_open hL2 $$ B2
  ihave ⟨%hb1, K1, P1, X1, N1, Li1, M1, S1, Q1, P21, #D1⟩ := tokAtX_eq.1 $$ T1
  rw [show xcpC G0 + 32#64 + 20#64 = xcpC G0 + 52#64 by bv_omega,
    ptsN_eq_bytes 4 (xcpC G0 + 52#64), ptsN_eq_bytes 4 (xcpC G0 + 32#64)]
  unfold nestAt
  rw [ptsN_eq_bytes 4 (xcpC G0 + 136#64)]
  xstep Hc with Li1 (v := tk1.line)
  all_goals try (rw [show Gr[4]! + 100#64 = xcpC G0 + 52#64 by rw [h4]; bv_omega])
  all_goals try pside4
  have r0 := hgpr
  xstep Hc with C0 (v := v0)
  all_goals try qside h4
  xstep Hc with C1 (v := v1)
  all_goals try qside h4
  xstep Hc with C2 (v := v2)
  all_goals try qside h4
  have hz : ∀ i, i < 3 → (f .ZMM)[i + 3]!.extractLsb' 0 128 = [v0, v1, v2][i]! := by
    intro i hi; rw [hzmm]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self,
        tk_setXmm_lo] <;> rfl
  have hz0 := hz 0 (by decide); have hz1 := hz 1 (by decide); have hz2 := hz 2 (by decide)
  clear hz hzmm
  xstep Hc with K1 (v := tk1.kind)
  all_goals try (rw [show Gr[4]! + 80#64 = xcpC G0 + 32#64 by rw [h4]; bv_omega])
  all_goals try pside4
  have r1 := hgpr
  iunfold cpVarsF at HV
  icases HV with ⟨Hfn, ⟨%w, Hcl⟩, HJ0⟩
  rw [ptsN_eq_bytes 4 (&cur_line#64)]
  have e0 : gpr32 f 0 = tk1.line := by
    simp only [gpr32]; rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne,
      vector_set!_getElem!_self]
    bv_decide
  xstep Hc with Hcl writes (bytesOf 4 tk1.line)
  all_goals try (simp only [e0])
  all_goals try (simp only [lx_curl] at *)
  all_goals first
    | (simpa using (huser 0 (by simp [bytesOf])).canonical)
    | (simpa using hdat.readable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simpa using hdat.writable hfit rfl (n := 4) (off := 0) (by simp [bytesOf]))
    | (simp only [bytesOf_length]; exact writes_store _)
    | exact hdat.store (n := 4) (by simp [bytesOf]) (by decide) _
    | skip
  ihave Hcl := ptsN_of_bytes $$ Hcl
  ihave HV : cpVarsF fa $$ [Hfn Hcl HJ0]
  · iunfold cpVarsF; iframe Hfn HJ0; iexists _; iexact Hcl
  have g4 : (f .GPR)[4]! = G0[4]! - 24936 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  xstep Hc with E0 writes (bytesOf 16 v0)
  all_goals try (erw [hz0])
  all_goals try (first | exact xcp_al hal h4 _ (by decide) | qside h4)
  xstep Hc with HN (v := BitVec.ofNat 32 0)
  all_goals try (rw [show Gr[4]! + 184#64 = xcpC G0 + 136#64 by rw [h4]; bv_omega])
  all_goals try pside4
  have g4' : (f .GPR)[4]! = G0[4]! - 24936 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h4
  have g0 : (f .GPR)[0]! = 0 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; rfl
  have gG : XcpG G0 (f .GPR) := by
    rw [hgpr]; repeat (first | exact hG | refine XcpG.set ?_ (by decide) _)
  clear r0 r1 e0
  generalize hG2 : f .GPR = G2 at *
  xstep Hc with E1 writes (bytesOf 16 v1)
  all_goals try (erw [hz1])
  all_goals try (first | exact xcp_al hal g4' _ (by decide) | qside g4')
  xstep Hc with E2 writes (bytesOf 16 v2)
  all_goals try (erw [hz2])
  all_goals try (first | exact xcp_al hal g4' _ (by decide) | qside g4')
  ihave B := blk_close $$ [E0 E1 E2]
  · isplitl [E0]; iexact E0; isplitl [E1]; iexact E1; iexact E2
  rw [← hv]
  ispecialize W $$ %(xcpC G0 + 80#64) B
  ihave B := blk_close $$ [C0 C1 C2]
  · isplitl [C0]; iexact C0; isplitl [C1]; iexact C1; iexact C2
  rw [← hv]
  ihave Ht := tokW_close hL $$ B
  ihave Ht := (slots_tokW _).2 $$ Ht
  ihave K1 := ptsN_of_bytes $$ K1
  ihave Li1 := ptsN_of_bytes $$ Li1
  rw [show xcpC G0 + 52#64 = xcpC G0 + 32#64 + 20#64 by bv_omega]
  ihave T1 := tkX_close hb1 $$ K1 P1 X1 N1 Li1 M1 S1 Q1 P21 D1
  xstep Hc
  xstep Hc
  split at hrip
  · iapply K $$ %f %⟨hcfg, Or.inr hrip, by rw [hgpr]; exact g4', by rw [hgpr]; exact g0,
      by rw [hgpr]; exact gG⟩ Ht T1 W HV
    iexact HN
  · xstep Hc
    iapply K $$ %f %⟨hcfg, Or.inl hrip, by rw [hgpr]; exact g4', by rw [hgpr]; exact g0,
      by rw [hgpr]; exact gG⟩ Ht T1 W HV
    iexact HN

end

end SafeJIT.X86.Sep
