import SafeJIT.X86.Jit.XG.JitCompileC
import SafeJIT.X86.Bridges

/-! # `jit_compile`: passes 2 and 3

From `0x411c5a` (after the loop facts were derived from pass 1): pass 2 with installation; if
it failed, clear the loop facts and run pass 3; then free the arrays and return. -/

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [SafeJIT.Holds free_spec.Stmt] [SafeJIT.Holds memset_spec.Stmt]
  [SafeJIT.Holds compile_pass_spec.Stmt]

/-- The exit with the whole world. -/
theorem xjt_exitW {E : CoPset} {Φ : Byte → IP} {g : Regs} {Gr0 : Vector (BitVec 64) 16} {S0 ra : Addr}
    {dq : DFrac} {pm : Perm} {R lfp nfp : Addr} {n1 n2 : Nat} {b1 b2 : List Byte} (hpm : pm.r = true)
    (hcfg : Cfg g) (hrip : g .RIP = 0x411c75#64) (h4 : (g .GPR)[4]! = S0 - 40) (h5 : (g .GPR)[5]! = lfp)
    (h12 : (g .GPR)[12]! = nfp) (h14 : (g .GPR)[14]! = R) (h15 : (g .GPR)[15]! = Gr0[15]!)
    (hS : Gr0[4]! = S0) (hs : 48 ≤ S0.toNat) :
    ⊢ codeAt 0x411bc0#64 xjtCode -∗ textCode -∗ rtWorld -∗ mblock lfp n1 b1 -∗ mblock nfp n2 b2 -∗
      slots (S0 - 48) 1 -∗
      ptsN (S0 - 40) (.own 1) rwPerm 8 Gr0[3]! -∗ ptsN (S0 - 32) (.own 1) rwPerm 8 Gr0[5]! -∗
      ptsN (S0 - 24) (.own 1) rwPerm 8 Gr0[12]! -∗ ptsN (S0 - 16) (.own 1) rwPerm 8 Gr0[13]! -∗
      ptsN (S0 - 8) (.own 1) rwPerm 8 Gr0[14]! -∗ bytesQ S0 dq pm (qword ra) -∗
      (∀ f', ⌜XRet Gr0 S0 ra f' ∧ (f' .GPR)[0]! = R⌝ -∗ rtWorld -∗ slots (S0 - 48) 6 -∗
        bytesQ S0 dq pm (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht HW Hl Hn Hs P3 P5 P12 P13 P14 Hr K
  unfold rtWorld
  icases HW with ⟨%os, Hos, HS, He, HA, HR⟩
  iapply (xjt_exit hpm hcfg hrip h4 h5 h12 h14 h15 hS hs) $$ Hc Ht HA Hl Hn Hs P3 P5 P12 P13 P14 Hr
  iintro %f' %h HA Hs Hr
  iapply K $$ %f' %h [Hos HS He HA HR] Hs Hr
  iexists os; iframe

set_option maxHeartbeats 16000000 in
theorem xjt_p23 {E : CoPset} {Φ : Byte → IP} {g : Regs} {Gr0 : Vector (BitVec 64) 16} {S0 ra : Addr}
    {dq : DFrac} {pm : Perm} {nj : Nat} {pmr : Perm} {Ee : Addr} {ob : List Byte} {p : Addr} {fi : FnInfo}
    {lfp nfp : Addr} {n : Nat} {L nf : List (BitVec 64)} (hpm : pm.r = true)
    (hcfg : Cfg g) (hrip : g .RIP = 0x411c5a#64) (h3 : (g .GPR)[3]! = p) (h4 : (g .GPR)[4]! = S0 - 40)
    (h5 : (g .GPR)[5]! = lfp) (h12 : (g .GPR)[12]! = nfp) (h13 : (g .GPR)[13]! = BitVec.ofNat 64 (8 * n))
    (h15 : (g .GPR)[15]! = Gr0[15]!) (hS : Gr0[4]! = S0) (hal : S0.toNat % 16 = 8) (hsl : 8 * jcW ≤ S0.toNat)
    (hL : L.length = n) (hnf : nf.length = n) (hn : fi.fc.len = n) (hn16 : n < 2 ^ 16) (hnj : nj ≤ 1000) :
    ⊢ □ rtCtx pmr -∗ □ Φ 1 -∗ □ vmRo Ee ob -∗ □ objAt p (.fn fi) -∗ codeAt 0x411bc0#64 xjtCode -∗
      slots (S0 - 48 - BitVec.ofNat 64 (8 * (jcW - 16))) (jcW - 16) -∗ slots (S0 - 48) 1 -∗
      ptsN (S0 - 40) (.own 1) rwPerm 8 Gr0[3]! -∗ ptsN (S0 - 32) (.own 1) rwPerm 8 Gr0[5]! -∗
      ptsN (S0 - 24) (.own 1) rwPerm 8 Gr0[12]! -∗ ptsN (S0 - 16) (.own 1) rwPerm 8 Gr0[13]! -∗
      ptsN (S0 - 8) (.own 1) rwPerm 8 Gr0[14]! -∗
      rtWorld -∗ globalsInv -∗ joinSt nj -∗
      mblock lfp (8 * L.length) (wordsBytes L) -∗ mblock nfp (8 * nf.length) (wordsBytes nf) -∗
      bytesQ S0 dq pm (qword ra) -∗
      (∀ f', ⌜XRet Gr0 S0 ra f'⌝ -∗ jitOk (J := x86Jit) p fi (f' .GPR)[0]! -∗
        slots (S0 - 48 - BitVec.ofNat 64 (8 * (jcW - 16))) (jcW - 16) -∗ slots (S0 - 48) 6 -∗
        rtWorld -∗ globalsInv -∗ joinSt nj -∗ bytesQ S0 dq pm (qword ra) -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #HC #HΦ #Hvm #Ho #Hc Hs H1 P3 P5 P12 P13 P14 HW Hg Hj Hl Hn Hr K
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pmr) $$ HC
  generalize hG : g .GPR = Gr at *
  ihave ⟨⟨%w0, H0⟩, -⟩ := slots_succ.1 $$ H1
  -- mov $1,%ecx; mov %r12,%rdx; mov %rbp,%rsi; mov %rbx,%rdi; call compile_pass
  xstep Hc
  xstep Hc
  xstep Hc
  xstep Hc
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x411c6d#64 := ⟨_, rfl⟩
  have hs1 : G1[4]! - 8 = S0 - 48 := by rw [e1]; xjts; rw [h4]; bv_omega
  rw [ptsN_eq_bytes 8 _ w0]
  xstep Hc with H0 writes (bytesOf 8 ra1)
  all_goals try (rw [hs1])
  all_goals try (subst hra1; mside)
  iapply (xjt_cp (S := S0) (ra := ra1) (lf := L) (nf := nf) (inst := true) (pm := pmr) hcfg hrip
    (by rw [hgpr]; xjts; exact hs1) hal hsl (by rw [hgpr, e1]; xjts; exact h3)
    (by rw [hgpr, e1]; xjts; exact h5) (by rw [hgpr, e1]; xjts; exact h12)
    (by rw [hgpr, e1]; xjts; rfl) (by omega) (by omega) hnj) $$ HC HΦ Hvm Ho Hs HW Hg Hj Hl Hn H0
  iintro %g2 %⟨hc2, hr2, h42, hk2⟩ Hok %- Hs HW Hg Hj Hl ⟨%nf', %hnf', Hn⟩ H0
  rw [hra1] at hr2
  have hk : ∀ i ∈ calleeSaved, (g2 .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hk2 i hi, hgpr, e1]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjts
  clear hk2 hgpr e1 hs1 hra1
  generalize hR : (g2 .GPR)[0]! = R at *
  generalize hG2 : g2 .GPR = G2 at *
  -- mov %rax,%r14; test %rax,%rax; je
  xstep Hc
  xstep Hc
  xstep Hc
  have hs48 : 48 ≤ S0.toNat := by unfold jcW at hsl; omega
  split at hrip
  · -- pass 2 failed: clear the loop facts and run pass 3
    rename_i hz
    iclear Hok
    clear hzf hsf hpf hcf hof hzmm
    have e1 := hgpr
    generalize hG3 : f .GPR = G3 at *
    clear hgpr
    -- mov %r13,%rdx; xor %esi,%esi; mov %rbp,%rdi; call memset
    xstep Hc
    xstep Hc
    xstep Hc
    have e2 := hgpr
    generalize hG4 : f .GPR = G4 at *
    obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x411c9e#64 := ⟨_, rfl⟩
    have hs1 : G4[4]! - 8 = S0 - 48 := by rw [e2, e1]; xjts; rw [h42]; bv_omega
    rw [ptsN_eq_bytes 8 _ ra1]
    xstep Hc with H0 writes (bytesOf 8 ra2)
    all_goals try (rw [hs1])
    all_goals try (subst hra2; mside)
    rw [hL]
    iapply (xjt_ms (S := S0) (ra := ra2) (q := lfp) (n := n) hcfg hrip (by rw [hgpr]; xjts; exact hs1)
      (by rw [hgpr, e2, e1]; xjts; rw [hk 5 (by decide)]; exact h5)
      (by rw [hgpr, e2, e1]; xjts; rw [hk 13 (by decide)]; exact h13) (by omega)) $$ Ht Hl H0
    iintro %g3 %⟨hc3, hr3, r1, r2, r7, r8, hg3⟩ Hl H0
    rw [hra2] at hr3
    have hfill : (f .GPR)[6]!.extractLsb' 0 8 = (0 : Byte) := by rw [hgpr, e2]; xjts; rfl
    rw [hfill, xjt_rep_words n 0 0 (by decide)] at *
    have k3 : (g3 .GPR)[3]! = p := by rw [hg3, hgpr, e2, e1]; xjts; rw [hk 3 (by decide)]; exact h3
    have k4 : (g3 .GPR)[4]! = S0 - 40 := by rw [hg3]; xjts
    have k5 : (g3 .GPR)[5]! = lfp := by rw [hg3, hgpr, e2, e1]; xjts; rw [hk 5 (by decide)]; exact h5
    have k12 : (g3 .GPR)[12]! = nfp := by rw [hg3, hgpr, e2, e1]; xjts; rw [hk 12 (by decide)]; exact h12
    have k15 : (g3 .GPR)[15]! = Gr0[15]! := by rw [hg3, hgpr, e2, e1]; xjts; rw [hk 15 (by decide)]; exact h15
    clear hg3 hgpr e1 e2 hs1 hfill hra2 hk hzf hsf hpf hcf hof
    generalize hG5 : g3 .GPR = G5 at *
    -- mov $1,%ecx; mov %r12,%rdx; mov %rbp,%rsi; mov %rbx,%rdi; call compile_pass
    xstep Hc
    xstep Hc
    xstep Hc
    xstep Hc
    have e1 := hgpr
    generalize hG6 : f .GPR = G6 at *
    obtain ⟨ra3, hra3⟩ : ∃ v : BitVec 64, v = 0x411cb1#64 := ⟨_, rfl⟩
    have hs1 : G6[4]! - 8 = S0 - 48 := by rw [e1]; xjts; rw [k4]; bv_omega
    rw [ptsN_eq_bytes 8 _ ra2]
    xstep Hc with H0 writes (bytesOf 8 ra3)
    all_goals try (rw [hs1])
    all_goals try (subst hra3; mside)
    rw [show 8 * n = 8 * (List.replicate n (0 : BitVec 64)).length by simp]
    iapply (xjt_cp (S := S0) (ra := ra3) (lf := List.replicate n 0) (nf := nf') (inst := true) (pm := pmr)
      hcfg hrip (by rw [hgpr]; xjts; exact hs1) hal hsl (by rw [hgpr, e1]; xjts; exact k3)
      (by rw [hgpr, e1]; xjts; exact k5) (by rw [hgpr, e1]; xjts; exact k12)
      (by rw [hgpr, e1]; xjts; rfl) (by simp; omega) (by omega) hnj) $$ HC HΦ Hvm Ho Hs HW Hg Hj Hl Hn H0
    iintro %g4 %⟨hc4, hr4, h44, hk4⟩ Hok %- Hs HW Hg Hj Hl ⟨%nf'', %-, Hn⟩ H0
    rw [hra3] at hr4
    have hk : ∀ i ∈ calleeSaved, (g4 .GPR)[i]! = G5[i]! := by
      intro i hi; rw [hk4 i hi, hgpr, e1]
      simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xjts
    clear hk4 hgpr e1 hs1 hra3
    generalize hR3 : (g4 .GPR)[0]! = R3 at *
    generalize hG7 : g4 .GPR = G7 at *
    -- mov %rax,%r14; jmp
    xstep Hc
    xstep Hc
    iapply (xjt_exitW (R := R3) hpm hcfg hrip (by rw [hgpr]; xjts; exact h44)
      (by rw [hgpr]; xjts; rw [hk 5 (by decide)]; exact k5)
      (by rw [hgpr]; xjts; rw [hk 12 (by decide)]; exact k12) (by rw [hgpr]; xjts; exact hR3)
      (by rw [hgpr]; xjts; rw [hk 15 (by decide)]; exact k15) hS hs48) $$ Hc Ht HW Hl Hn [H0]
      P3 P5 P12 P13 P14 Hr
    · iapply slots_of_ptsN $$ H0
    iintro %f' %⟨hx, h0⟩ HW H1 Hr
    iapply K $$ %f' %hx [Hok] Hs H1 HW Hg Hj Hr
    rw [h0]; iexact Hok
  · -- pass 2's result
    rename_i hz
    iapply (xjt_exitW (R := R) hpm hcfg hrip (by rw [hgpr]; xjts; exact h42)
      (by rw [hgpr]; xjts; rw [hk 5 (by decide)]; exact h5)
      (by rw [hgpr]; xjts; rw [hk 12 (by decide)]; exact h12) (by rw [hgpr]; xjts; exact hR)
      (by rw [hgpr]; xjts; rw [hk 15 (by decide)]; exact h15) hS hs48) $$ Hc Ht HW Hl Hn [H0]
      P3 P5 P12 P13 P14 Hr
    · iapply slots_of_ptsN $$ H0
    iintro %f' %⟨hx, h0⟩ HW H1 Hr
    iapply K $$ %f' %hx [Hok] Hs H1 HW Hg Hj Hr
    rw [h0]; iexact Hok

end SafeJIT.X86.Sep
