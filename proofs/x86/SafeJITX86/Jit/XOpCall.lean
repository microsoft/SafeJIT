import SafeJITX86.Jit.XCall
import SafeJITX86.Jit.XOpJmp
import SafeJITX86.Jit.XBinGen

set_option linter.unusedSectionVars false

/-! # x86 JIT: helper calls with general pre- and postconditions

`xo_wp_call` generalizes `xwp_rtCall` (`Jit/Intf/XCall.lean`): the helper's postcondition `Q2`
need not be a valid value in `rax`, and the native stack, its return-address slot, the world and
the join state are passed explicitly (so callers may lend more of the JIT code's resources, e.g.
VM stack words). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

/-- **A call of the runtime helper `h`** with explicit borrowed resources. -/
theorem xo_wp_call {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n h W : Nat} {Q : IP} {Q2 : Regs → IP}
    (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 4)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          Q2 f' ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n) (hs : JSeg (compile ε.i).buf n (xjCallB h)) :
    ⊢ xjCtx ε Φ -∗ Q -∗ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗
      rtWorld -∗ joinSt ε.nj -∗
      ▷ (∀ f', ⌜XRegsOk ε f' ∧ f' .RIP = jpc ε.B (n + 4)⌝ -∗ Q2 f' -∗
        slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ WP (AExpr.run f') @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  unfold xjCtx
  iintro ⟨%hc, #Hc, -, #HC, #HΦ, -⟩ HQ Hl Hra HW HJ K
  obtain ⟨hin, hfit, -, -, -, -, h16, hk, hnj, -, -⟩ := hc
  ihave ⟨%hpm, #Ht⟩ := xj_rtCtx_helper h hh $$ HC
  have h13 : (f .GPR)[13]! = helpersAddr := hr.2.2.2.2.2.1.trans hin.2.2.2.1
  have h4 : (f .GPR)[4]! = ε.sp - 56#64 := hr.2.1
  have e64 : (f .GPR)[4]! - 8 = ε.sp - 64#64 := by rw [h4]; bv_omega
  ihave ⟨⟨%w, Hra⟩, -⟩ := slots_succ.1 $$ Hra
  ihave Hra : bytesAt ((f .GPR)[4]! - 8) rwPerm (qword w) $$ [Hra]
  · rw [e64]; iapply xj_pts_qword.1 $$ Hra
  iapply (wp_jcall (v := xjHelperFn h) (w := w) (by omega) hs hfit hr.1 hrip hpm) $$ Hc [Ht] Hra
  · rw [h13]; iexact Ht
  iintro !> Hra %g %hg
  obtain ⟨hgc, hgr, hgg, -⟩ := hg
  have hgg' : g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) := by rw [hgg, e64]; rfl
  have hg4 : (g .GPR)[4]! = ε.sp - 64#64 := by
    rw [hgg']; exact vector_set!_getElem!_self _ _ _ (by decide)
  have hW8 : 8 * (W + 8) ≤ 8 * xjW ε := by omega
  iapply (hspec g hgc hgr hgg' (by rw [hg4]; bv_omega) (by rw [hg4]; bv_omega) hnj)
    $$ HC HΦ HQ [Hl] HW HJ [Hra]
  · rw [hg4]; iexact Hl
  · rw [hg4, ← e64]; iexact Hra
  iintro %f' %hret ⟨HQ2, Hl, HW, HJ⟩ Hra
  obtain ⟨hc', hrip', hsp', hcs⟩ := hret
  have hcs' : ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]! := fun i hi => by
    rw [hcs i hi, hgg']
    exact vector_set!_getElem!_ne _ _ _ _ (by simp [calleeSaved] at hi; simp only [RSP]; omega)
  have hr' : XRegsOk ε f' := by
    obtain ⟨-, -, h3, h5, h12, h13, h14, h15⟩ := hr
    refine ⟨hc', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (f' .GPR)[4]! = _; rw [hsp', hg4]; bv_omega
    · rw [← h3]; exact hcs' 3 (by decide)
    · rw [← h5]; exact hcs' 5 (by decide)
    · rw [← h12]; exact hcs' 12 (by decide)
    · rw [← h13]; exact hcs' 13 (by decide)
    · rw [← h14]; exact hcs' 14 (by decide)
    · rw [← h15]; exact hcs' 15 (by decide)
  iapply K $$ %f' %⟨hr', hrip'⟩ HQ2 [Hl] [Hra] HW HJ
  · rw [hg4]; iexact Hl
  · iapply (slots_of_ptsN (w := jpc ε.B (n + 4)))
    rw [← hg4]; iapply xj_pts_qword.2 $$ Hra

/-- `xo_wp_call`, borrowing from the JIT code's resources. -/
theorem xo_wp_callR {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {n h W : Nat}
    {Q : IP} {Q2 : Regs → IP} (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 4))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 4)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          Q2 f' ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hr : XRegsOk ε f) (hrip : f .RIP = jpc ε.B n) (hs : JSeg (compile ε.i).buf n (xjCallB h)) :
    ⊢ xjCtx ε Φ -∗ Q -∗ xjRes ε Φ ls st -∗
      ▷ (∀ f', ⌜XRegsOk ε f' ∧ f' .RIP = jpc ε.B (n + 4)⌝ -∗ Q2 f' -∗ xjRes ε Φ ls st -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  iintro #Hx HQ R K
  ihave ⟨Hl, Hra, HW, HJ, Hb⟩ := xjRes_rt hW $$ R
  iapply (xo_wp_call hh hW hspec hr hrip hs) $$ Hx HQ Hl Hra HW HJ
  iintro !> %f' %hf' HQ2 Hl Hra HW HJ
  iapply K $$ %f' %hf' HQ2
  iapply Hb $$ Hl Hra HW HJ

end

end SafeJIT.X86.Jit
