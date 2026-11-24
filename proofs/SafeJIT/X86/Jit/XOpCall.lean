import SafeJIT.X86.Jit.XCall
import SafeJIT.X86.Jit.XOpJmp
import SafeJIT.X86.Jit.XBinGen

set_option linter.unusedSectionVars false

/-! # x86 JIT: helper calls with general pre- and postconditions

`xo_wp_callR` generalizes `xwp_rtCall` (`Jit/Intf/XCall.lean`): the helper's postcondition `Q2`
need not be a valid value in `rax`. `xo_wp_call` is the bare `call [helpers + 8h]` (after the
spills, `xwp_spill`), with the native stack, its return-address slot, the world and the join
state passed explicitly (so callers may lend more of the JIT code's resources, e.g. VM stack
words); it keeps the callee-saved registers (the pinned ones and the register locals). -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open SafeJIT.X86
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]

/-- **A call of the runtime helper `h`** (the `call` after the spills) with explicit borrowed
resources. -/
theorem xo_wp_call {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {n h W : Nat} {Q : IP} {Q2 : Regs → IP}
    (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + 7))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + 7)) (.own 1) rwPerm (g .GPR) (fun f' => iprop(
          Q2 f' ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗ joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hr : XPin ε f) (hrip : f .RIP = jpc ε.B n) (hs : JSeg (compile ε.i).buf n (xjCallB h)) :
    ⊢ xjCtx ε Φ -∗ Q -∗ slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗
      rtWorld -∗ joinSt ε.nj -∗
      ▷ (∀ f', ⌜XPin ε f' ∧ (∀ r ∈ calleeSaved, (f' .GPR)[r]! = (f .GPR)[r]!) ∧
          f' .RIP = jpc ε.B (n + 7)⌝ -∗ Q2 f' -∗
        slots (ε.sp - 64#64 - BitVec.ofNat 64 (8 * W)) W -∗ slots (ε.sp - 64#64) 1 -∗ rtWorld -∗
        joinSt ε.nj -∗ WP (AExpr.run f') @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  unfold xjCtx
  iintro ⟨%hc, #Hc, -, #HC, #HΦ, -⟩ HQ Hl Hra HW HJ K
  obtain ⟨-, hfit, -, -, -, -, h16, hk, hnj, -, -⟩ := hc
  ihave ⟨%hpm, #Ht⟩ := xj_rtCtx_helper h hh $$ HC
  have h4 : (f .GPR)[4]! = ε.sp - 56#64 := hr.2.1
  have e64 : (f .GPR)[4]! - 8 = ε.sp - 64#64 := by rw [h4]; bv_omega
  ihave ⟨⟨%w, Hra⟩, -⟩ := slots_succ.1 $$ Hra
  ihave Hra : bytesAt ((f .GPR)[4]! - 8) rwPerm (qword w) $$ [Hra]
  · rw [e64]; iapply xj_pts_qword.1 $$ Hra
  iapply (wp_jcall (v := xjHelperFn h) (w := w) hh hs hfit hr.1 hrip hpm) $$ Hc Ht Hra
  iintro !> Hra %g %hg
  obtain ⟨hgc, hgr, hgg, -⟩ := hg
  have hgg' : g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) := by rw [hgg, e64]; rfl
  have hg4 : (g .GPR)[4]! = ε.sp - 64#64 := by
    rw [hgg']; exact vector_set!_getElem!_self _ _ _ (by decide)
  iapply (hspec g hgc hgr hgg' (by rw [hg4]; bv_omega) (by rw [hg4]; bv_omega) hnj)
    $$ HC HΦ HQ [Hl] HW HJ [Hra]
  · rw [hg4]; iexact Hl
  · rw [hg4, ← e64]; iexact Hra
  iintro %f' %hret ⟨HQ2, Hl, HW, HJ⟩ Hra
  obtain ⟨hc', hrip', hsp', hcs⟩ := hret
  have hcs' : ∀ i ∈ calleeSaved, (f' .GPR)[i]! = (f .GPR)[i]! := fun i hi => by
    rw [hcs i hi, hgg']
    exact vector_set!_getElem!_ne _ _ _ _ (by simp [calleeSaved] at hi; simp only [RSP]; omega)
  have hr' : XPin ε f' := by
    obtain ⟨-, -, h3, h5⟩ := hr
    refine ⟨hc', ?_, ?_, ?_⟩
    · show (f' .GPR)[4]! = _; rw [hsp', hg4]; bv_omega
    · rw [← h3]; exact hcs' 3 (by decide)
    · rw [← h5]; exact hcs' 5 (by decide)
  iapply K $$ %f' %⟨hr', hcs', hrip'⟩ HQ2 [Hl] [Hra] HW HJ
  · rw [hg4]; iexact Hl
  · iapply (slots_of_ptsN (w := jpc ε.B (n + 7)))
    rw [← hg4]; iapply xj_pts_qword.2 $$ Hra

/-- **`callHelper h`** (spills and call) with a general postcondition `Q2`, borrowing from the JIT
code's resources. -/
theorem xo_wp_callR {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {n h W : Nat}
    {Q : IP} {Q2 : Regs → IP} (hh : h < 11) (hW : W + 8 ≤ xjW ε)
    (hspec : ∀ g : Regs, Cfg g → g .RIP = xjHelperFn h → g .GPR = (f .GPR).set! RSP (ε.sp - 64#64) →
      (g .GPR)[4]!.toNat % 16 = 8 → 8 * W ≤ (g .GPR)[4]!.toNat → ε.nj ≤ 1000 →
      ⊢ □ rtCtx ε.pm -∗ □ Φ 1 -∗ Q -∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W -∗ rtWorld -∗
        joinSt ε.nj -∗ bytesQ (g .GPR)[4]! (.own 1) rwPerm (qword (jpc ε.B (n + (xjHelperB ε.i h).length))) -∗
        retK ε.msk Φ (g .GPR)[4]! (jpc ε.B (n + (xjHelperB ε.i h).length)) (.own 1) rwPerm (g .GPR)
          (fun f' => iprop(Q2 f' ∗ slots ((g .GPR)[4]! - BitVec.ofNat 64 (8 * W)) W ∗ rtWorld ∗
            joinSt ε.nj)) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; ε.msk {{ Φ }})
    (hr : XRegsOk ε f ls) (hls : ls.length = ε.i.fc.nlocals) (hrip : f .RIP = jpc ε.B n)
    (hs : JSeg (compile ε.i).buf n (xjHelperB ε.i h)) :
    ⊢ xjCtx ε Φ -∗ Q -∗ xjRes ε Φ ls st -∗
      ▷ (∀ f', ⌜XRegsOk ε f' ls ∧ (∀ r ∈ calleeSaved, (f' .GPR)[r]! = (f .GPR)[r]!) ∧
          f' .RIP = jpc ε.B (n + (xjHelperB ε.i h).length)⌝ -∗ Q2 f' -∗ xjRes ε Φ ls st -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; ε.msk {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }} := by
  iintro #Hx HQ R K
  have eL : n + (xjHelperB ε.i h).length = n + (spillB 0 (xjNl ε.i)).length + 7 := by
    simp [xjHelperB]; omega
  iapply (xwp_spill hr hls hrip hs.left) $$ Hx R
  iintro %f1 %hf1 R #Hl
  obtain ⟨hcf1, hrip1, hg1, -⟩ := hf1
  have hp1 : XPin ε f1 := ⟨hcf1, by rw [hg1]; exact hr.1.2.1, by rw [hg1]; exact hr.1.2.2.1,
    by rw [hg1]; exact hr.1.2.2.2⟩
  have hspec' := hspec
  rw [eL] at hspec'
  ihave ⟨Hl', Hra, HW, HJ, Hb⟩ := xjRes_rt hW $$ R
  iapply (xo_wp_call (Q2 := Q2) hh hW (by rw [hg1]; exact hspec') hp1 hrip1 hs.right) $$ Hx HQ Hl' Hra HW HJ
  iintro !> %f' %⟨hp', hcs, hrip'⟩ HQ2 Hl' Hra HW HJ
  have hcs' : ∀ r ∈ calleeSaved, (f' .GPR)[r]! = (f .GPR)[r]! := fun r hr' => by rw [hcs r hr', hg1]
  iapply K $$ %f' %⟨⟨hp', hr.2.agree fun r h1 h2 => hcs' r (by simp [calleeSaved]; omega)⟩, hcs',
    by rw [hrip', eL]⟩ HQ2
  unfold xjRes
  iexists ls
  isplitl []; · ipureintro; exact ⟨rfl, fun _ _ => rfl⟩
  isplitr []
  · iapply Hb $$ Hl' Hra HW HJ
  · iexact Hl

end

end SafeJIT.X86.Jit
