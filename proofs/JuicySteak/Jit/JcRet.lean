import JuicySteak.Jit.JcUnopI

/-! `jit_compile`: the `RETURN` case. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The state after the code of `RETURN`, before the jump is patched. -/
def retS (n : Nat) (i : JIn) (s : JS) : JS :=
  (exec (put 0x6f#32) i (exec (put 0x513#32) i (exec (put 0xaabc23#32) i
    (exec (loadStack 10 (n : Int)) i s).2).2).2).2

theorem exec_RETURN' {pc n : Nat} (i : JIn) (s : JS) (hn : i.fc.nlocals + n < 2 ^ 20) :
    exec (genInsn pc Op.RETURN (n + 1 : Nat)) i s =
      (0, (exec (patchTo ((retS n i s).buf.length - 1) s.epilogue) i (retS n i s)).2) := by
  rw [exec_RETURN i s (by omega), exec_jumpBack, retS, ls_eq n i s hn]
  simp [exec_put, retW]
  constructor <;> rfl

variable [G : JuicyGS]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- `RETURN` (`40007284`). -/
theorem jc_ret {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc n : Nat}
    (h : JcR x y S fp fi.codeP pc Op.RETURN (n + 1)) (hfc : i.fc = fi.fc)
    (hn : fi.fc.nlocals + n < 2 ^ 20) (hl : s.buf.length + 20 < 2 ^ 28) (he : s.epilogue < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.RETURN (exec (genInsn pc Op.RETURN ((n + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0xab0#64, y, f⟩) {{ Φ }} := by
  have hn' : i.fc.nlocals + n < 2 ^ 20 := by rw [hfc]; exact hn
  rw [exec_RETURN' i s hn']
  iintro #Hc #HR #HΦ #Hfn HW K
  ihave #Hnl := fnRo_nl $$ Hfn
  unfold jcW jcX jDE; icases HW with ⟨HG, Hsl, Hsp, HPM, ⟨HDE, HEP⟩, Hfb⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have e12 : y1 12 = BitVec.ofNat 64 n := by
    subst hy1; simp [updX]; rw [h.r23]
    exact addiw_m1 (by omega)
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (k := n)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, h.r2])
    (by subst hy1; simp [updX, h.r0]) e12 (by decide) hn'
    (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [Hnl] [HG]
  · rw [hfc]; iexact Hnl
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2]
  generalize hs1 : (exec (loadStack 10 (n : Int)) i s).2 = s1
  have l1 : s1.buf.length ≤ s.buf.length + 4 ∧ s1.epilogue = s.epilogue := by
    rw [← hs1, ls_eq n i s hn']
    have := ldxCode_le A0 S1 (((i.fc.nlocals : Int) + n) * 8) (by omega) (by omega); simp; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  iapply w_put (i := i) (s := s1) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0xaabc23#32)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX]; try rfl) (by subst hy3; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  rw [g3.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
  iapply w_put (i := i) (s := (exec (put 0xaabc23#32) i s1).2) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x513#32)
    g5.r0 g5.r3 (by rw [g5.r2]; exact hS) hpm (by bv_omega) (by subst hy5; simp [updX, g4.r2])
    (by subst hy5; simp [updX, g4.r0]; try rfl) (by subst hy5; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g5.r2]; iexact HG
  iintro %y6 %hc6 HG
  have g6 := g5.clob hc6
  rw [g5.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc with HEP
  all_goals try (rw [g6.r2]; bv_omega)
  sl_step Hc
  sl_regs y7 hy7
  have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
  have e27 : y7 27 = BitVec.ofNat 64 s.epilogue := by
    subst hy7; simp [updX]; rw [sext_ofNat (by omega)]
  iapply w_put (i := i) (s := (exec (put 0x513#32) i (exec (put 0xaabc23#32) i s1).2).2) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x6f#32)
    g7.r0 g7.r3 (by rw [g7.r2]; exact hS) hpm (by bv_omega) (by subst hy7; simp [updX, g6.r2])
    (by subst hy7; simp [updX, g6.r0]; try rfl) (by subst hy7; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g7.r2]; iexact HG
  iintro %y8 %hc8 HG
  have g8 := g7.clob hc8
  rw [g7.r2]
  have hR : retS n i s = (exec (put 0x6f#32) i (exec (put 0x513#32) i (exec (put 0xaabc23#32) i s1).2).2).2 := by
    rw [retS, hs1]
  have lR : (retS n i s).buf.length = s1.buf.length + 3 := by rw [hR]; simp
  have kR : (retS n i s).pcMap = s.pcMap ∧ (retS n i s).deoptExit = s.deoptExit ∧
      (retS n i s).epilogue = s.epilogue := by
    rw [hR, ← hs1, ls_eq n i s hn']; simp
  rw [← hR]
  ihave ⟨HL, HG⟩ := gbW_len $$ HG
  sl_step Hc with HL
  all_goals try (rw [g8.r2]; done)
  all_goals try (rw [g8.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y9 hy9
  have g9 : JcB x y9 S fp pc := by subst hy9; jcb; exact g8
  ispecialize HG $$ HL
  iapply w_patch (i := i) (s := retS n i s) (j := S + 32#64) (at_ := (retS n i s).buf.length - 1)
    (t := s.epilogue) g9.r0 (by bv_omega)
    (by subst hy9; simp [updX, g8.r2])
    (by subst hy9; simp [updX]; rw [lR, sext_ofNat (by omega), show s1.buf.length + 3 = (s1.buf.length + 2) + 1 by omega, addiw_m1 (by omega)]; simp)
    (by subst hy9; simp [updX]; rw [hc8 27 (by decide), e27])
    (by omega) he (by subst hy9; simp [updX]; rfl) rfl $$ Hc [HG]
  · rw [g9.r2]; iexact HG
  iintro %y10 %hc10 HG
  have g10 := g9.clob hc10
  rw [g9.r2]
  have z18 : y10 18 = BitVec.ofNat 64 (pc + opSize Op.RETURN) := by
    rw [hc10 18 (by decide)]; subst hy9; simp [updX]; rw [hc8 18 (by decide)]; subst hy7; simp [updX]
    rw [hc6 18 (by decide)]; subst hy5; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]
    rw [hc2 18 (by decide)]; subst hy1; simp [updX]; exact h.r18
  iapply jc_tail (y := y10) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := (exec (patchTo ((retS n i s).buf.length - 1) s.epilogue) i (retS n i s)).2)
    (by simp) g10.r0 g10.r2 hS $$ Hc [HG Hsl Hsp HPM HDE HEP Hfb]
  · unfold jcW; iframe HG
    iapply jcX_of (s := s) (by simp [exec_patchTo, kR.1]) (by simp [exec_patchTo, kR.2.1])
      (by simp [exec_patchTo, kR.2.2])
    unfold jcX jDE; iframe Hsl Hsp HPM HDE HEP Hfb
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 g10 (by rw [z18]; simp) hy') HW
