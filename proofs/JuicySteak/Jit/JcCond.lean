import JuicySteak.Jit.JcSet
import JuicySteak.Jit.JcOps
import JuicySteak.Jit.JcUnopI

/-!
# `jit_compile`: `JMP_IF_FALSE` / `JMP_IF_TRUE`
-/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem exec_bind_jtpu (m : JM Unit) (f r1 r2 t : Nat) (i : JIn) (s : JS) :
    (exec (m >>= fun _ => jumpToPcUnless f r1 r2 t) i s).2 =
      (exec (jumpToPc t) i { (exec m i s).2 with buf := (exec m i s).2.buf ++ [encB 8 r2 r1 f] }).2 := by
  simp only [exec_bind, jumpToPcUnless, exec_put]

theorem exec_cjG (f t : Nat) (i : JIn) (s : JS) :
    (exec (callHelper H_TRUTHY >>= fun _ => ANDI A0 A0 0xff >>= fun _ => jumpToPcUnless f A0 ZERO t) i s).2 =
      (exec (jumpToPc t) i
        { s with buf := s.buf ++ [0x10b3283#32] ++ [0x280e7#32] ++ [0xff57513#32] ++ [encB 8 ZERO A0 f] }).2 := by
  simp only [callHelper, exec_bind, LD, JALR, ANDI, jumpToPcUnless]
  have e2 : encI ((H_TRUTHY : Int) * 8) S6 3 T0 3 = 0x10b3283#32 := by decide
  have e3 : encI 0 T0 0 RA 103 = 164071#32 := by decide
  have e4 : encI 0xff A0 7 A0 0x13 = 0xff57513#32 := by decide
  rw [e2, e3, e4]
  simp [exec_put]

theorem cjF_cases (op : Nat) : cjF op = 0 ∨ cjF op = 1 := by
  unfold cjF; split
  · left; rfl
  · right; rfl

theorem bv64 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  · rintro rfl; rfl

variable [G : JuicyGS]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The tail of the conditional jumps (`40007128`): emit the branch word `a1` and the jump. -/
theorem cj_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {pc op t : Nat} {w : W}
    (g : JcB x y S fp pc) (h11 : (y 11).setWidth 32 = w) (h24 : y 24 = BitVec.ofNat 64 t) (ht : t < 2 ^ 31)
    (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (hl : s.buf.length + 2 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (S + 32#64) fp (.own 1) S s -∗ jcX S fbp fb s -∗
      (∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w) -∗
      jcK24 x f os S fp fbp fb Φ pc op (0, (exec (jumpToPc t) i { s with buf := s.buf ++ [w] }).2) -∗
      WP (AExpr.run ⟨0x40007128#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HG HXX S24 K
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  iapply w_put (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := w)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, g.r2])
    (by subst hy1; simp [updX]; exact h11) (by subst hy1; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2]
  simp only [exec_put]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  iapply w_jtp (i := i) (s := { s with buf := s.buf ++ [w] }) (j := S + 32#64) (fp := fp) (dq := .own 1) (t := t)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX]; rw [hc2 24 (by decide)]; subst hy1; simp [updX, h24]) ht
    (by subst hy3; simp [updX]; rfl) rfl (by simp; omega) (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z18 : y4 18 = BitVec.ofNat 64 (pc + opSize op) := by
    rw [hc4 18 (by decide)]; subst hy3; simp [updX]; rw [hc2 18 (by decide)]; subst hy1; simp [updX, h18]
  rw [g3.r2]
  iapply jc_tail (y := y4) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := (exec (jumpToPc t) i { s with buf := s.buf ++ [w] }).2)
    (by simp) g4.r0 g4.r2 hS $$ Hc [HG HXX]
  · unfold jcW; iframe HG; iapply jcX_of (s := s) (by rw [exec_jumpToPc]) (by rw [exec_jumpToPc])
      (by rw [exec_jumpToPc]); iexact HXX
  iintro %y' %hy' HW
  iapply K $$ S24 %y' %(JcP.mk15 g4 (by rw [z18]; simp) hy') HW

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The boolean path of the conditional jumps (`40007b40`). -/
theorem cj_bool {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {pc op t k : Nat}
    (g : JcB x y S fp pc) (h23 : y 23 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 (cjF op * 4096))
    (h24 : y 24 = BitVec.ofNat 64 t) (ht : t < 2 ^ 31)
    (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op)) (hk : k < s.stype.length) (hnl : i.fc.nlocals ≤ 65535)
    (hl : s.buf.length + 5 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (S + 32#64) fp (.own 1) S s -∗ jcX S fbp fb s -∗
      (∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w) -∗
      jcK24 x f os S fp fbp fb Φ pc op (0, (exec (jumpToPc t) i
        { (exec (guardBool A0 (k : Int)) i s).2 with
          buf := (exec (guardBool A0 (k : Int)) i s).2.buf ++ [encB 8 S3 A0 (cjF op)] }).2) -∗
      WP (AExpr.run ⟨0x40007b40#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HG HXX S24 K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := gb_facts k i s hnl
  iapply w_gbool (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (k := k)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, g.r2])
    (by subst hy1; simp [updX, h23]) hk hnl (by subst hy1; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have q : y2 27 = BitVec.ofNat 64 (cjF op * 4096) ∧ y2 24 = BitVec.ofNat 64 t ∧
      y2 18 = BitVec.ofNat 64 (pc + opSize op) := by
    rw [hc2 27 (by decide), hc2 24 (by decide), hc2 18 (by decide)]; subst hy1; simp [updX, h27, h24, h18]
  iapply cj_tail (s := (exec (guardBool A0 (k : Int)) i s).2) (t := t) (w := encB 8 S3 A0 (cjF op))
    g3 (by subst hy3; simp [updX, q.1]; rcases cjF_cases op with e | e <;> rw [e] <;> decide)
    (by subst hy3; simp [updX, q.2.1]) ht (by subst hy3; simp [updX, q.2.2])
    (by omega) (by rw [b2]; exact hF) hS hpm $$ Hc HR HΦ [HG] [HXX] S24 K
  · iexact HG
  · iapply jcX_of (s := s) b4 b5 b6; iexact HXX

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `JMP_IF_FALSE` / `JMP_IF_TRUE` (`4000706c`). -/
theorem jc_cjump {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (h : JcR x y S fp fi.codeP pc op (k + 1)) (hop : op = Op.JMP_IF_FALSE ∨ op = Op.JMP_IF_TRUE)
    (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc + 2 < fi.fc.code.length) (hpfb : pc < fb.length) (hfz : fbAt i pc ≠ 0)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      (∃ w : BitVec 64, ptsN (S + 24#64) (.own 1) rwPerm 8 w) -∗
      jcK24 x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op ((k + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨0x4000706c#64, y, f⟩) {{ Φ }} := by
  have o1 : -2 ^ 63 ≤ ((i.fc.nlocals : Int) + (((k + 1 : Nat) : Int) - 1)) * 8 := by rw [hfc]; omega
  have o2 : ((i.fc.nlocals : Int) + (((k + 1 : Nat) : Int) - 1)) * 8 < 2 ^ 63 := by rw [hfc]; omega
  rw [exec_CJ hop hfz, exec_genCJ o1 o2, hfc, show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega,
    Int.toNat_natCast]
  iintro #Hc #HR #HΦ #Hfn HW ⟨%w24, S24⟩ K
  ihave %hpure := fnRo_pure $$ Hfn
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, #Hfbp, #Hcode, -⟩
  ihave ⟨#Hb0, -⟩ := bytesQ_read _ pc fi.codeP (by omega) $$ Hcode
  ihave ⟨#Hb1, -⟩ := bytesQ_read _ (pc + 1) fi.codeP (by omega) $$ Hcode
  ihave ⟨#Hb2, -⟩ := bytesQ_read _ (pc + 2) fi.codeP (by omega) $$ Hcode
  unfold jcW jcX; icases HW with ⟨HG, ⟨H12, ⟨%w, Hsp⟩, HPM, HDE, HFB⟩⟩
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  ihave ⟨Hf0, Hfc⟩ := bytesQ_read fb pc fi.fbP hpfb $$ HFB
  sl_step Hc with HFP
  all_goals try (first | (rw [h.r2]; done) | (rw [h.r2]; rfl))
  sl_step Hc with Hb2
  all_goals try (simp [updX, h.r15]; bv_omega)
  sl_step Hc with Hb1
  all_goals try (simp [updX, h.r15]; done)
  sl_step Hc with Hfbp
  all_goals try (simp [updX]; done)
  sl_step Hc with Hcp
  all_goals try (simp [updX]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with S24
  all_goals try (first | (simp [updX, h.r2]; done) | (rw [h.r2]; done))
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have e10 : y7 10 = fi.codeP := by subst hy7; simp [updX]
  have e11 : y7 11 = fi.fbP := by subst hy7; simp [updX]
  have e12 : y7 12 = BitVec.ofNat 64 pc := by subst hy7; simp [updX]; exact h.r25
  have q7 : y7 23 = BitVec.ofNat 64 k ∧ y7 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
      y7 18 = BitVec.ofNat 64 (pc + opSize op) := by
    have e := u16_bv0 fi.fc (pc + 1); simp at e
    subst hy7; simp [updX, h.r23, h.r18]
    exact ⟨addiw_m1 (n := k) (by omega), e⟩
  have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact h.toJcB
  have SS := strategy_spec (x := y7) (f := f) (Φ := Φ) (dq1 := .discard) (dq2 := .own 1)
    (o := fi.fc.code.getD pc 0) (b := fb.getD pc 0) (i := i)
    (by subst hy7; simp [updX, h.r0]) e12 (by rw [hfc]; rfl) (by unfold fbAt; rw [hfb])
  rw [e10, e11] at SS
  iapply SS $$ Hc Hb0 Hf0
  iintro - Hf0 %y8 %⟨hc8, hst⟩
  ihave HFB := Hfc $$ Hf0
  have ra : y7 1 &&& 18446744073709551614#64 = 0x40007098#64 := by subst hy7; simp [updX]
  rw [ra]
  have g8 := g7.clob hc8
  have q8 : y8 23 = BitVec.ofNat 64 k ∧ y8 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
      y8 18 = BitVec.ofNat 64 (pc + opSize op) := by
    rw [hc8 23 (by decide), hc8 24 (by decide), hc8 18 (by decide)]; exact q7
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsp
  all_goals try (rw [g8.r2]; done)
  sl_step Hc
  sl_regs y9 hy9
  have g9 : JcB x y9 S fp pc := by subst hy9; jcb; exact g8
  have q9 : y9 23 = BitVec.ofNat 64 k ∧ y9 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
      y9 18 = BitVec.ofNat 64 (pc + opSize op) := by subst hy9; simp [updX]; exact q8
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := A0) (k := k)
    g9.r0 g9.r3 (by rw [g9.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy9; simp [updX, g8.r2])
    (by subst hy9; simp [updX, g8.r0]; try rfl) (by subst hy9; simp [updX, q8.1]) (by decide)
    (by rw [hfc]; omega) (by subst hy9; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [Hnl] [Hs Hos HS He HA HJ HF HG HT HX HFP]
  · rw [hfc]; iexact Hnl
  · rw [g9.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
  iintro %y10 %hc10 HG
  have g10 := g9.clob hc10
  rw [g9.r2, loadStack_exec, hfc, exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
  have q10 : y10 23 = BitVec.ofNat 64 k ∧ y10 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
      y10 18 = BitVec.ofNat 64 (pc + opSize op) := by
    rw [hc10 23 (by decide), hc10 24 (by decide), hc10 18 (by decide)]; exact q9
  have hB0 : (s.buf ++ ldxCode A0 S1 (((fi.fc.nlocals : Int) + k) * 8)).length ≤ s.buf.length + 4 := by
    have := ldx_len A0 S1 (((fi.fc.nlocals : Int) + k) * 8) (by omega) (by omega)
    simp only [List.length_append]; omega
  generalize s.buf ++ ldxCode A0 S1 (((fi.fc.nlocals : Int) + k) * 8) = B0 at hB0 ⊢
  sl_step Hc with S24
  all_goals try (first | (rw [g10.r2]; done) | (rw [g10.r2]; bv_omega))
  sl_step Hc with Hsp
  all_goals try (rw [g10.r2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y11 hy11
  have g11 : JcB x y11 S fp pc := by subst hy11; jcb; exact g10
  have q11 : y11 23 = BitVec.ofNat 64 k ∧ y11 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
      y11 18 = BitVec.ofNat 64 (pc + opSize op) ∧ y11 27 = BitVec.ofNat 64 (cjF op * 4096) := by
    subst hy11; simp only [updX]; simp [q10, h.r28, g10.r0]
    rcases hop with rfl | rfl <;> decide
  have ht : fi.fc.u16 (pc + 1) < 2 ^ 31 := by have := u16_lt fi.fc (pc + 1); omega
  have hnl6 : i.fc.nlocals ≤ 65535 := by rw [hfc]; exact hpure.1.2.2.1
  have hsl := strategy_lt i pc
  sl_cases c
  · have hb : strategy i pc = S_BOOL := by
      apply (bv8 hsl (by decide)).1; rw [← hst]; simp [g10.r0] at c; exact c
    rw [if_pos (Or.inl hb), exec_bind_jtpu]
    iapply cj_bool (s := { s with buf := B0 }) (t := fi.fc.u16 (pc + 1)) (k := k)
      g11 q11.1 q11.2.2.2 q11.2.1 ht q11.2.2.1 (by simpa using hk) hnl6 (by simp; omega) (by simpa using hF) hS hpm
      $$ Hc HR HΦ [HG] [H12 Hsp HPM HDE HFB] [S24] K
    · iexact HG
    · unfold jcX; iframe H12 HPM HDE HFB; iexists _; iexact Hsp
    · iexists _; iexact S24
  have hnb : strategy i pc ≠ S_BOOL := by
    intro h1; apply c; rw [hst, h1, g10.r0]; rfl
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩
  ihave ⟨%ps, %hty, Hps, Hk, Hcl⟩ := ty_read (S + 32#64) k (by simpa using hk) $$ HT
  sl_step Hc with Hps
  all_goals try (first | (rw [g11.r2]; done) | (rw [g11.r2]; bv_omega))
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (simp [updX, q11.1]; done)
  have hw : BitVec.setWidth 64 (BitVec.ofNat 8 (s.stype.getD k 0)) = BitVec.ofNat 64 (s.stype.getD k 0) := by
    simp at hty; apply BitVec.eq_of_toNat_eq; simp; omega
  rw [hw]
  ihave HT := Hcl $$ Hps Hk
  sl_step Hc
  sl_regs y12 hy12
  have g12 : JcB x y12 S fp pc := by subst hy12; jcb; exact g11
  have q12 : y12 23 = BitVec.ofNat 64 k ∧ y12 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
      y12 18 = BitVec.ofNat 64 (pc + opSize op) ∧ y12 27 = BitVec.ofNat 64 (cjF op * 4096) := by
    subst hy12; simp [updX]; exact q11
  have e13 : y11 13 = 3#64 := by subst hy11; simp [updX, g10.r0]
  sl_cases c2
  · have hb : s.stype.getD k 0 = AT_BOOL := by
      rw [e13] at c2
      have h256 : s.stype.getD k 0 < 256 := by simpa using hty
      have h2 := congrArg BitVec.toNat c2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      simpa [AT_BOOL] using h2
    rw [if_pos (Or.inr hb), exec_bind_jtpu]
    iapply cj_bool (s := { s with buf := B0 }) (t := fi.fc.u16 (pc + 1)) (k := k)
      g12 q12.1 q12.2.2.2 q12.2.1 ht q12.2.2.1 (by simpa using hk) hnl6 (by simp; omega) (by simpa using hF) hS hpm
      $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP] [H12 Hsp HPM HDE HFB] [S24] K
    · unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
    · unfold jcX; iframe H12 HPM HDE HFB; iexists _; iexact Hsp
    · iexists _; iexact S24
  have hnb2 : ¬ (s.stype.getD k 0 = AT_BOOL) := by
    intro h1; apply c2; rw [h1, e13]; rfl
  rw [if_neg (by simp only [not_or]; exact ⟨hnb, hnb2⟩)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y13 hy13
  have g13 : JcB x y13 S fp pc := by subst hy13; jcb; exact g12
  have q13 : y13 23 = BitVec.ofNat 64 k ∧ y13 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
      y13 18 = BitVec.ofNat 64 (pc + opSize op) ∧ (y13 27).setWidth 32 = encB 8 ZERO A0 (cjF op) := by
    subst hy13; simp [updX, q12.1, q12.2.1, q12.2.2.1]
    rw [q12.2.2.2]; rcases cjF_cases op with e | e <;> rw [e] <;> decide
  have e15 : y12 15 = BitVec.ofNat 64 (strategy i pc) := by
    subst hy12; simp [updX]; subst hy11; simp [updX]; exact hst
  sl_cases c3
  · have hi : strategy i pc = S_INT := by
      apply (bv8 hsl (by decide)).1; rw [← e15, c3, g12.r0]; rfl
    rw [if_pos hi, exec_bind_jtpu]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y14 hy14
    have g14 : JcB x y14 S fp pc := by subst hy14; jcb; exact g13
    iapply w_gint (i := i) (s := { s with buf := B0 }) (j := S + 32#64) (fp := fp) (dq := .own 1) (r := A0) (k := k)
      g14.r0 g14.r3 (by rw [g14.r2]; exact hS) hpm (by bv_omega) (by subst hy14; simp [updX, g13.r2])
      (by subst hy14; simp [updX, g13.r0]; try rfl) (by subst hy14; simp [updX, q13.1]) (by decide)
      (by simpa using hk) (by subst hy14; simp [updX]; try rfl) rfl (by simp; omega)
      $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP]
    · rw [g14.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
    iintro %y15 %hc15 HG
    have g15 := g14.clob hc15
    have q15 : y15 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
        y15 18 = BitVec.ofNat 64 (pc + opSize op) ∧ (y15 27).setWidth 32 = encB 8 ZERO A0 (cjF op) := by
      rw [hc15 24 (by decide), hc15 18 (by decide), hc15 27 (by decide)]; subst hy14; simp [updX]; exact q13.2
    obtain ⟨b1, b2, b3⟩ := gi_facts A0 k i { s with buf := B0 } hnl6
    have gk := guardInt_keep A0 k i { s with buf := B0 }
    rw [g14.r2]
    sl_step Hc
    sl_step Hc
    sl_regs y16 hy16
    have g16 : JcB x y16 S fp pc := by subst hy16; jcb; exact g15
    iapply cj_tail (s := (exec (guardInt A0 (k : Int)) i { s with buf := B0 }).2) (t := fi.fc.u16 (pc + 1))
      (w := encB 8 ZERO A0 (cjF op))
      g16 (by subst hy16; simp [updX]; exact q15.2.2) (by subst hy16; simp [updX]; exact q15.1) ht
      (by subst hy16; simp [updX]; exact q15.2.1)
      (by simp at b3; omega) (by rw [b2]; simpa using hF) hS hpm $$ Hc HR HΦ [HG] [H12 Hsp HPM HDE HFB] [S24] K
    · iexact HG
    · iapply jcX_of (s := s) gk.1 gk.2.1 gk.2.2; unfold jcX; iframe H12 HPM HDE HFB; iexists _; iexact Hsp
    · iexists _; iexact S24
  have hni : ¬ strategy i pc = S_INT := by
    intro h1; apply c3; rw [e15, h1, g12.r0]; rfl
  rw [if_neg hni, exec_cjG]
  have Q13 := q13
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y14 hy14
  have g14 : JcB x y14 S fp pc := by subst hy14; jcb; exact g13
  iapply w_put (i := i) (s := { s with buf := B0 }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x10b3283#32)
    g14.r0 g14.r3 (by rw [g14.r2]; exact hS) hpm (by bv_omega) (by subst hy14; simp [updX, g13.r2])
    (by subst hy14; simp [updX]; try rfl) (by subst hy14; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX HFP]
  · rw [g14.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
  iintro %y15 %hc15 HG
  have g15 := g14.clob hc15
  rw [g14.r2]
  simp only [exec_put]
  have Q15 : y15 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
      y15 18 = BitVec.ofNat 64 (pc + opSize op) ∧ (y15 27).setWidth 32 = encB 8 ZERO A0 (cjF op) := by
    rw [hc15 24 (by decide), hc15 18 (by decide), hc15 27 (by decide)]; subst hy14; simp only [updX]; simp
    exact Q13.2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y16 hy16
  have g16 : JcB x y16 S fp pc := by subst hy16; jcb; exact g15
  iapply w_put (i := i) (s := { s with buf := B0 ++ [0x10b3283#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x280e7#32)
    g16.r0 g16.r3 (by rw [g16.r2]; exact hS) hpm (by bv_omega) (by subst hy16; simp [updX, g15.r2])
    (by subst hy16; simp [updX]; try rfl) (by subst hy16; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g16.r2]; iexact HG
  iintro %y17 %hc17 HG
  have g17 := g16.clob hc17
  rw [g16.r2]
  simp only [exec_put]
  have Q17 : y17 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
      y17 18 = BitVec.ofNat 64 (pc + opSize op) ∧ (y17 27).setWidth 32 = encB 8 ZERO A0 (cjF op) := by
    rw [hc17 24 (by decide), hc17 18 (by decide), hc17 27 (by decide)]; subst hy16; simp only [updX]; simp
    exact Q15
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y18 hy18
  have g18 : JcB x y18 S fp pc := by subst hy18; jcb; exact g17
  iapply w_put (i := i) (s := { s with buf := B0 ++ [0x10b3283#32] ++ [0x280e7#32] }) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0xff57513#32)
    g18.r0 g18.r3 (by rw [g18.r2]; exact hS) hpm (by bv_omega) (by subst hy18; simp [updX, g17.r2])
    (by subst hy18; simp [updX]; try rfl) (by subst hy18; simp [updX]; try rfl) rfl (by simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g18.r2]; iexact HG
  iintro %y19 %hc19 HG
  have g19 := g18.clob hc19
  rw [g18.r2]
  simp only [exec_put]
  have Q19 : y19 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) ∧
      y19 18 = BitVec.ofNat 64 (pc + opSize op) ∧ (y19 27).setWidth 32 = encB 8 ZERO A0 (cjF op) := by
    rw [hc19 24 (by decide), hc19 18 (by decide), hc19 27 (by decide)]; subst hy18; simp only [updX]; simp
    exact Q17
  sl_step Hc
  sl_regs y20 hy20
  have g20 : JcB x y20 S fp pc := by subst hy20; jcb; exact g19
  iapply cj_tail (s := { s with buf := B0 ++ [0x10b3283#32] ++ [0x280e7#32] ++ [0xff57513#32] })
    (t := fi.fc.u16 (pc + 1)) (w := encB 8 ZERO A0 (cjF op))
    g20 (by subst hy20; simp [updX]; exact Q19.2.2) (by subst hy20; simp [updX]; exact Q19.1) ht
    (by subst hy20; simp [updX]; exact Q19.2.1)
    (by simp; omega) (by simpa using hF) hS hpm $$ Hc HR HΦ [HG] [H12 Hsp HPM HDE HFB] [S24] K
  · iexact HG
  · unfold jcX; iframe H12 HPM HDE HFB; iexists _; iexact Hsp
  · iexists _; iexact S24

end JuicySteak.Jit
