import SafeJIT.Jit.Intf.JcFrame
import SafeJIT.Jit.Intf.BinopFr

set_option linter.unusedSectionVars false

/-! `jit_compile`: the frame of its main loop, and the tails of the per-opcode cases. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable [Holds SafeJIT.Jit.ldx_bin.Stmt]
variable [Holds SafeJIT.Jit.w_sdx.Stmt]

set_option maxHeartbeats 8000000 in

spec_holds w_ldx := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 40 (by omega) $$ HW
  iapply ldx_bin y f os Φ pm s.buf rd base off hy0 hy3 hsp hpm (by rw [h10]; exact hj) hrd hb h11 h12 h13
    ho1 ho2 hl $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
  · iexact Hs
  · rw [h10]; iexact HJ
  iintro %y' %L %hc Hs Hos HS He HA HJ
  obtain ⟨hc, hE, -⟩ := hc
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 40 (by omega)
  rw [hE i s, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in

spec_holds jc_tail := by
  iintro #Hc HW K
  unfold jcW gbW jCore jGuards
  icases HW with ⟨⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩, HXX⟩
  ihave Hn := ptsN_mv (b := S + 344) (by bv_omega) $$ Hn
  have hg64 := hg.1
  have e : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, c → (if c then a else b) = a := fun _ _ _ _ h => if_pos h
  have e' : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, ¬c → (if c then a else b) = b := fun _ _ _ _ h => if_neg h
  rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    sl_cases c
    · skip
      have h0 : s.guards.length = 0 := by rw [sext_ofNat (by omega)] at c; bv_omega
      rw [e _ _ _ h0]
      iapply K $$ %_ %(fun j hj => by simp [updX, hj])
      iframe HXX; iframe Hs Hos HS He HA HJ HF HT HX Hfn; iexists vs
      iframe Hg Ht; isplitr; · ipureintro; exact hg
      iapply ptsN_mv (by bv_omega) $$ Hn
    · skip
      have h0 : ¬s.guards.length = 0 := by intro h; apply c; rw [h]; rfl
      sl_step Hc
      rw [e' _ _ _ h0]
      iapply K $$ %_ %(fun j hj => by simp [updX, hj])
      iframe HXX; iframe Hs Hos HS He HA HJ HF HT HX Hfn; iexists vs
      iframe Hg Ht; isplitr; · ipureintro; exact hg
      iapply ptsN_mv (by bv_omega) $$ Hn

set_option maxHeartbeats 8000000 in

spec_holds jc_tail2 := by
  iintro #Hc HW K
  unfold jcW gbW jCore jGuards
  icases HW with ⟨⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩, HXX⟩
  ihave Hn := ptsN_mv (b := S + 344) (by bv_omega) $$ Hn
  have hg64 := hg.1
  have e : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, c → (if c then a else b) = a := fun _ _ _ _ h => if_pos h
  have e' : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, ¬c → (if c then a else b) = b := fun _ _ _ _ h => if_neg h
  rcases hpc with rfl | rfl | rfl | rfl
  all_goals
    sl_step Hc
    all_goals try (rw [hy2]; bv_omega)
    sl_step Hc
    sl_cases c
    · skip
      have h0 : ¬s.guards.length = 0 := by intro h; apply c; rw [sext_ofNat (by omega)]; rw [h]; rfl
      sl_step Hc
      rw [e' _ _ _ h0]
      iapply K $$ %_ %(fun j hj => by simp [updX, hj])
      iframe HXX; iframe Hs Hos HS He HA HJ HF HT HX Hfn; iexists vs
      iframe Hg Ht; isplitr; · ipureintro; exact hg
      iapply ptsN_mv (by bv_omega) $$ Hn
    · skip
      have h0 : s.guards.length = 0 := by rw [sext_ofNat (by omega)] at c; bv_omega
      sl_step Hc
      rw [e _ _ _ h0]
      iapply K $$ %_ %(fun j hj => by simp [updX, hj])
      iframe HXX; iframe Hs Hos HS He HA HJ HF HT HX Hfn; iexists vs
      iframe Hg Ht; isplitr; · ipureintro; exact hg
      iapply ptsN_mv (by bv_omega) $$ Hn

set_option maxHeartbeats 8000000 in

spec_holds jc_getg := by
  rw [exec_GET_GLOBAL pc d i s (by rw [hfc]; omega), hfc]
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, -, #Hcode, -⟩
  ihave ⟨#Hb2, -⟩ := bytesQ_read _ (pc + 2) fi.codeP (by omega) $$ Hcode
  ihave ⟨#Hb1, -⟩ := bytesQ_read _ (pc + 1) fi.codeP (by omega) $$ Hcode
  unfold jcW; icases HW with ⟨HG, HXX⟩
  sl_step Hc with Hb2
  all_goals try (rw [h.r15]; bv_omega)
  sl_step Hc with Hb1
  all_goals try exact h.r15
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have hu : y1 13 = BitVec.ofInt 64 ((fi.fc.u16 (pc + 1) : Int) * 8) := by
    have e := u16_bv fi.fc (pc + 1); simp at e; subst hy1; simp; exact e
  have e10 : y1 10 = S + 32#64 := by subst hy1; simp [updX, h.r2]
  iapply w_ldx (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 23)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) e10 (by subst hy1; simp [updX, h.r0])
    (by subst hy1; simp [updX, h.r0]) hu (by decide) (by decide) (by have := u16_lt fi.fc (pc + 1); omega)
    (by have := u16_lt fi.fc (pc + 1); omega) (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  sl_step Hc with Hfn
  all_goals try (rw [g2.r2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try (simp [updX]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have e24 : y2 24 = BitVec.ofNat 64 d := by rw [hc2 24 (by decide)]; subst hy1; simp [updX]; exact h.r24
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have y13 : y3 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (d : Int)) * 8) := by
    have e := off_bv hn; simp at e
    subst hy3; simp only [updX]; simp; rw [e24, BitVec.add_comm]; exact e
  rw [exec_LDX (show 5 < 32 by decide) (show 23 < 32 by decide) _ (by have := u16_lt fi.fc (pc + 1); omega)
    (by have := u16_lt fi.fc (pc + 1); omega)]
  iapply w_sdx (i := i) (s := { s with buf := s.buf ++ ldxCode 5 23 ((fi.fc.u16 (pc + 1) : Int) * 8) })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, g2.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl
    (by have := ldxCode_le 5 23 ((fi.fc.u16 (pc + 1) : Int) * 8) (by have := u16_lt fi.fc (pc + 1); omega)
          (by have := u16_lt fi.fc (pc + 1); omega)
        simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g3.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z24 : y4 24 = BitVec.ofNat 64 d := by
    rw [hc4 24 (by decide)]; subst hy3; simp [updX]; rw [hc2 24 (by decide)]; subst hy1; simp [updX]; exact h.r24
  rw [exec_SDX (show 5 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) d AT_UNKNOWN
    (by simpa using hd) (by decide) $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z24]; done)
  sl_step Hc with Hpq
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  have hsh : y4 24 <<< 2#6 = BitVec.ofNat 64 (4 * d) := by
    rw [z24]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc with Hw4
  all_goals try (rw [hsh])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g4
  have hb : BitVec.extractLsb' 0 8 (y4 0) = BitVec.ofNat 8 AT_UNKNOWN := by rw [g4.r0]; decide
  have hw : BitVec.extractLsb' 0 32 (y4 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g4.r0]; decide
  rw [hw]
  ihave HT := Hcl $$ Hps [Hk] Hpq Hw4
  · rw [← hb]; iexact Hk
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize Op.GET_GLOBAL) := by
    subst hz; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; rw [hc2 18 (by decide)]
    subst hy1; simp [updX]; exact h.r18
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ ldxCode T0 S7 ((fi.fc.u16 (pc + 1) : Int) * 8) ++
          sdxCode T0 S1 (((fi.fc.nlocals : Int) + d) * 8)
      stype := s.stype.set d AT_UNKNOWN, ssrc := s.ssrc.set d (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn HXX]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX Hfn HJ]
    · iframe Hs Hos HS He HA HF HG HT HX Hfn; rw [show T0 = 5 from rfl, show S7 = 23 from rfl,
        show S1 = 9 from rfl]; iexact HJ
    · iapply jcX_of (s := s) (by rfl) (by rfl) (by rfl); iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW
