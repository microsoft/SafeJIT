import JuicySteak.Jit.JcCase
import JuicySteak.Jit.IcCheckBin
import JuicySteak.Jit.ObjOpTop

/-! `jit_compile`: the object instructions, compiled out of line by `gen_obj_op`. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem exec_OBJ {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h42 : 42 ≤ op) (h44 : op ≤ 44) :
    exec (genInsn pc op d) i s = (0, (exec (genObjOp pc d) i s).2) := by
  obtain rfl | rfl | rfl : op = 42 ∨ op = 43 ∨ op = 44 := by omega
  all_goals simp +decide [genInsn, exec_bind, exec_read, exec_map, -exec_put]

theorem obj_wf {m : FnCode} {pc d : Nat} (hwf : m.CodeWF) (hdp : m.depthAt pc = d) (h42 : 42 ≤ m.byte pc)
    (h44 : m.byte pc ≤ 44) :
    (m.byte pc ≠ 42 → pc + 2 < m.code.length) ∧ (m.byte pc = 43 → 1 ≤ d) ∧ (m.byte pc = 44 → 2 ≤ d) ∧
      d ≤ m.maxStack ∧ (m.byte pc = 42 → d < m.maxStack) := by
  have h := hwf.2.2.2.2.2 pc (by rw [hdp]; omega)
  rw [hdp, Int.toNat_natCast] at h
  obtain ⟨-, hsz, hpop, hdm, hd', -⟩ := h
  have hlen : m.len = m.code.length := rfl
  unfold FnCode.effect at hpop hd'
  obtain e | e | e : m.byte pc = 42 ∨ m.byte pc = 43 ∨ m.byte pc = 44 := by omega
  all_goals simp +decide only [e] at hsz hpop hd' ⊢
  all_goals simp +decide at hsz hpop hd' ⊢
  all_goals have := (show opSize 43 = 3 from by decide); have := (show opSize 44 = 3 from by decide)
  all_goals omega

theorem genObjOp_keep (pc : Nat) (d : Int) (i : JIn) (s : JS) (hw : FixW s) (hg : s.guards = []) :
    (exec (genObjOp pc d) i s).2.pcMap = s.pcMap ∧ (exec (genObjOp pc d) i s).2.deoptExit = s.deoptExit ∧
      (exec (genObjOp pc d) i s).2.epilogue = s.epilogue := by
  have h0 : Pre (snap s s.pcMap.length) s := ⟨pfx_snap s _ hw, by simp [snap], by simp [snap, hg], by simp [hg]⟩
  obtain ⟨⟨-, hP, hL, hD, hE, -⟩, -⟩ := triple_exec (genObjOp_spec pc d _) i s h0
  simp only [snap, List.take_length] at hP hL hD hE
  exact ⟨(hP.eq_of_length hL.symm).symm, hD, hE⟩

variable [G : JuicyGS]

set_option maxHeartbeats 8000000 in
/-- The case tail `lw; beqz → &jit_compile+0x364; j stub` after `gen_obj_op`. -/
theorem jc_tail_obj {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {S fp fbp : Addr} {fb : List Byte} {s : JS}
    (hy0 : y 0 = 0) (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) :
    ⊢ textCode -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜∀ j, j ≠ 15 → y' j = y j⌝ -∗ jcW os S fp fbp fb s -∗
        WP (AExpr.run ⟨if s.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x86c#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x7c0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HW K
  unfold jcW gbW jCore jGuards
  icases HW with ⟨⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩, HXX⟩
  ihave Hn := ptsN_mv (b := S + 344) (by bv_omega) $$ Hn
  have hg64 := hg.1
  have e : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, c → (if c then a else b) = a := fun _ _ _ _ h => if_pos h
  have e' : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, ¬c → (if c then a else b) = b := fun _ _ _ _ h => if_neg h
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
    have h0 : ¬s.guards.length = 0 := by intro h; apply c; rw [sext_ofNat (by omega)]; rw [h]; rfl
    sl_step Hc
    rw [e' _ _ _ h0]
    iapply K $$ %_ %(fun j hj => by simp [updX, hj])
    iframe HXX; iframe Hs Hos HS He HA HJ HF HT HX Hfn; iexists vs
    iframe Hg Ht; isplitr; · ipureintro; exact hg
    iapply ptsN_mv (by bv_omega) $$ Hn

/-- `40007ba0`: the case of `NEW_OBJECT`, `GET_PROP` and `SET_PROP`. -/
theorem jc_obj {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op d : Nat}
    (h : JcA x y S fp fi.codeP pc op d) (hfc : i.fc = fi.fc) (hfb : i.fb = fb) (hics : i.ics = fi.icsP) (hwf : fi.fc.CodeWF)
    (hdp : fi.fc.depthAt pc = d) (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length)
    (hop : fi.fc.byte pc = op) (h42 : 42 ≤ op) (h44 : op ≤ 44)
    (hst : s.stype.length = fi.fc.maxStack)
    (hl : s.buf.length + 80 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op (d : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x7a0#64, y, f⟩) {{ Φ }} := by
  rw [exec_OBJ h42 h44]
  obtain ⟨wf1, wf2, wf3, wf4, wf5⟩ := obj_wf hwf hdp (by omega) (by omega)
  have hlen : fi.fc.len = fi.fc.code.length := rfl
  have hl65 := hwf.2.1
  have hnl := hwf.2.2.1
  have hms := hwf.2.2.2.1
  iintro #Hc #HR #HI #HΦ #Hfn HW K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases c
  · exfalso; rw [h.r0, h.r23] at c
    obtain rfl | rfl | rfl : op = 42 ∨ op = 43 ∨ op = 44 := by omega
    all_goals revert c; decide
  obtain ⟨hk1, hk2, hk3⟩ := genObjOp_keep pc (d : Int) i s hw hg
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have e18 : y1 18 = y 18 := by subst hy1; simp [updX]
  have e2 : y1 2 = S := by subst hy1; simp [updX, h.r2]
  have e10 : y1 10 = S + 32#64 := by subst hy1; simp [updX, h.r2]
  unfold fnRo
  icases Hfn with ⟨-, -, #Hnl, -, #Hcp, -, -, -, -, -, -, #Hcode, -, -, -, #Hics⟩
  unfold jcW jcX
  icases HW with ⟨HG, Hx, Hsp, HPM, HDE, Hfb⟩
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfp, Hs1⟩ := gbW_open 46 (by omega) $$ HG
  ihave Hs := (slots_split (a := S - 464) (b := S - 368) 12 46 (by bv_omega)).2 $$ [Hx Hs]
  · isplitl [Hx]
    · iexact Hx
    · iexact Hs
  ihave ⟨H2, Hs⟩ := (slots_split (a := S - 464) (b := S - 448) 2 56 (by bv_omega)).1 $$ Hs
  ihave ⟨H46, H10⟩ := (slots_split (a := S - 448) (b := S - 80) 46 10 (by bv_omega)).1 $$ Hs
  iapply gen_obj_op_bin (x := y1) (f := f) (os := os) (Φ := Φ) (pm := pm) (i := i) (s := s) (fp := fp)
    (cp := fi.codeP) (dq := .own 1) (pc := pc) (d := d)
    g1.r0 g1.r3 (by rw [e2]; exact hS) hpm (by rw [e10]; bv_omega) (by omega)
    (by subst hy1; simp [updX, h.r25]) (by subst hy1; simp [updX, h.r24])
    (by rw [hfc]; unfold FnCode.len at hpcl; exact hpcl) (by rw [hfc, hop]; exact h42) (by rw [hfc, hop]; exact h44)
    (by rw [hfc]; exact wf1) (by rw [hfc]; exact wf2) (by rw [hfc]; exact wf3) (by rw [hst]; exact wf4)
    (by rw [hfc, hst]; exact wf5) (by rw [hfc]; omega) hl (by unfold FnCode.len at hpcl; omega)
    $$ Hc HR HΦ [] Hcp [] [] [Hos HS He HA HJ HF HG HT HX Hfp H46 Hs1] [H2] [H10]
  · rw [hfc]; iexact Hnl
  · rw [hics]; iexact Hics
  · rw [hfc]; iexact Hcode
  · rw [e10]; iapply gbW_close 46 (by omega)
    iframe Hos HS He HA HJ HF HG HT HX Hfp
    isplitl [H46]
    · iapply slots_mv (by bv_omega) $$ H46
    · simp only [Nat.sub_self, slots]; iempintro
  · rw [e2]; iapply slots_mv (by bv_omega) $$ H2
  · rw [e2]; iexact H10
  generalize eS' : (exec (genObjOp pc (d : Int)) i s).2 = s' at hk1 hk2 hk3 ⊢
  iintro Hfp %y2 %hc Hs Hos HS He HA HC HX
  have g2 := g1.clob hc
  rw [show y1 1 &&& 18446744073709551614#64 = &jit_compile+0x7c0#64 by subst hy1; simp [updX]]
  rw [e2, show S - BitVec.ofNat 64 (8 * 58) = S - 464 by bv_omega]
  ihave ⟨Hx, Hs⟩ := (slots_split (a := S - 464) (b := S - 368) 12 46 (by bv_omega)).1 $$ Hs
  iapply jc_tail_obj (y := y2) (S := S) (fp := fp) (fbp := fi.fbP) (fb := fb) (s := s') g2.r0 g2.r2 hS $$ Hc [-K]
  · unfold jcW jcX jCore
    icases HC with ⟨HJ, HF, HG, HT⟩
    isplitr [Hx Hsp HPM HDE Hfb]
    · iapply gbW_close 46 (by omega)
      rw [show S - BitVec.ofNat 64 (8 * 46) = S - 368 from by bv_omega]
      rw [e10]
      iframe Hos HS He HA HJ HF HG HT HX Hfp
      isplitl [Hs]
      · iexact Hs
      · simp only [Nat.sub_self, slots]; iempintro
    · rw [hk1, hk2, hk3]
      iframe Hx Hsp HPM HDE Hfb
  iintro %y3 %hy3 HW
  iapply K $$ %y3 %(JcP.mk15 g2 (by rw [hc 18 (by decide), e18, h.r18]; rfl) hy3) HW

end JuicySteak.Jit
