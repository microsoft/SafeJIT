import JuicySteak.Jit.JcLoop
import JuicySteak.Jit.JcSet

/-! `jit_compile`: the dispatch on the opcode (`400069bc`), including the feedback deopt (`400069f4`). -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The jump table of `jit_compile`'s `switch (op)` (both copies, at `4000fc00` and `4000fca8`). -/
def jcJT (k : Nat) : BitVec 32 :=
  ([&jit_compile+0x1200#32, &jit_compile+0x364#32, &jit_compile+0x119c#32, &jit_compile+0x112c#32, &jit_compile+0x10b4#32, &jit_compile+0x1010#32, &jit_compile+0xfa0#32,
    &jit_compile+0xf58#32] ++ List.replicate 25 &jit_compile+0x1268#32 ++
   [&jit_compile+0xf34#32, &jit_compile+0x9a8#32, &jit_compile+0x9a8#32, &jit_compile+0xa84#32, &jit_compile+0xbc0#32, &jit_compile+0xb30#32, &jit_compile+0xdfc#32,
    &jit_compile+0xca0#32, &jit_compile+0xc1c#32]).getD k 0

theorem jcJT_img1 : (postText.drop 7052).take (tblB jcJT 42).length = tblB jcJT 42 := by
  decide +kernel

theorem jcJT_img2 : (postText.drop 7220).take (tblB jcJT 42).length = tblB jcJT 42 := by
  decide +kernel

theorem fbm_bit : ∀ op < 42,
    (fbMask >>> BitVec.extractLsb' 0 6 (BitVec.ofNat 64 op) &&& 1#64 = 0#64) = (collectsFeedback op = false) := by
  decide

theorem jcJT_sx : ∀ op < 42,
    BitVec.signExtend 64 (jcJT op) &&& 18446744073709551614#64 = (jcJT op).setWidth 64 := by
  decide

theorem encB_99 : encB 0 0 0 0 = 99#32 := by decide

theorem sw_addiw_m1 (w : BitVec 32) : BitVec.extractLsb' 0 32 (BitVec.signExtend 64
    (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 w + 18446744073709551615#64))) = w - 1#32 := by bv_decide

theorem sw_addiw_1 (w : BitVec 32) : BitVec.extractLsb' 0 32 (BitVec.signExtend 64
    (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 w + 1#64))) = w + 1#32 := by bv_decide

theorem exec_genInsn_fb0 {pc op : Nat} {d : Int} {i : JIn} {s : JS}
    (h : collectsFeedback op = true ∧ fbAt i pc = 0) :
    exec (genInsn pc op d) i s = (0, (exec (deoptIf 0 0 0) i s).2) := by
  unfold genInsn
  simp only [exec_bind, exec_read, h, and_self, if_true, BEQ, ZERO]
  simp

section
variable [G : JuicyGS]

/-- The jump-table slots `8(sp)`, `16(sp)` of `jit_compile`. -/
def jTbl (S : Addr) : IP :=
  iprop(ptsN (S + 8) (.own 1) rwPerm 8 &rodata+0x1b88#64 ∗ ptsN (S + 16) (.own 1) rwPerm 8 &rodata+0x1c30#64)

theorem gbW_set1 {os : OS} {j fp sp : Addr} {dq : DFrac} {s : JS} (hg : s.guards = []) :
    gbW os j fp dq sp s ⊢ ptsN (j + 312#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 0) ∗
      (ptsN (j + 312#64) (.own 1) rwPerm 4 1#32 -∗ ∃ g : Nat, gbW os j fp dq sp { s with guards := [g] }) := by
  unfold gbW jCore jGuards
  iintro ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg', Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩
  rw [hg] at hg'
  simp only [hg, List.length_nil]
  isplitl [Hn]
  · iexact Hn
  iintro Hn
  have h0 : 0 < vs.length := by omega
  iexists vs[0].toNat
  iframe Hs Hos HS He HA HJ HF HT HX Hfn
  iexists vs
  iframe Hg Hn Ht
  ipureintro
  refine ⟨by simp, hg'.2.1, ?_⟩
  rw [List.length_singleton, List.take_one, List.head?_eq_getElem?, List.getElem?_eq_getElem h0]; simp

theorem gbW_g0w {os : OS} {j fp sp : Addr} {dq : DFrac} {s : JS} {g : Nat} (hg : s.guards = [g]) :
    gbW os j fp dq sp s ⊢ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) ∗
      (∃ v, ptsN (j + 56#64) (.own 1) rwPerm 4 v) ∗
      ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.nguardsTotal) ∗
      ptsN (j + 312#64) (.own 1) rwPerm 4 1#32 ∗
      (∀ g' t', ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 s.buf.length) -∗
        ptsN (j + 56#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 g') -∗
        ptsN (j + 316#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t') -∗
        ptsN (j + 312#64) (.own 1) rwPerm 4 1#32 -∗
        gbW os j fp dq sp { s with guards := [g'], nguardsTotal := t' }) := by
  unfold gbW jCore jGuards jBuf
  iintro ⟨Hs, Hos, HS, He, HA, ⟨⟨%b, %cap, %rest, %hinv, Hbp, Hlen, Hcap, Hold⟩, HF, ⟨%vs, %hg', Hg, Hn, Ht⟩, HT⟩,
    HX, Hfn⟩
  rw [hg] at hg'
  simp only [hg]
  isplitl [Hlen]; · iexact Hlen
  have h0 : 0 < vs.length := by omega
  ihave ⟨Hk, Hb⟩ := code_upd0 vs (j + 56#64) 0 h0 $$ Hg
  isplitl [Hk]
  · iexists vs[0]; simp only [Nat.mul_zero, BitVec.add_zero]; iexact Hk
  isplitl [Ht]; · iexact Ht
  isplitl [Hn]; · iexact Hn
  iintro %g' %t' Hlen Hk Ht Hn
  ihave Hg := Hb $$ %(BitVec.ofNat 32 g') [Hk]
  · simp only [Nat.mul_zero, BitVec.add_zero]; iexact Hk
  iframe Hs Hos HS He HA HF HT HX Hfn
  isplitl [Hbp Hlen Hcap Hold]
  · iexists b; iexists cap; iexists rest
    isplitr
    · exact BI.pure_intro hinv
    iframe Hbp Hlen Hcap Hold
  iexists vs.set 0 (BitVec.ofNat 32 g')
  iframe Hg Hn Ht
  ipureintro
  refine ⟨by simp, by simp [hg'.2.1], ?_⟩
  rw [List.length_singleton, List.take_one, List.head?_eq_getElem?, List.getElem?_set_self (by omega)]; simp

set_option maxHeartbeats 16000000 in
/-- `400069bc`: the dispatch on `op` via the jump tables; ops collecting feedback without any feedback
deopt unconditionally (`400069f4`). -/
theorem jc_disp {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op d : Nat} {Rf : IP}
    (h : JcA x y S fp fi.codeP pc op d) (hfc : i.fc = fi.fc) (hfb : i.fb = fb) (hop : fi.fc.byte pc = op)
    (hop42 : op < 42) (hpfb : pc < fb.length) (hg : s.guards = []) (hl : s.buf.length + 1 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jTbl S -∗ Rf -∗ jcW os S fp fi.fbP fb s -∗
      (jTbl S -∗ Rf -∗ jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op (d : Int)) i s)) -∗
      (⌜¬(collectsFeedback op ∧ fbAt i pc = 0)⌝ -∗ ∀ y', ⌜JcR x y' S fp fi.codeP pc op d⌝ -∗ jTbl S -∗ Rf -∗
        jcW os S fp fi.fbP fb s -∗
        (jTbl S -∗ Rf -∗ jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op (d : Int)) i s)) -∗
        WP (AExpr.run ⟨(jcJT op).setWidth 64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x2f8#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HI #HΦ #Hfn HT HRf HW K Kc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have g := h.toJcB
  have e0 := g.r0
  sl_cases c1
  · have hcf : collectsFeedback op = false := by
      rw [← fbm_bit op hop42, ← h.r24, ← g.r21]; rw [e0] at c1; exact c1
    unfold jTbl; icases HT with ⟨H8, H16⟩
    ihave #HTb := roImg_bytes (pm := pm) 7220 _ jcJT_img2 (by decide) $$ HI
    ihave ⟨#Ht, -⟩ := tbl_rd _ 42 op hop42 (&_etext#64 + BitVec.ofNat 64 7220)
      (&rodata+0x1c30#64 + BitVec.ofNat 64 (4 * op)) (by bv_omega) $$ HTb
    sl_step Hc with H16
    case haa => rw [g.r2]; rfl
    sl_step Hc
    sl_step Hc
    sl_step Hc with Ht
    case haa => rw [h.r24, shl2_ofNat', BitVec.add_comm]
    sl_step Hc
    rw [jcJT_sx op hop42]
    sl_regs y1 hy1
    have gR : JcR x y1 S fp fi.codeP pc op d := by
      subst hy1
      exact { toJcB := ((((((g.upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _ (by decide)).upd _
                (by decide)).upd _ (by decide))
              r18 := by simp [updX, h.r18]
              r27 := by simp [updX, h.r27]
              r23 := by simp [updX, h.r23]
              r24 := by simp [updX, h.r24]
              r28 := by simp [updX, h.r28]
              r11 := by simp [updX, h.r11]
              r15 := by simp [updX, h.r11, g.r25, BitVec.ofNat_add] }
    iapply Kc $$ %(by simp [hcf]) %y1 %gR [H8 H16] HRf HW K
    iframe H8 H16
  · have hcf : collectsFeedback op = true := by
      have := fbm_bit op hop42; rw [← h.r24, ← g.r21] at this
      rw [e0] at c1
      cases hc : collectsFeedback op
      · exfalso; apply c1; rw [show (0 : BitVec 64) = 0#64 from rfl, this]; exact hc
      · rfl
    ihave ⟨#Hcp, #Hfbp⟩ := fnRo_ptrs $$ Hfn
    unfold jcW jcX; icases HW with ⟨HG, Hsl, Hsp, HPM, HDE, Hfb⟩
    ihave ⟨Hf, Hfk⟩ := bytesQ_read _ pc fi.fbP hpfb $$ Hfb
    sl_step Hc with Hfbp
    case haa => rw [g.r8]
    all_goals try bv_omega
    sl_step Hc
    sl_step Hc with Hf
    all_goals try (simp [updX, g.r25]; done)
    ihave Hfb := Hfk $$ Hf
    sl_step Hc
    sl_cases c2
    · have hfz : fbAt i pc = 0 := by
        unfold fbAt; rw [hfb]; have := congrArg BitVec.toNat c2; simp at this ⊢; omega
      rw [exec_genInsn_fb0 ⟨hcf, hfz⟩, exec_deoptIf _ _ _ _ _ (by simp [hg]), encB_99]
      iclear Kc
      ihave ⟨Hn, HGk⟩ := gbW_set1 hg $$ HG
      ihave Hn := ptsN_mv (b := S + 344) (by bv_omega) $$ Hn
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc with Hn
      all_goals try (simp [updX, g.r2]; done)
      all_goals try (simp [updX, g.r2]; bv_omega)
      ihave Hn := ptsN_mv (b := S + 32 + 312#64) (by bv_omega) $$ Hn
      ihave ⟨%g0, HG⟩ := HGk $$ Hn
      rw [hg, List.nil_append]
      sl_step Hc
      sl_regs y2 hy2
      have gB2 : JcB x y2 S fp pc := by subst hy2; jcb; exact g
      iapply w_put (i := i) (s := { s with guards := [g0] }) (j := S + 32) (P := &jit_compile+0x344#64) (w := 99#32)
        (os := os) (dq := .own 1) gB2.r0 gB2.r3 (by rw [gB2.r2]; exact hS) hpm (by bv_omega)
        (by subst hy2; simp [updX, g.r2]) (by subst hy2; simp [updX]) (by subst hy2; simp [updX]) (by decide) hl
        $$ Hc HR HΦ [HG]
      · rw [gB2.r2]; iexact HG
      iintro %y3 %hc3 HG
      have gB3 := gB2.clob hc3
      rw [exec_put]
      ihave ⟨Hlen, ⟨%v, Hg0⟩, Ht, Hn, HGk⟩ := gbW_g0w (g := g0) rfl $$ HG
      ihave Ht := ptsN_mv (b := S + 348) (by bv_omega) $$ Ht
      ihave Hlen := ptsN_mv (b := S + 48) (by bv_omega) $$ Hlen
      ihave Hn := ptsN_mv (b := S + 344) (by bv_omega) $$ Hn
      ihave Hg0 := ptsN_mv (b := S + 88) (by bv_omega) $$ Hg0
      rw [gB2.r2]
      sl_step Hc with Ht
      all_goals try (simp [updX, gB3.r2]; done)
      all_goals try (simp [updX, gB3.r2]; bv_omega)
      sl_step Hc with Hlen
      all_goals try (simp [updX, gB3.r2]; done)
      all_goals try (simp [updX, gB3.r2]; bv_omega)
      sl_step Hc with Hn
      all_goals try (simp [updX, gB3.r2]; done)
      all_goals try (simp [updX, gB3.r2]; bv_omega)
      sl_step Hc
      sl_step Hc
      sl_step Hc with Hg0
      all_goals try (simp [updX, gB3.r2]; done)
      all_goals try (simp [updX, gB3.r2]; bv_omega)
      sl_step Hc with Ht
      all_goals try (simp [updX, gB3.r2]; done)
      all_goals try (simp [updX, gB3.r2]; bv_omega)
      sl_step Hc
      sl_cases c3
      · sl_regs y4 hy4
        have gP : JcP x y4 S fp pc (pc + opSize op + 0) := by
          have gB4 : JcB x y4 S fp pc := by subst hy4; jcb; exact gB3
          refine ⟨gB4, ?_⟩
          subst hy4; simp [updX]
          rw [hc3 18 (by decide)]; subst hy2; simp [updX, h.r18]
        rw [sw_addiw_m1, sw_addiw_1, List.length_append, List.length_singleton,
          show BitVec.ofNat 32 (s.buf.length + 1) - 1#32 = BitVec.ofNat 32 s.buf.length by
            rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _,
          show BitVec.ofNat 32 s.nguardsTotal + 1#32 = BitVec.ofNat 32 (s.nguardsTotal + 1) by
            rw [BitVec.ofNat_add]]
        ihave Ht := ptsN_mv (b := S + 32 + 316#64) (by bv_omega) $$ Ht
        ihave Hlen := ptsN_mv (b := S + 32 + 16#64) (by bv_omega) $$ Hlen
        ihave Hn := ptsN_mv (b := S + 32 + 312#64) (by bv_omega) $$ Hn
        ihave Hg0 := ptsN_mv (b := S + 32 + 56#64) (by bv_omega) $$ Hg0
        ihave HG := HGk $$ %s.buf.length %(s.nguardsTotal + 1) Hlen Hg0 Ht Hn
        ispecialize K $$ HT HRf
        simp only [jcK, List.length_singleton, Nat.one_ne_zero, if_false]
        iapply K $$ %y4 %gP
        unfold jcW jcX
        iframe HG Hsl Hsp HPM HDE Hfb
      · exfalso; apply c3; rw [gB3.r0]; decide
    · have hfz : fbAt i pc ≠ 0 := by
        unfold fbAt; rw [hfb]; intro hz; apply c2
        apply BitVec.eq_of_toNat_eq; simp at hz ⊢; omega
      unfold jTbl; icases HT with ⟨H8, H16⟩
      ihave #HTb := roImg_bytes (pm := pm) 7052 _ jcJT_img1 (by decide) $$ HI
      ihave ⟨#Ht, -⟩ := tbl_rd _ 42 op hop42 (&_etext#64 + BitVec.ofNat 64 7052)
        (&rodata+0x1b88#64 + BitVec.ofNat 64 (4 * op)) (by bv_omega) $$ HTb
      sl_step Hc with H8
      case haa => simp [updX, g.r2]
      sl_step Hc
      sl_step Hc
      sl_step Hc with Ht
      case haa => simp [updX, h.r24, shl2_nat, BitVec.add_comm]
      sl_step Hc
      rw [jcJT_sx op hop42]
      sl_regs y1 hy1
      have gR : JcR x y1 S fp fi.codeP pc op d := by
        have gB1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
        subst hy1
        exact { toJcB := gB1
                r18 := by simp [updX, h.r18]
                r27 := by simp [updX, h.r27]
                r23 := by simp [updX, h.r23]
                r24 := by simp [updX, h.r24]
                r28 := by simp [updX, h.r28]
                r11 := by simp [updX, h.r11]
                r15 := by simp [updX, h.r11, g.r25, BitVec.ofNat_add] }
      iapply Kc $$ %(by simp [hfz]) %y1 %gR [H8 H16] HRf [HG Hsl Hsp HPM HDE Hfb] K
      · iframe H8 H16
      iframe HG Hsl Hsp HPM HDE Hfb

end

end JuicySteak.Jit