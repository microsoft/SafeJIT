import JuicySteak.Jit.JcFrame

/-! `jit_compile`: the simple cases. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem u16_bv0 (m : FnCode) (j : Nat) :
    BitVec.setWidth 64 (m.code.getD (j + 1) 0) <<< 8#6 ||| BitVec.setWidth 64 (m.code.getD j 0) =
      BitVec.ofNat 64 (m.u16 j) := by
  have e : ∀ a b : BitVec 8, BitVec.setWidth 64 b <<< 8#6 ||| BitVec.setWidth 64 a =
      BitVec.setWidth 64 a + BitVec.setWidth 64 b * 256#64 := by intro a b; bv_decide
  rw [e]
  unfold FnCode.u16 FnCode.byte
  apply BitVec.eq_of_toNat_eq
  have := (m.code.getD j 0).isLt; have := (m.code.getD (j + 1) 0).isLt
  simp; omega

variable [G : JuicyGS]

set_option maxHeartbeats 8000000 in
/-- A call of `jump_to_pc(j, t)`. -/
theorem w_jtp {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {t : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 t) (ht : t < 2 ^ 31)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 1 < 2 ^ 28)
    (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (jumpToPc t) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨0x40005cc4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 24 (by omega) $$ HW
  iapply jtp_bin (x := y) (ws := s.buf) (F := s.fix) hy0 hy3 hsp hpm (by rw [h10]; exact hj) h11 ht hl hF
    $$ Hc HR HΦ [Hs] Hos HS He HA [HJ] [HX]
  · iexact Hs
  · rw [h10]; iexact HJ
  · rw [h10]; iexact HX
  iintro %y' %hc Hs Hos HS He HA HJ HX
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 24 (by omega)
  rw [exec_jumpToPc, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxHeartbeats 8000000 in
/-- `JMP`. -/
theorem jc_jmp {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc d : Nat}
    (h : JcR x y S fp fi.codeP pc Op.JMP d) (hfc : i.fc = fi.fc) (hpcl : pc + 2 < fi.fc.code.length)
    (hl : s.buf.length + 1 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.JMP (exec (genInsn pc Op.JMP d) i s) -∗
      WP (AExpr.run ⟨0x400075f8#64, y, f⟩) {{ Φ }} := by
  rw [exec_JMP, hfc]
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, -, -, -, -, -, -, -, -, -, #Hcode, -⟩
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
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have hu : y1 11 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    have e := u16_bv0 fi.fc (pc + 1); simp at e; subst hy1; simp [updX]; exact e
  iapply w_jtp (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (t := fi.fc.u16 (pc + 1))
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, h.r2]) hu
    (by have := u16_lt fi.fc (pc + 1); omega) (by subst hy1; simp [updX]; rfl) rfl hl hF
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have z18 : y2 18 = BitVec.ofNat 64 (pc + opSize Op.JMP) := by
    rw [hc2 18 (by decide)]; subst hy1; simp [updX]; exact h.r18
  rw [g1.r2]
  iapply jc_tail (y := y2) (S := S) (fp := fp) (fbp := fbp) (fb := fb) (s := (exec (jumpToPc (fi.fc.u16 (pc + 1))) i s).2)
    (by simp) g2.r0 g2.r2 hS $$ Hc [HG HXX]
  · unfold jcW; iframe HG; iapply jcX_of (s := s) (by rw [exec_jumpToPc]) (by rw [exec_jumpToPc])
      (by rw [exec_jumpToPc]); iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 g2 (by rw [z18]; simp) hy') HW

set_option maxHeartbeats 8000000 in
/-- `SET_GLOBAL`. -/
theorem jc_setg {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc n : Nat}
    (h : JcR x y S fp fi.codeP pc Op.SET_GLOBAL (n + 1)) (hfc : i.fc = fi.fc)
    (hpcl : pc + 2 < fi.fc.code.length) (hn : fi.fc.nlocals + n < 2 ^ 20) (hl : s.buf.length + 14 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.SET_GLOBAL (exec (genInsn pc Op.SET_GLOBAL ((n + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨0x4000761c#64, y, f⟩) {{ Φ }} := by
  rw [exec_SET_GLOBAL (pc := pc) (n := n) (i := i) (s := s) (by rw [hfc]; omega)]
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, -, #Hcode, -⟩
  ihave ⟨#Hb2, -⟩ := bytesQ_read _ (pc + 2) fi.codeP (by omega) $$ Hcode
  ihave ⟨#Hb1, -⟩ := bytesQ_read _ (pc + 1) fi.codeP (by omega) $$ Hcode
  unfold jcW jcX; icases HW with ⟨HG, Hsl, ⟨%w, Hsp⟩, HPM, HDE, Hfb⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsp
  all_goals try exact h.r2
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have e12 : y1 12 = BitVec.ofNat 64 n := by
    subst hy1; simp [updX]; rw [h.r23]
    exact addiw_m1 (by omega)
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (k := n)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, h.r2])
    (by subst hy1; simp [updX, h.r0]) e12 (by decide) (by rw [hfc]; omega)
    (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [Hnl] [HG]
  · rw [hfc]; iexact Hnl
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2, loadStack_exec, hfc, exec_LDX (show 5 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
  sl_step Hc with Hsp
  all_goals try (rw [g2.r2]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hb2
  all_goals try (rw [h.r15]; bv_omega)
  sl_step Hc with Hb1
  all_goals try exact h.r15
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have hu : y3 13 = BitVec.ofInt 64 ((fi.fc.u16 (pc + 1) : Int) * 8) := by
    have e := u16_bv fi.fc (pc + 1); simp at e; subst hy3; simp; exact e
  iapply w_sdx (i := i) (s := { s with buf := s.buf ++ ldxCode 5 S1 (((fi.fc.nlocals : Int) + n) * 8) })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 23)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, g2.r0]) hu (by decide) (by decide)
    (by have := u16_lt fi.fc (pc + 1); omega) (by have := u16_lt fi.fc (pc + 1); omega)
    (by subst hy3; simp [updX]; rfl) rfl
    (by have := ldxCode_le 5 S1 (((fi.fc.nlocals : Int) + n) * 8) (by omega) (by omega); simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z18 : y4 18 = BitVec.ofNat 64 (pc + opSize Op.SET_GLOBAL) := by
    rw [hc4 18 (by decide)]; subst hy3; simp [updX]; rw [hc2 18 (by decide)]; subst hy1; simp [updX]; exact h.r18
  rw [exec_SDX (show 5 < 32 by decide) (show 23 < 32 by decide) _ (by have := u16_lt fi.fc (pc + 1); omega)
    (by have := u16_lt fi.fc (pc + 1); omega), g3.r2]
  iapply jc_tail (y := y4) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ ldxCode T0 S1 (((fi.fc.nlocals : Int) + n) * 8) ++
          sdxCode T0 S7 ((fi.fc.u16 (pc + 1) : Int) * 8) })
    (by simp) g4.r0 g4.r2 hS $$ Hc [HG Hsl Hsp HPM HDE Hfb]
  · unfold jcW jcX; isplitl [HG]
    · rw [show T0 = 5 from rfl, show S7 = 23 from rfl, show S1 = 9 from rfl]; iexact HG
    · iframe Hsl HPM HDE Hfb; iexists _; iexact Hsp
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 g4 (by rw [z18]; simp) hy') HW


/-- Read/write element `k` of a byte-array `mblock`. -/
theorem mb8_rw (p : Addr) (l : List Nat) (k : Nat) (hk : k < l.length) :
    mblock p l.length (l.map (BitVec.ofNat 8)) ⊢
      (p + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 (l.getD k 0)⟩ ∗
      ∀ t : Nat, (p + BitVec.ofNat 64 k) ↦ₘ{.own 1} ⟨rwPerm, BitVec.ofNat 8 t⟩ -∗
        mblock p l.length ((l.set k t).map (BitVec.ofNat 8)) := by
  unfold mblock
  iintro ⟨%hm, M1, M2, Hb⟩
  ihave ⟨Hk, Hw⟩ := bytesQ_write _ k p (by simp; omega) $$ Hb
  rw [getD_map8]
  iframe Hk
  iintro %t Hk
  isplitr; · ipureintro; simpa using hm
  try simp only [List.length_set]
  iframe M1 M2
  rw [← map8_set]; iapply Hw $$ Hk

/-- Read/write element `k` of an `int32` `mblock`. -/
theorem mb32_rw (p : Addr) (l : List Int) (k : Nat) (hk : k < l.length) :
    mblock p (4 * l.length) (codeBytes (l.map (BitVec.ofInt 32))) ⊢
      ⌜p.toNat % 4 = 0⌝ ∗ ptsN (p + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 (l.getD k (-1))) ∗
      ∀ v : Int, ptsN (p + BitVec.ofNat 64 (4 * k)) (.own 1) rwPerm 4 (BitVec.ofInt 32 v) -∗
        mblock p (4 * l.length) (codeBytes ((l.set k v).map (BitVec.ofInt 32))) := by
  unfold mblock
  iintro ⟨%hm, M1, M2, Hq⟩
  ihave ⟨Hw4, Hqk⟩ := code_upd (l.map (BitVec.ofInt 32)) [] p k (by simpa using hk) $$ [Hq]
  · rw [List.append_nil]; iexact Hq
  isplitr; · ipureintro; omega
  have e : (l.map (BitVec.ofInt 32))[k]'(by simpa using hk) = BitVec.ofInt 32 (l.getD k (-1)) := by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [e]; iframe Hw4
  iintro %v Hw4
  isplitr; · ipureintro; simp only [List.length_set, codeBytes_length, List.length_map] at hm ⊢; omega
  try simp only [List.length_set]
  iframe M1 M2
  ihave Hq := Hqk $$ %(BitVec.ofInt 32 v) Hw4
  rw [← List.map_set, List.append_nil]; iexact Hq

omit G in
theorem tyInv_set {st : List Nat} {ss : List Int} {lt : List Nat} {k t : Nat} {v : Int} (h : tyInv st ss lt)
    (ht : t < 256) (hv1 : -1 ≤ v) (hv2 : v < lt.length) : tyInv (st.set k t) (ss.set k v) lt := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [h1], by simp [h2], h3, h4, ?_, h6, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h5 x hx
    · omega
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h7 x hx
    · omega

omit G in
theorem tyInv_st {st : List Nat} {ss : List Int} {lt : List Nat} (h : tyInv st ss lt) (a : Nat) :
    st.getD a 0 < 256 := by
  rcases Nat.lt_or_ge a st.length with ha | ha
  · exact h.2.2.2.2.1 _ (by simp [List.getD_eq_getElem?_getD, ha])
  · simp [List.getD_eq_getElem?_getD, ha]

omit G in
theorem tyInv_lt {st : List Nat} {ss : List Int} {lt : List Nat} (h : tyInv st ss lt) (a : Nat) :
    lt.getD a 0 < 256 := by
  rcases Nat.lt_or_ge a lt.length with ha | ha
  · exact h.2.2.2.2.2.1 _ (by simp [List.getD_eq_getElem?_getD, ha])
  · simp [List.getD_eq_getElem?_getD, ha]

omit G in
theorem tyInv_ss {st : List Nat} {ss : List Int} {lt : List Nat} (h : tyInv st ss lt) (a : Nat) :
    -1 ≤ ss.getD a (-1) ∧ ss.getD a (-1) < lt.length := by
  rcases Nat.lt_or_ge a ss.length with ha | ha
  · exact h.2.2.2.2.2.2 _ (by simp [List.getD_eq_getElem?_getD, ha])
  · simp [List.getD_eq_getElem?_getD, ha]; have := h.2.2.1; omega

omit G in
theorem set_getD_self (l : List Nat) (k : Nat) : l.set k (l.getD k 0) = l := by
  rcases Nat.lt_or_ge k l.length with h | h
  · simp [List.getD_eq_getElem?_getD, h]
  · exact List.set_eq_of_length_le h

set_option maxHeartbeats 8000000 in
/-- `GET_LOCAL`. -/
theorem jc_getl {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc d : Nat}
    (h : JcR x y S fp fi.codeP pc Op.GET_LOCAL d) (hfc : i.fc = fi.fc) (hpcl : pc + 2 < fi.fc.code.length)
    (hd : d < s.stype.length) (hu : fi.fc.u16 (pc + 1) < s.ltype.length) (hn : fi.fc.nlocals + d < 2 ^ 20)
    (hl : s.buf.length + 14 < 2 ^ 28) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.GET_LOCAL (exec (genInsn pc Op.GET_LOCAL d) i s) -∗
      WP (AExpr.run ⟨0x40007778#64, y, f⟩) {{ Φ }} := by
  have hu16 := u16_lt fi.fc (pc + 1)
  rw [exec_GET_LOCAL pc d i s (by rw [hfc]; unfold localOff; omega) (by rw [hfc]; unfold localOff; omega)
    (by omega) (by rw [hfc]; omega), hfc]
  unfold localOff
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
  have hu1 : y1 13 = BitVec.ofInt 64 ((fi.fc.u16 (pc + 1) : Int) * 8) := by
    have e := u16_bv fi.fc (pc + 1); simp at e; subst hy1; simp; exact e
  have h24 : y1 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    have e := u16_bv0 fi.fc (pc + 1); simp at e; subst hy1; simp [updX]; exact e
  iapply w_ldx (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 9)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, h.r2])
    (by subst hy1; simp [updX, h.r0]) (by subst hy1; simp [updX, h.r0]) hu1 (by decide) (by decide)
    (by omega) (by omega) (by subst hy1; simp [updX]; rfl) rfl (by omega)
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
  all_goals try (simp; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have e23 : y2 23 = BitVec.ofNat 64 d := by rw [hc2 23 (by decide)]; subst hy1; simp [updX]; exact h.r23
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have y13 : y3 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (d : Int)) * 8) := by
    have e := off_bv hn; simp at e
    subst hy3; simp only [updX]; simp; rw [e23, BitVec.add_comm]; exact e
  rw [exec_LDX (show 5 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  iapply w_sdx (i := i) (s := { s with buf := s.buf ++ ldxCode 5 9 ((fi.fc.u16 (pc + 1) : Int) * 8) })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, g2.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl
    (by have := ldxCode_le 5 9 ((fi.fc.u16 (pc + 1) : Int) * 8) (by omega) (by omega); simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g3.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z23 : y4 23 = BitVec.ofNat 64 d := by
    rw [hc4 23 (by decide)]; subst hy3; simp [updX]; exact e23
  have z24 : y4 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    rw [hc4 24 (by decide)]; subst hy3; simp [updX]; rw [hc2 24 (by decide)]; exact h24
  rw [exec_SDX (show 5 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  unfold jTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hdq : d < s.ssrc.length := by rw [hinv.1]; exact hd
  ihave ⟨Hlu, Hlc⟩ := mb8_rw pl s.ltype _ hu $$ Ml
  ihave ⟨Hsd, Hsc⟩ := mb8_rw ps s.stype d hd $$ Ms
  ihave ⟨%hq4, Hqd, Hqc⟩ := mb32_rw pq s.ssrc d hdq $$ Mq
  sl_step Hc with Hpl
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hlu
  all_goals try (rw [z24]; done)
  sl_step Hc with Hps
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hsd
  all_goals try (rw [z23]; done)
  sl_step Hc with Hpq
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  have hsh : y4 23 <<< 2#6 = BitVec.ofNat 64 (4 * d) := by
    rw [z23]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc with Hqd
  all_goals try (rw [hsh])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g4
  have hw : BitVec.extractLsb' 0 32 (y4 24) = BitVec.ofInt 32 ((fi.fc.u16 (pc + 1) : Nat) : Int) := by
    rw [z24]; apply BitVec.eq_of_toNat_eq; simp; all_goals omega
  rw [hw]
  ihave Ml := Hlc $$ %(s.ltype.getD (fi.fc.u16 (pc + 1)) 0) Hlu
  rw [set_getD_self]
  ihave Ms := Hsc $$ %(s.ltype.getD (fi.fc.u16 (pc + 1)) 0) Hsd
  ihave Mq := Hqc $$ %((fi.fc.u16 (pc + 1) : Nat) : Int) Hqd
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize Op.GET_LOCAL) := by
    subst hz; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; rw [hc2 18 (by decide)]
    subst hy1; simp [updX]; exact h.r18
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ ldxCode T0 S1 ((fi.fc.u16 (pc + 1) : Int) * 8) ++
          sdxCode T0 S1 (((fi.fc.nlocals : Int) + d) * 8)
      stype := s.stype.set d (s.ltype.getD (fi.fc.u16 (pc + 1)) 0)
      ssrc := s.ssrc.set d (fi.fc.u16 (pc + 1)) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG Hps Hpq Hpl Ms Mq Ml HX Hfn HXX]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG Hps Hpq Hpl Ms Mq Ml HX Hfn HJ]
    · iframe Hs Hos HS He HA HF HG HX Hfn
      isplitl [HJ]
      · rw [show T0 = 5 from rfl, show S1 = 9 from rfl]; iexact HJ
      unfold jTypes
      iexists ps; iexists pq; iexists pl
      simp only [List.length_set]
      iframe Hps Hpq Hpl Ms Mq Ml
      ipureintro
      exact tyInv_set hinv (tyInv_lt hinv _) (by omega) (by omega)
    · iapply jcX_of (s := s) (by rfl) (by rfl) (by rfl); iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW

end JuicySteak.Jit
