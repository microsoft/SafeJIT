import JuicySteak.Jit.JcFrame
import JuicySteak.Jit.BinopTop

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
      WP (AExpr.run ⟨&jump_to_pc#64, y, f⟩) {{ Φ }} := by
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
      WP (AExpr.run ⟨&jit_compile+0xf34#64, y, f⟩) {{ Φ }} := by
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
      WP (AExpr.run ⟨&jit_compile+0xf58#64, y, f⟩) {{ Φ }} := by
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
theorem set_getD_self {α : Type} (l : List α) (k : Nat) (d : α) : l.set k (l.getD k d) = l := by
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
      WP (AExpr.run ⟨&jit_compile+0x10b4#64, y, f⟩) {{ Φ }} := by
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

set_option maxHeartbeats 8000000 in
/-- The case tail `lw; bnez → j stub; j &jit_compile+0x364`. -/
theorem jc_tail2 {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {S fp fbp : Addr} {fb : List Byte} {s : JS}
    {pc : Addr} (hpc : pc = &jit_compile+0x11f0#64 ∨ pc = &jit_compile+0x14b8#64 ∨ pc = &jit_compile+0x1640#64) (hy0 : y 0 = 0)
    (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) :
    ⊢ textCode -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜∀ j, j ≠ 15 → y' j = y j⌝ -∗ jcW os S fp fbp fb s -∗
        WP (AExpr.run ⟨if s.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x8e8#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨pc, y, f⟩) {{ Φ }} := by
  iintro #Hc HW K
  unfold jcW gbW jCore jGuards
  icases HW with ⟨⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩, HXX⟩
  ihave Hn := ptsN_mv (b := S + 344) (by bv_omega) $$ Hn
  have hg64 := hg.1
  have e : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, c → (if c then a else b) = a := fun _ _ _ _ h => if_pos h
  have e' : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, ¬c → (if c then a else b) = b := fun _ _ _ _ h => if_neg h
  rcases hpc with rfl | rfl | rfl
  all_goals
    sl_step Hc with Hn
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
/-- `DUP`. -/
theorem jc_dup {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc n : Nat}
    (h : JcR x y S fp fi.codeP pc Op.DUP (n + 1)) (hfc : i.fc = fi.fc)
    (hd : n + 1 < s.stype.length) (hn : fi.fc.nlocals + (n + 1) < 2 ^ 20) (hl : s.buf.length + 14 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.DUP (exec (genInsn pc Op.DUP ((n + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x119c#64, y, f⟩) {{ Φ }} := by
  rw [exec_DUP (pc := pc) (n := n) (i := i) (s := s) (by rw [hfc]; omega)]
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, -, -, -, -, -, -, -, -, -⟩
  unfold jcW; icases HW with ⟨HG, HXX⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have e12 : y1 12 = BitVec.ofNat 64 n := by
    subst hy1; simp [updX]; rw [h.r23]; exact addiw_m1 (by omega)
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
  have e23 : y2 23 = BitVec.ofNat 64 (n + 1) := by rw [hc2 23 (by decide)]; subst hy1; simp [updX]; exact h.r23
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have y13 : y3 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + ((n : Int) + 1)) * 8) := by
    have e := off_bv hn; simp at e
    subst hy3; simp only [updX]; simp; rw [e23, BitVec.add_comm]; exact e
  iapply w_sdx (i := i) (s := { s with buf := s.buf ++ ldxCode 5 S1 (((fi.fc.nlocals : Int) + n) * 8) })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, g2.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl
    (by have := ldxCode_le 5 S1 (((fi.fc.nlocals : Int) + n) * 8) (by omega) (by omega); simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g3.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z23 : y4 23 = BitVec.ofNat 64 (n + 1) := by
    rw [hc4 23 (by decide)]; subst hy3; simp [updX]; exact e23
  rw [exec_SDX (show 5 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  unfold jTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hdq : n + 1 < s.ssrc.length := by rw [hinv.1]; exact hd
  ihave ⟨Hsn, Hsc⟩ := mb8_rw ps s.stype n (by omega) $$ Ms
  sl_step Hc with Hps
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsn
  all_goals try (rw [z23]; bv_omega)
  ihave Ms := Hsc $$ %(s.stype.getD n 0) Hsn
  rw [set_getD_self]
  ihave ⟨Hsd, Hsc⟩ := mb8_rw ps s.stype (n + 1) hd $$ Ms
  sl_step Hc with Hsd
  all_goals try (rw [z23]; done)
  ihave ⟨%hq4, Hqn, Hqc⟩ := mb32_rw pq s.ssrc n (by omega) $$ Mq
  sl_step Hc with Hpq
  all_goals try (rw [g4.r2]; bv_omega)
  have hsh : y4 23 <<< 2#6 = BitVec.ofNat 64 (4 * (n + 1)) := by
    rw [z23]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc
  sl_step Hc with Hqn
  all_goals try (rw [hsh]; bv_omega)
  ihave Mq := Hqc $$ %(s.ssrc.getD n (-1)) Hqn
  rw [set_getD_self]
  ihave ⟨%hq4', Hqd, Hqc⟩ := mb32_rw pq s.ssrc (n + 1) hdq $$ Mq
  sl_step Hc with Hqd
  all_goals try (rw [hsh])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g4
  have hw : ∀ v : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by intro v; bv_decide
  rw [hw]
  ihave Ms := Hsc $$ %(s.stype.getD n 0) Hsd
  ihave Mq := Hqc $$ %(s.ssrc.getD n (-1)) Hqd
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize Op.DUP) := by
    subst hz; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; rw [hc2 18 (by decide)]
    subst hy1; simp [updX]; exact h.r18
  iapply jc_tail2 (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ ldxCode T0 S1 (((fi.fc.nlocals : Int) + n) * 8) ++
          sdxCode T0 S1 (((fi.fc.nlocals : Int) + (n + 1)) * 8)
      stype := s.stype.set (n + 1) (s.stype.getD n 0), ssrc := s.ssrc.set (n + 1) (s.ssrc.getD n (-1)) })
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
      exact tyInv_set hinv (tyInv_st hinv _) (tyInv_ss hinv n).1 (tyInv_ss hinv n).2
    · iapply jcX_of (s := s) (by rfl) (by rfl) (by rfl); iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW

set_option maxHeartbeats 8000000 in
/-- The case tail `lw; j &jit_compile+0xb28; beqz → &jit_compile+0x364; j stub` (after `DUP2`). -/
theorem jc_tail3 {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {S fp fbp : Addr} {fb : List Byte} {s : JS}
    (hy0 : y 0 = 0) (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) :
    ⊢ textCode -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜∀ j, j ≠ 15 → y' j = y j⌝ -∗ jcW os S fp fbp fb s -∗
        WP (AExpr.run ⟨if s.guards.length = 0 then &jit_compile+0x364#64 else &jit_compile+0x8e8#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x1194#64, y, f⟩) {{ Φ }} := by
  iintro #Hc HW K
  unfold jcW gbW jCore jGuards
  icases HW with ⟨⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hg, Hg, Hn, Ht⟩, HT⟩, HX, Hfn⟩, HXX⟩
  ihave Hn := ptsN_mv (b := S + 344) (by bv_omega) $$ Hn
  have hg64 := hg.1
  have e : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, c → (if c then a else b) = a := fun _ _ _ _ h => if_pos h
  have e' : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, ¬c → (if c then a else b) = b := fun _ _ _ _ h => if_neg h
  sl_step Hc with Hn
  all_goals try (rw [hy2]; bv_omega)
  sl_step Hc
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

omit G in
theorem addiw_p1 {n : Nat} (h : n + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n + 1#64)) = BitVec.ofNat 64 (n + 1) := by
  have e : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
    apply BitVec.eq_of_toNat_eq; simp
  have hv : BitVec.ofNat 64 (n + 1) < 2147483648#64 := by
    rw [BitVec.lt_def]; simp; omega
  rw [e]; generalize BitVec.ofNat 64 (n + 1) = v at hv ⊢; bv_decide

/-- The state after one iteration of the `DUP2` loop. -/
def dup2It (nl j : Nat) (s : JS) : JS := { s with
  buf := s.buf ++ ldxCode T0 S1 (((nl : Int) + j) * 8) ++ sdxCode T0 S1 (((nl : Int) + (j + 2)) * 8)
  stype := s.stype.set (j + 2) (s.stype.getD j 0), ssrc := s.ssrc.set (j + 2) (s.ssrc.getD j (-1)) }

set_option maxHeartbeats 8000000 in
/-- One iteration of the `DUP2` loop (from `&jit_compile+0x1134` to the `bne`). -/
theorem jc_dup2_it {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc j : Nat}
    (g : JcB x y S fp pc) (h23 : y 23 = BitVec.ofNat 64 (j + 2)) (h24 : y 24 = BitVec.ofNat 64 (j + 2))
    (hfc : i.fc = fi.fc) (hd : j + 2 < s.stype.length) (hn : fi.fc.nlocals + (j + 2) < 2 ^ 20)
    (hl : s.buf.length + 14 < 2 ^ 28) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜JcB x y' S fp pc ∧ y' 23 = BitVec.ofNat 64 (j + 3) ∧ y' 24 = BitVec.ofNat 64 (j + 3) ∧
          y' 18 = y 18 ∧ y' 27 = y 27⌝ -∗
        jcW os S fp fbp fb (dup2It fi.fc.nlocals j s) -∗ WP (AExpr.run ⟨&jit_compile+0x1190#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x1134#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, -, -, -, -, -, -, -, -, -⟩
  unfold jcW; icases HW with ⟨HG, HXX⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  have e12 : y1 12 = BitVec.ofNat 64 j := by
    subst hy1; simp [updX]; rw [h23]; exact addiw_m2 (by omega)
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (k := j)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, g.r2])
    (by subst hy1; simp [updX, g.r0]) e12 (by decide) (by rw [hfc]; omega)
    (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [Hnl] [HG]
  · rw [hfc]; iexact Hnl
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2, loadStack_exec, hfc, exec_LDX (show 5 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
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
  have e23 : y2 23 = BitVec.ofNat 64 (j + 2) := by rw [hc2 23 (by decide)]; subst hy1; simp [updX]; exact h23
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have y13 : y3 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + ((j : Int) + 2)) * 8) := by
    have e := off_bv hn; simp at e
    subst hy3; simp only [updX]; simp; rw [e23, BitVec.add_comm]; exact e
  iapply w_sdx (i := i) (s := { s with buf := s.buf ++ ldxCode 5 S1 (((fi.fc.nlocals : Int) + j) * 8) })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, g2.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl
    (by have := ldxCode_le 5 S1 (((fi.fc.nlocals : Int) + j) * 8) (by omega) (by omega); simp; omega)
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g3.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z23 : y4 23 = BitVec.ofNat 64 (j + 2) := by
    rw [hc4 23 (by decide)]; subst hy3; simp [updX]; exact e23
  have z24 : y4 24 = BitVec.ofNat 64 (j + 2) := by
    rw [hc4 24 (by decide)]; subst hy3; simp [updX]; rw [hc2 24 (by decide)]; subst hy1; simp [updX]; exact h24
  rw [exec_SDX (show 5 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  unfold jTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  have hdq : j + 2 < s.ssrc.length := by rw [hinv.1]; exact hd
  ihave ⟨Hsn, Hsc⟩ := mb8_rw ps s.stype j (by omega) $$ Ms
  sl_step Hc with Hps
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsn
  all_goals try (rw [z24]; bv_omega)
  ihave Ms := Hsc $$ %(s.stype.getD j 0) Hsn
  rw [set_getD_self]
  ihave ⟨Hsd, Hsc⟩ := mb8_rw ps s.stype (j + 2) hd $$ Ms
  sl_step Hc
  sl_step Hc with Hsd
  all_goals try (rw [z24]; bv_omega)
  ihave ⟨%hq4, Hqn, Hqc⟩ := mb32_rw pq s.ssrc j (by omega) $$ Mq
  sl_step Hc with Hpq
  all_goals try (rw [g4.r2]; bv_omega)
  have hsh : y4 24 <<< 2#6 = BitVec.ofNat 64 (4 * (j + 2)) := by
    rw [z24]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc
  sl_step Hc with Hqn
  all_goals try (rw [hsh]; bv_omega)
  ihave Mq := Hqc $$ %(s.ssrc.getD j (-1)) Hqn
  rw [set_getD_self]
  ihave ⟨%hq4', Hqd, Hqc⟩ := mb32_rw pq s.ssrc (j + 2) hdq $$ Mq
  sl_step Hc with Hqd
  all_goals try (rw [hsh])
  sl_regs z hz
  have hw : ∀ v : BitVec 32, BitVec.extractLsb' 0 32 (BitVec.signExtend 64 v) = v := by intro v; bv_decide
  rw [hw]
  ihave Ms := Hsc $$ %(s.stype.getD j 0) Hsd
  ihave Mq := Hqc $$ %(s.ssrc.getD j (-1)) Hqd
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g4
  have p18 : z 18 = y 18 := by
    subst hz; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; rw [hc2 18 (by decide)]
    subst hy1; simp [updX]
  have p27 : z 27 = y 27 := by
    subst hz; simp [updX]; rw [hc4 27 (by decide)]; subst hy3; simp [updX]; rw [hc2 27 (by decide)]
    subst hy1; simp [updX]
  have p23 : z 23 = BitVec.ofNat 64 (j + 3) := by
    subst hz; simp [updX]; rw [z23]; exact addiw_p1 (by omega)
  have p24 : z 24 = BitVec.ofNat 64 (j + 3) := by
    subst hz; simp [updX]; rw [z24]; apply BitVec.eq_of_toNat_eq; simp; try omega
  iapply K $$ %z %⟨gz, p23, p24, p18, p27⟩
  unfold dup2It; isplitl [Hs Hos HS He HA HF HG Hps Hpq Hpl Ms Mq Ml HX Hfn HJ]
  · iframe Hs Hos HS He HA HF HG HX Hfn
    isplitl [HJ]
    · rw [show T0 = 5 from rfl, show S1 = 9 from rfl]; iexact HJ
    iexists ps; iexists pq; iexists pl
    simp only [List.length_set]
    iframe Hps Hpq Hpl Ms Mq Ml
    ipureintro
    exact tyInv_set hinv (tyInv_st hinv _) (tyInv_ss hinv j).1 (tyInv_ss hinv j).2
  · iapply jcX_of (s := s) (by rfl) (by rfl) (by rfl); iexact HXX

omit G in
theorem dup2It_eq (nl n : Nat) (s : JS) : dup2It nl (n + 1) (dup2It nl n s) = { s with
    buf := s.buf ++ ldxCode T0 S1 (((nl : Int) + n) * 8) ++ sdxCode T0 S1 (((nl : Int) + (n + 2)) * 8) ++
      ldxCode T0 S1 (((nl : Int) + (n + 1)) * 8) ++ sdxCode T0 S1 (((nl : Int) + (n + 2 + 1)) * 8),
    stype := (s.stype.set (n + 2) (s.stype.getD n 0)).set (n + 3) (s.stype.getD (n + 1) 0),
    ssrc := (s.ssrc.set (n + 2) (s.ssrc.getD n (-1))).set (n + 3) (s.ssrc.getD (n + 1) (-1)) } := by
  have e1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by push_cast; rfl
  have e2 : (n : Int) + 1 + 2 = (n : Int) + 2 + 1 := by omega
  have e3 : ((n + 1 : Nat) + 2) = n + 3 := by omega
  have g1 : (s.stype.set (n + 2) (s.stype.getD n 0)).getD (n + 1) 0 = s.stype.getD (n + 1) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_set]
  have g2 : (s.ssrc.set (n + 2) (s.ssrc.getD n (-1))).getD (n + 1) (-1) = s.ssrc.getD (n + 1) (-1) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_set]
  simp only [dup2It, e1, e2, e3, g1, g2]

set_option maxHeartbeats 8000000 in
/-- `DUP2`. -/
theorem jc_dup2 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc n : Nat}
    (h : JcR x y S fp fi.codeP pc Op.DUP2 (n + 2)) (hfc : i.fc = fi.fc)
    (hd : n + 3 < s.stype.length) (hn : fi.fc.nlocals + (n + 3) < 2 ^ 20) (hl : s.buf.length + 22 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.DUP2 (exec (genInsn pc Op.DUP2 ((n + 2 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x112c#64, y, f⟩) {{ Φ }} := by
  rw [exec_DUP2 (pc := pc) (n := n) (i := i) (s := s) (by rw [hfc]; omega), hfc, ← dup2It_eq]
  iintro #Hc #HR #HΦ #Hfn HW K
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  iapply jc_dup2_it (i := i) (j := n) g1 (by subst hy1; simp [updX]; exact h.r23)
    (by subst hy1; simp [updX]; exact h.r23) hfc (by omega) (by omega) (by omega) hS hpm hfp
    $$ Hc HR HΦ Hfn HW
  iintro %y2 ⟨%g2, %a23, %a24, %a18, %a27⟩ HW
  have b27 : y2 27 = BitVec.ofNat 64 (n + 4) := by
    rw [a27]; subst hy1; simp [updX]; rw [h.r23]; apply BitVec.eq_of_toNat_eq; simp; try omega
  sl_step Hc
  sl_cases c
  rotate_left
  · skip
    exfalso; apply c; intro e; rw [b27, a24] at e; have := congrArg BitVec.toNat e; simp at this; omega
  have hl2 : (dup2It fi.fc.nlocals n s).buf.length + 14 < 2 ^ 28 := by
    have := ldxCode_le T0 S1 (((fi.fc.nlocals : Int) + n) * 8) (by omega) (by omega)
    have := sdxCode_le T0 S1 (((fi.fc.nlocals : Int) + (n + 2)) * 8) (by omega) (by omega)
    simp [dup2It]; omega
  iapply jc_dup2_it (i := i) (j := n + 1) g2 a23 a24 hfc (by simp [dup2It]; omega) (by omega) hl2 hS hpm hfp
    $$ Hc HR HΦ Hfn HW
  iintro %y3 ⟨%g3, %b23, %b24, %b18, %b27'⟩ HW
  sl_step Hc
  sl_cases c
  · skip
    exfalso; apply c; rw [b27', b27, b24]
  have z18 : y3 18 = BitVec.ofNat 64 (pc + opSize Op.DUP2) := by
    rw [b18, a18]; subst hy1; simp [updX]; exact h.r18
  iapply jc_tail3 (y := y3) g3.r0 g3.r2 hS $$ Hc HW
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 g3 (by rw [z18]; simp) hy') HW

/-- Clear the entries equal to `u` in `[k, n)`. -/
def clr (l : List Int) (u : Int) (k n : Nat) : List Int :=
  l.mapIdx fun i a => if k ≤ i ∧ i < n ∧ a = u then -1 else a

omit G in
theorem clr_step (l : List Int) (u : Int) (k n : Nat) (hk : k < n) (hn : n ≤ l.length) :
    clr (l.set k (if l.getD k (-1) = u then -1 else l.getD k (-1))) u (k + 1) n = clr l u k n := by
  apply List.ext_getElem (by simp [clr])
  intro i h1 h2
  simp only [clr, List.getElem_mapIdx, List.getElem_set]
  have hk' : k < l.length := by omega
  by_cases e : k = i
  · subst e; simp [List.getD_eq_getElem?_getD, hk']
    by_cases c : l[k] = u <;> simp [c] <;> omega
  · simp [e]
    by_cases c : k + 1 ≤ i <;> by_cases c' : k ≤ i <;> simp [c, c'] <;> omega

omit G in
theorem clr_done (l : List Int) (u : Int) (n : Nat) : clr l u n n = l := by
  apply List.ext_getElem (by simp [clr])
  intro i h1 h2; simp [clr]; omega

omit G in
theorem sext_ofInt32 (v : Int) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega)]
  simp [BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

omit G in
theorem ofInt64_inj (v u : Int) (h1 : -2 ^ 31 ≤ v) (h2 : v < 2 ^ 31) (h3 : -2 ^ 31 ≤ u) (h4 : u < 2 ^ 31) :
    BitVec.ofInt 64 v = BitVec.ofInt 64 u ↔ v = u := by
  constructor
  · intro e; have := congrArg BitVec.toInt e
    simp [BitVec.toInt_ofInt] at this
    rw [Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)] at this
    exact this
  · intro e; rw [e]

omit G in
theorem sext_eq_u (v : Int) (u : Nat) (h1 : -1 ≤ v) (h2 : v < 2 ^ 28) (hu : u < 65536) :
    (BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofNat 64 u) ↔ v = u := by
  rw [sext_ofInt32 _ (by omega) (by omega), ← BitVec.ofInt_natCast,
    ofInt64_inj _ _ (by omega) (by omega) (by omega) (by omega)]

omit G in
theorem pq_off_inj (pq : BitVec 64) (a b : Nat) (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    (pq + BitVec.ofNat 64 (4 * a) = pq + BitVec.ofNat 64 (4 * b)) ↔ a = b := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_add] at this; omega
  · intro e; rw [e]

omit G in
theorem pq_off_succ (pq : BitVec 64) (a : Nat) :
    pq + BitVec.ofNat 64 (4 * a) + 4#64 = pq + BitVec.ofNat 64 (4 * (a + 1)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

omit G in
theorem sw_m1 : BitVec.extractLsb' 0 32 (18446744073709551615#64) = BitVec.ofInt 32 (-1) := by decide

omit G in
theorem setl_bounds (l : List Int) (k : Nat) (u : Nat) (hu : u < 65536)
    (hl : ∀ v ∈ l, -1 ≤ v ∧ v < 2 ^ 28) :
    ∀ v ∈ l.set k (if l.getD k (-1) = u then -1 else l.getD k (-1)), -1 ≤ v ∧ v < 2 ^ 28 := by
  intro v hv
  rcases List.mem_or_eq_of_mem_set hv with h | h
  · exact hl _ h
  · subst h
    by_cases c : l.getD k (-1) = u
    · rw [if_pos c]; constructor <;> omega
    · simp only [c, if_false]
      by_cases hk : k < l.length
      · exact hl _ (by simp [List.getD_eq_getElem?_getD, hk])
      · simp [List.getD_eq_getElem?_getD, hk]

set_option maxHeartbeats 8000000 in
/-- The `ssrc` clearing loop of `SET_LOCAL` (`&jit_compile+0x107c`), from index `k` to `n`. -/
theorem setl_loop {f : Nat → BitVec 64} {Φ : Byte → IP} {pq : Addr} {u n : Nat} (hu : u < 65536) :
    ∀ (m : Nat) (x : Nat → BitVec 64) (l : List Int) (k : Nat), k + m = n → 0 < m → n ≤ l.length →
    (∀ v ∈ l, -1 ≤ v ∧ v < 2 ^ 28) → x 0 = 0 → x 11 = 18446744073709551615#64 →
    x 27 = BitVec.ofNat 64 u → x 14 = pq + BitVec.ofNat 64 (4 * k) → x 15 = pq + BitVec.ofNat 64 (4 * (k + 1)) →
    x 12 = pq + BitVec.ofNat 64 (4 * n) → n < 2 ^ 28 →
    ⊢ textCode -∗ mblock pq (4 * l.length) (codeBytes (l.map (BitVec.ofInt 32))) -∗
      (∀ y, ⌜∀ j, j ≠ 13 → j ≠ 14 → j ≠ 15 → y j = x j⌝ -∗
        mblock pq (4 * l.length) (codeBytes ((clr l u k n).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run ⟨&jit_compile+0x1090#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x107c#64, x, f⟩) {{ Φ }}
  | 0, _, _, _, _, hm, _, _, _, _, _, _, _, _, _ => absurd hm (by omega)
  | m + 1, x, l, k, hk, _, hn, hl, hx0, h11, h27, h14, h15, h12, hN => by
    iintro #Hc Mq K
    have hkl : k < l.length := by omega
    have hv := hl _ (show l.getD k (-1) ∈ l by simp [List.getD_eq_getElem?_getD, hkl])
    ihave ⟨%hq4, Hq, Hqc⟩ := mb32_rw pq l k hkl $$ Mq
    sl_step Hc with Hq
    all_goals try exact h14
    sl_step Hc
    simp only [h27, sext_eq_u _ _ hv.1 hv.2 hu]
    by_cases c : l.getD k (-1) = ↑u
    case' pos =>
      simp only [c, not_true, if_false]
      sl_step Hc with Hq
      all_goals try exact h14
      rw [h11, sw_m1]
      ihave Mq := Hqc $$ %(-1 : Int) Hq
      have e : (-1 : Int) = (if l.getD k (-1) = ↑u then -1 else l.getD k (-1)) := (if_pos c).symm
      rw [e]; clear e
      generalize BitVec.signExtend 64 (BitVec.ofInt 32 (↑u : Int)) = v13
    case' neg =>
      simp only [c, not_false_eq_true, if_true]
      ihave Mq := Hqc $$ %(l.getD k (-1)) Hq
      rw [show l.set k (l.getD k (-1)) = l.set k (if l.getD k (-1) = ↑u then -1 else l.getD k (-1)) by
        rw [if_neg c]]
      generalize BitVec.signExtend 64 (BitVec.ofInt 32 (l.getD k (-1))) = v13
    all_goals
      sl_step Hc
      sl_step Hc
      simp only [h12, h15, pq_off_inj _ _ _ (show n < 2 ^ 62 by omega) (show k + 1 < 2 ^ 62 by omega)]
      by_cases hm : m = 0
      · rw [if_neg (show ¬¬n = k + 1 by omega)]
        have hc : clr l u k n = l.set k (if l.getD k (-1) = ↑u then -1 else l.getD k (-1)) := by
          rw [← clr_step l _ k n (by omega) hn, show k + 1 = n by omega, clr_done]
        rw [hc]
        iapply K
        · ipureintro; intro j a b c; simp [updX, a, b]
        · iexact Mq
      · rw [if_pos (show ¬n = k + 1 by omega)]
        sl_step Hc
        have hL : (l.set k (if l.getD k (-1) = ↑u then -1 else l.getD k (-1))).length = l.length := by simp
        have IH := setl_loop (f := f) (Φ := Φ) (pq := pq) hu m
          (updX (updX (updX x 13 v13) 14 (pq + BitVec.ofNat 64 (4 * (k + 1)))) 15 (x 15 + 4#64))
          (l.set k (if l.getD k (-1) = ↑u then -1 else l.getD k (-1))) (k + 1)
          (by omega) (by omega) (by rw [hL]; omega) (setl_bounds l k u hu hl)
          (by simp [updX, hx0]) (by simp [updX, h11]) (by simp [updX, h27]) (by simp [updX])
          (by simp [updX, h15, pq_off_succ]) (by simp [updX, h12]) hN
        rw [hL] at IH
        iapply IH $$ Hc Mq
        iintro %y %hy M
        rw [clr_step l _ k n (by omega) hn]
        iapply K
        · ipureintro; intro j a b c; rw [hy j a b c]; simp [updX, a, b, c]
        · iexact M

omit G in
theorem slt_n (n : Nat) (hN : n < 2 ^ 28) : (!BitVec.slt 0 (BitVec.ofNat 64 n)) = true ↔ n = 0 := by
  rcases n with _ | n
  · decide
  · simp only [BitVec.slt, Bool.not_eq_true', decide_eq_false_iff_not]
    simp [BitVec.toInt_eq_toNat_cond]; omega

theorem setl_a2 (pq : BitVec 64) (n : Nat) (h1 : 0 < n) (hN : n < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (n + 1) + 18446744073709551614#64)) <<< 32#6
      >>> 30#6 + (pq + 4#64) = pq + BitVec.ofNat 64 (4 * n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show m + 1 + 1 = m + 2 by omega, addiw_m2 (by omega)]
  have e4 : BitVec.ofNat 64 m <<< 32#6 >>> 30#6 = BitVec.ofNat 64 (4 * m) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]; omega
  rw [e4]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

set_option maxHeartbeats 8000000 in
/-- The `ssrc` clearing of `SET_LOCAL` (`&jit_compile+0x1054`): clear the entries `= u` below `n`. -/
theorem setl_clear {f : Nat → BitVec 64} {Φ : Byte → IP} {S pq : Addr} {u n : Nat} (hu : u < 65536)
    (l : List Int) (hn : n ≤ l.length) (hN : n < 2 ^ 28) (hl : ∀ v ∈ l, -1 ≤ v ∧ v < 2 ^ 28)
    (x : Nat → BitVec 64) (h0 : x 0 = 0) (h2 : x 2 = S) (h15 : x 15 = BitVec.ofNat 64 n)
    (h23 : x 23 = BitVec.ofNat 64 (n + 1)) (h27 : x 27 = BitVec.ofNat 64 u) (hS : S.toNat % 16 = 0) :
    ⊢ textCode -∗ ptsN (S + 32#64 + 328#64) (.own 1) rwPerm 8 pq -∗
      mblock pq (4 * l.length) (codeBytes (l.map (BitVec.ofInt 32))) -∗
      (∀ y, ⌜∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 14 → j ≠ 15 → y j = x j⌝ -∗
        ptsN (S + 32#64 + 328#64) (.own 1) rwPerm 8 pq -∗
        mblock pq (4 * l.length) (codeBytes ((clr l u 0 n).map (BitVec.ofInt 32))) -∗
        WP (AExpr.run ⟨&jit_compile+0x1090#64, y, f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&jit_compile+0x1054#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hpq Mq K
  sl_step Hc
  rw [h15]
  by_cases hn0 : n = 0
  · rw [if_pos ((slt_n n hN).2 hn0)]
    subst hn0
    rw [clr_done]
    iapply K $$ %x %(fun _ _ _ _ _ _ => rfl) Hpq Mq
  rw [if_neg (fun e => hn0 ((slt_n n hN).1 e))]
  sl_step Hc with Hpq
  all_goals try (rw [h2]; bv_omega)
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  iapply setl_loop hu n y l 0 (by omega) (by omega) hn hl (by subst hy; simp [updX, h0])
    (by subst hy; simp [updX]) (by subst hy; simp [updX, h27]) (by subst hy; simp [updX])
    (by subst hy; simp [updX]) (by subst hy; simp [updX, h23]; exact setl_a2 pq n (by omega) hN) hN $$ Hc Mq
  iintro %z %hz Mq
  have hzx : ∀ j, j ≠ 11 → j ≠ 12 → j ≠ 13 → j ≠ 14 → j ≠ 15 → z j = x j := by
    intro j a b c d e
    rw [hz j c d e]; subst hy; simp [updX, a, b, d, e]
  iapply K $$ %z %hzx Hpq Mq

omit G in
theorem clr_eq (l : List Int) (u : Int) (n : Nat) :
    clr l u 0 n = (List.range l.length).map fun k => if k < n ∧ l.getD k (-1) = u then -1 else l.getD k (-1) := by
  apply List.ext_getElem (by simp [clr])
  intro i h1 h2
  simp [clr, List.getD_eq_getElem?_getD]
  simp [clr] at h1
  simp [h1]

omit G in
theorem tyInv_setl {st : List Nat} {ss : List Int} {lt : List Nat} (h : tyInv st ss lt) (u : Int) (n k t : Nat)
    (ht : t < 256) : tyInv st (clr ss u 0 n) (lt.set k t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simp [clr, h1], h2, by simp [h3], by simp [h4], h5, ?_, ?_⟩
  · intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | hx
    · exact h6 x hx
    · omega
  · intro x hx
    simp only [clr, List.mem_mapIdx] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have := h7 _ (List.getElem_mem hi)
    simp only [List.length_set]
    split <;> omega

set_option maxHeartbeats 8000000 in
/-- `SET_LOCAL`. -/
theorem jc_setl {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc n : Nat}
    (h : JcR x y S fp fi.codeP pc Op.SET_LOCAL (n + 1)) (hfc : i.fc = fi.fc)
    (hpcl : pc + 2 < fi.fc.code.length) (hd : n < s.stype.length) (hu : fi.fc.u16 (pc + 1) < s.ltype.length)
    (hn : fi.fc.nlocals + n < 2 ^ 20) (hl : s.buf.length + 14 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.SET_LOCAL (exec (genInsn pc Op.SET_LOCAL ((n + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x1010#64, y, f⟩) {{ Φ }} := by
  have hu16 := u16_lt fi.fc (pc + 1)
  rw [exec_SET_LOCAL (pc := pc) (n := n) (i := i) (s := s) (by rw [hfc]; omega), hfc]
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, -, #Hcode, -⟩
  ihave ⟨#Hb2, -⟩ := bytesQ_read _ (pc + 2) fi.codeP (by omega) $$ Hcode
  ihave ⟨#Hb1, -⟩ := bytesQ_read _ (pc + 1) fi.codeP (by omega) $$ Hcode
  unfold jcW jcX; icases HW with ⟨HG, Hsl, ⟨%w, Hsp⟩, HPM, HDE, Hfb⟩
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
  sl_step Hc with Hsp
  all_goals try exact h.r2
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have e12 : y1 12 = BitVec.ofNat 64 n := by
    subst hy1; simp [updX]; rw [h.r23]
    exact addiw_m1 (by omega)
  have h24a : y1 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    have e := u16_bv0 fi.fc (pc + 1); simp at e; subst hy1; simp [updX]; exact e
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (k := n)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, h.r2])
    (by subst hy1; simp [updX, h.r0]) e12 (by decide) (by rw [hfc]; omega)
    (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [Hnl] [HG]
  · rw [hfc]; iexact Hnl
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  rw [g1.r2, loadStack_exec]
  try rw [hfc]
  rw [exec_LDX (show 5 < 32 by decide) (show S1 < 32 by decide) _ (by omega) (by omega)]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have hu3 : y3 13 = BitVec.ofInt 64 ((fi.fc.u16 (pc + 1) : Int) * 8) := by
    have e := u16_bv fi.fc (pc + 1); simp at e
    subst hy3; simp [updX]; rw [hc2 24 (by decide)]; subst hy1; simp [updX]; exact e
  unfold localOff
  iapply w_sdx (i := i) (s := { s with buf := s.buf ++ ldxCode 5 S1 (((fi.fc.nlocals : Int) + n) * 8) })
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, g2.r0]) hu3 (by decide) (by decide)
    (by omega) (by omega)
    (by subst hy3; simp [updX]; rfl) rfl
    (by have := ldxCode_le 5 S1 (((fi.fc.nlocals : Int) + n) * 8) (by omega) (by omega); simp; omega)
    $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  rw [exec_SDX (show 5 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega), g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  unfold jTypes
  icases HT with ⟨%ps, %pq, %pl, %hinv, Hps, Hpq, Hpl, Ms, Mq, Ml⟩
  sl_step Hc with Hsp
  all_goals try exact g4.r2
  sl_step Hc
  sl_regs y5 hy5
  have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
  have h15 : y5 15 = BitVec.ofNat 64 n := by
    subst hy5; simp [updX]; rw [h.r23]; exact addiw_m1 (by omega)
  have h23 : y5 23 = BitVec.ofNat 64 (n + 1) := by
    subst hy5; simp [updX]; rw [hc4 23 (by decide)]; subst hy3; simp [updX]; rw [hc2 23 (by decide)]
    subst hy1; simp [updX]; exact h.r23
  have h24 : y5 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    subst hy5; simp [updX]; rw [hc4 24 (by decide)]; subst hy3; simp [updX]; rw [hc2 24 (by decide)]; exact h24a
  have h27 : y5 27 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    subst hy5; simp [updX]; rw [hc4 24 (by decide)]; subst hy3; simp [updX]; rw [hc2 24 (by decide)]; exact h24a
  have hdq : n ≤ s.ssrc.length := by have := hinv.1; simp at this; omega
  have hN : n < 2 ^ 28 := by have := hinv.2.1; simp at this; omega
  have hlb : ∀ v ∈ s.ssrc, -1 ≤ v ∧ v < 2 ^ 28 := fun v hv => by
    have := hinv.2.2.2.2.2.2 v hv; have := hinv.2.2.2.1; omega
  iapply setl_clear hu16 s.ssrc hdq hN hlb y5 g5.r0 g5.r2 h15 h23 h27 hS $$ Hc Hpq Mq
  iintro %y6 %hy6 Hpq Mq
  have i2 : y6 2 = S := by rw [hy6 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g5.r2
  have i23 : y6 23 = BitVec.ofNat 64 (n + 1) := by
    rw [hy6 23 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h23
  have i24 : y6 24 = BitVec.ofNat 64 (fi.fc.u16 (pc + 1)) := by
    rw [hy6 24 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h24
  ihave ⟨Hlu, Hlc⟩ := mb8_rw pl s.ltype _ hu $$ Ml
  ihave ⟨Hsn, Hsc⟩ := mb8_rw ps s.stype n hd $$ Ms
  sl_step Hc with Hps
  all_goals try (rw [i2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hsn
  all_goals try (rw [i23]; bv_omega)
  sl_step Hc with Hpl
  all_goals try (rw [i2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hlu
  all_goals try (rw [i24]; done)
  sl_regs z hz
  have g6 : JcB x y6 S fp pc := by
    have e : y6 = updX (updX (updX (updX (updX y5 11 (y6 11)) 12 (y6 12)) 13 (y6 13)) 14 (y6 14)) 15 (y6 15) := by
      funext j
      by_cases a : j = 15; · subst a; simp [updX]
      by_cases b : j = 14; · subst b; simp [updX]
      by_cases c : j = 13; · subst c; simp [updX]
      by_cases d : j = 12; · subst d; simp [updX]
      by_cases e : j = 11; · subst e; simp [updX]
      simp [updX, a, b, c, d, e]; exact hy6 j e d c b a
    rw [e]; jcb; exact g5
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g6
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize Op.SET_LOCAL) := by
    subst hz; simp [updX]; rw [hy6 18 (by decide) (by decide) (by decide) (by decide) (by decide)]
    subst hy5; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; rw [hc2 18 (by decide)]
    subst hy1; simp [updX]; exact h.r18
  ihave Ml := Hlc $$ %(s.stype.getD n 0) Hlu
  ihave Ms := Hsc $$ %(s.stype.getD n 0) Hsn
  rw [set_getD_self, ← clr_eq]
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ ldxCode T0 S1 (((fi.fc.nlocals : Int) + n) * 8) ++
          sdxCode T0 S1 ((fi.fc.u16 (pc + 1) : Int) * 8)
      ssrc := clr s.ssrc (fi.fc.u16 (pc + 1) : Int) 0 n
      ltype := s.ltype.set (fi.fc.u16 (pc + 1)) (s.stype.getD n 0) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG Hps Hpq Hpl Ms Mq Ml HX Hfn Hsl Hsp HPM HDE Hfb]
  · unfold jcW gbW jCore jcX; isplitl [Hs Hos HS He HA HF HG Hps Hpq Hpl Ms Mq Ml HX Hfn HJ]
    · iframe Hs Hos HS He HA HF HG HX Hfn
      isplitl [HJ]
      · rw [show T0 = 5 from rfl, show S1 = 9 from rfl]; iexact HJ
      unfold jTypes
      iexists ps; iexists pq; iexists pl
      have hcl : (clr s.ssrc (fi.fc.u16 (pc + 1) : Int) 0 n).length = s.ssrc.length := by simp [clr]
      simp only [List.length_set, hcl]
      iframe Hps Hpq Hpl Ms Mq Ml
      ipureintro
      exact tyInv_setl hinv _ _ _ _ (tyInv_st hinv _)
    · iframe Hsl HPM HDE Hfb; iexists _; iexact Hsp
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW

set_option maxHeartbeats 8000000 in
/-- The common end of `CONST` (`&jit_compile+0x1448`): store the value and the type `s11`. -/
theorem jc_cst_tail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc d t : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize Op.CONST))
    (h23 : y 23 = BitVec.ofNat 64 d) (h27 : y 27 = BitVec.ofNat 64 t) (ht : t < 256) (hfc : i.fc = fi.fc)
    (hd : d < s.stype.length) (hn : fi.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 7 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.CONST (0, { s with
        buf := s.buf ++ sdxCode T0 S1 (((fi.fc.nlocals : Int) + d) * 8),
        stype := s.stype.set d t, ssrc := s.ssrc.set d (-1) }) -∗
      WP (AExpr.run ⟨&jit_compile+0x1448#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, -, #Hcode, -⟩
  unfold jcW; icases HW with ⟨HG, HXX⟩
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  sl_step Hc with Hfn
  all_goals try (rw [g.r2]; rfl)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hnl
  all_goals try (simp [updX]; done)
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g
  have y13 : y3 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (d : Int)) * 8) := by
    have e := off_bv hn; simp at e
    subst hy3; simp only [updX]; simp; rw [h23, BitVec.add_comm]; exact e
  iapply w_sdx (i := i) (s := s)
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 5) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g.r2])
    (by subst hy3; simp [updX, g.r0]) (by subst hy3; simp [updX, g.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl hl
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g3.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z23 : y4 23 = BitVec.ofNat 64 d := by
    rw [hc4 23 (by decide)]; subst hy3; simp [updX]; exact h23
  have z27 : y4 27 = BitVec.ofNat 64 t := by
    rw [hc4 27 (by decide)]; subst hy3; simp [updX]; exact h27
  rw [exec_SDX (show 5 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) d t
    (by simpa using hd) ht $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z23]; done)
  sl_step Hc
  sl_step Hc with Hpq
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  have hsh : y4 23 <<< 2#6 = BitVec.ofNat 64 (4 * d) := by
    rw [z23]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc with Hw4
  all_goals try (rw [hsh])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g4
  have hb : BitVec.extractLsb' 0 8 (y4 27) = BitVec.ofNat 8 t := by
    rw [z27]; apply BitVec.eq_of_toNat_eq; simp
  have hw : BitVec.extractLsb' 0 32 (y4 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g4.r0]; decide
  rw [hw]
  ihave HT := Hcl $$ Hps [Hk] Hpq Hw4
  · rw [← hb]; iexact Hk
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize Op.CONST) := by
    subst hz; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; exact h18
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ sdxCode T0 S1 (((fi.fc.nlocals : Int) + d) * 8),
      stype := s.stype.set d t, ssrc := s.ssrc.set d (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn HXX]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX Hfn HJ]
    · iframe Hs Hos HS He HA HF HG HT HX Hfn; rw [show T0 = 5 from rfl, show S1 = 9 from rfl]; iexact HJ
    · iapply jcX_of (s := s) (by rfl) (by rfl) (by rfl); iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW

omit G in
theorem sext32_toInt (v : BitVec 64) :
    (BitVec.signExtend 64 (BitVec.extractLsb' 0 32 v)).toInt = (v.setWidth 32).toInt := by
  rw [BitVec.toInt_signExtend_of_le (by omega)]; congr 1

omit G in
theorem boxW_eq : boxW = [0x2029293#32, 0x202d293#32, 0x122e2b3#32] := by decide

theorem arr_elem' {dq : DFrac} {p : Perm} (vs : List (BitVec 64)) (rest : List Byte) (i : Nat) (d : Addr)
    (h : i < vs.length) :
    bytesQ d dq p (wordsBytes vs ++ rest) ⊢ ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] ∗
      (ptsN (d + BitVec.ofNat 64 (8 * i)) dq p 8 vs[i] -∗ bytesQ d dq p (wordsBytes vs ++ rest)) := by
  have hl : (wordsBytes (vs.take i)).length = 8 * i := by rw [wordsBytes_length]; simp; omega
  rw [wordsBytes_split vs i h, List.append_assoc, List.append_assoc]
  iintro H
  ihave ⟨H1, H2⟩ := (bytesQ_append _ _ d).1 $$ H
  ihave ⟨H2, H3⟩ := (bytesQ_append _ _ _).1 $$ H2
  rw [hl, ← ptsN_eq_bytes]
  iframe H2
  iintro H2
  iapply (bytesQ_append _ _ d).2
  iframe H1
  rw [hl]
  iapply (bytesQ_append _ _ _).2
  rw [ptsN_eq_bytes]
  iframe

/-- A constant of the function being compiled. -/
theorem fn_const {p : Addr} {fi : FnInfo} {k : Nat} (h : k < fi.consts.length) :
    fnRo p fi ⊢ ⌜fi.constsP.toNat % 8 = 0⌝ ∗ ptsN (p + 48#64) .discard rwPerm 8 fi.constsP ∗
      ptsN (fi.constsP + BitVec.ofNat 64 (8 * k)) .discard rwPerm 8 fi.consts[k] ∗
      bytesQ fi.codeP .discard rwPerm fi.fc.code := by
  unfold fnRo
  iintro ⟨%hwf, -, -, -, -, -, Hp, -, -, -, -, Hcode, Hcs, -⟩
  have e := arr_elem' (dq := .discard) (p := rwPerm) fi.consts [] k fi.constsP h
  rw [List.append_nil] at e
  ihave ⟨Hb, -⟩ := e $$ Hcs
  iframe Hp Hb Hcode; ipureintro; exact hwf.2.2.2.2.1

set_option maxHeartbeats 8000000 in
/-- `LI` of any 64-bit value from the main loop of `jit_compile`: its 48 stack slots take the 12 slots
of `jcX` besides the 46 of `gbW`. -/
theorem w_lix {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {rd : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) (hpm : pm.r = true)
    (h10 : y 10 = S + 32#64) (h11 : y 11 = BitVec.ofNat 64 rd) (hrd : rd < 32)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 11 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ jcW os S fp fbp fb s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ jcW os S fp fbp fb (exec (LI rd (y 12).toInt) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&LI#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  unfold jcW jcX
  icases HW with ⟨HG, Hx, Hsp, HPM, HDE, Hfb⟩
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 46 (by omega) $$ HG
  ihave Hs := (slots_split (a := S - 464) (b := S - 368) 12 46 (by bv_omega)).2 $$ [Hx Hs]
  · isplitl [Hx]
    · iexact Hx
    · iexact Hs
  ihave ⟨Hlo, Hs⟩ := (slots_split (a := S - 464) (b := S - 384) 10 48 (by bv_omega)).1 $$ Hs
  have hx1 := BitVec.le_toInt (y 12)
  have hx2 := BitVec.toInt_lt (x := y 12)
  simp only [Nat.add_one_sub_one] at hx1 hx2
  iapply li_bin 3 (by omega) y f os Φ pm s.buf rd hy0 hy3 (by rw [hy2]; exact hS) hpm
    (by rw [h10]; bv_omega) hrd h11 (by omega) (by omega) $$ Hc HR HΦ [Hs] Hos HS He HA [HJ]
  · rw [hy2]; iexact Hs
  · rw [h10]; iexact HJ
  iintro %y' %L %⟨hc, hE, -⟩ Hs Hos HS He HA HJ
  rw [h1, hP]
  iapply K $$ %y' %hc
  rw [hE i s, hy2]
  rw [h10]
  ihave Hs := (slots_split (a := S - 464) (b := S - 384) 10 48 (by bv_omega)).2 $$ [Hlo Hs]
  · isplitl [Hlo]
    · iexact Hlo
    · iexact Hs
  ihave ⟨Hx, Hs⟩ := (slots_split (a := S - 464) (b := S - 368) 12 46 (by bv_omega)).1 $$ Hs
  isplitr [Hx Hsp HPM HDE Hfb]
  · iapply gbW_close 46 (by omega)
    rw [show S - BitVec.ofNat 64 (8 * 46) = S - 368 from by bv_omega]
    iframe Hos HS He HA HJ HF HG HT HX Hfn Hs1
    iexact Hs
  · iframe Hx Hsp HPM HDE Hfb

set_option maxHeartbeats 8000000 in
/-- CONST's `LI` of a non-int constant (`4000791c`), then the common tail. -/
theorem jc_cst_li {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc d t : Nat} {v : BitVec 64}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize Op.CONST))
    (h23 : y 23 = BitVec.ofNat 64 d) (h27 : y 27 = BitVec.ofNat 64 t) (ht : t < 256) (h12 : y 12 = v)
    (hfc : i.fc = fi.fc) (hd : d < s.stype.length) (hn : fi.fc.nlocals + d < 2 ^ 20)
    (hl1 : s.buf.length + 11 < 2 ^ 28) (hl2 : (s.buf ++ liCode T0 v.toInt).length + 7 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.CONST (0, { s with
        buf := s.buf ++ liCode T0 v.toInt ++ sdxCode T0 S1 (((fi.fc.nlocals : Int) + d) * 8),
        stype := s.stype.set d t, ssrc := s.ssrc.set d (-1) }) -∗
      WP (AExpr.run ⟨&jit_compile+0x1258#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HW K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  iapply w_lix (i := i) (s := s) (S := S) (rd := T0) (P := &jit_compile+0x1264#64) g1.r0 g1.r3 g1.r2 hS hpm
    (by subst hy1; simp [updX, g.r2]) (by subst hy1; simp [updX, g.r0]; try rfl) (by decide)
    (by subst hy1; simp [updX]; try rfl) (by decide) hl1 $$ Hc HR HΦ HW
  iintro %y2 %hc2 HW
  have g2 := g1.clob hc2
  have e12 : y1 12 = v := by subst hy1; simp [updX, h12]
  rw [e12, exec_LI (rd := T0) (by decide) _ (BitVec.le_toInt v) (BitVec.toInt_lt (x := v)) i s]
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have e : ∀ r, r ∉ callerSaved → r ≠ 1 → r ≠ 10 → r ≠ 11 → y3 r = y r := by
    intro r hr h1 h10 h11
    have : y3 r = y2 r := by subst hy3; first | rfl | simp [updX]
    rw [this, hc2 r hr]; subst hy1; simp [updX, h1, h10, h11]
  iapply jc_cst_tail (s := { s with buf := s.buf ++ liCode T0 v.toInt }) g3
    (by rw [e 18 (by decide) (by decide) (by decide) (by decide)]; exact h18)
    (by rw [e 23 (by decide) (by decide) (by decide) (by decide)]; exact h23)
    (by rw [e 27 (by decide) (by decide) (by decide) (by decide)]; exact h27)
    ht hfc hd hn hl2 hS hpm hfp $$ Hc HR HΦ Hfn HW
  iexact K

omit G in
theorem liCode_le {w : Nat} (hw : w ≤ 64) (rd : Nat) (hrd : rd < 32) (v : BitVec w) (i : JIn) (s : JS) :
    (liCode rd v.toInt).length ≤ 11 := by
  have h1 := BitVec.le_toInt v
  have h2 := BitVec.toInt_lt (x := v)
  have p0 : 2 ^ (w - 1) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have p1 : (2 : Int) ^ (w - 1) ≤ 2 ^ 63 := by exact_mod_cast p0
  have := (LI_bv rd v hw).le { i with fc := { i.fc with nlocals := 0 } } s (by simp)
  rw [exec_LI hrd _ (by omega) (by omega)] at this
  simp at this; omega

omit G in
theorem ofInt_u16 (k : Nat) : BitVec.ofInt 64 ((k : Int) * 8) = BitVec.ofNat 64 (8 * k) := by
  rw [show (k : Int) * 8 = ((8 * k : Nat) : Int) by push_cast; omega, BitVec.ofInt_natCast]

set_option maxHeartbeats 8000000 in
/-- `400078c4` (`CONST`). -/
theorem jc_const {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc d : Nat}
    (h : JcR x y S fp fi.codeP pc Op.CONST d) (hfc : i.fc = fi.fc) (hcs : i.consts = fi.consts)
    (hpcl : pc + 2 < fi.fc.code.length) (hk : fi.fc.u16 (pc + 1) < fi.consts.length)
    (hd : d < s.stype.length) (hn : fi.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 25 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.CONST (exec (genInsn pc Op.CONST d) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x1200#64, y, f⟩) {{ Φ }} := by
  have hv : i.consts.getD (i.fc.u16 (pc + 1)) 0 = fi.consts[fi.fc.u16 (pc + 1)] := by
    rw [hcs, hfc]; simp [List.getD_eq_getElem?_getD, hk]
  iintro #Hc #HR #HΦ #Hfn HW K
  ihave ⟨%hal, #Hp48, #Hcv, #Hcode⟩ := fn_const hk $$ Hfn
  ihave ⟨#Hb2, -⟩ := bytesQ_read _ (pc + 2) fi.codeP (by omega) $$ Hcode
  ihave ⟨#Hb1, -⟩ := bytesQ_read _ (pc + 1) fi.codeP (by omega) $$ Hcode
  sl_step Hc with Hb2
  all_goals try (rw [h.r15]; bv_omega)
  sl_step Hc with Hb1
  all_goals try exact h.r15
  sl_step Hc with Hp48
  all_goals try (rw [h.r8])
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have e15 : y1 15 = fi.constsP + BitVec.ofNat 64 (8 * fi.fc.u16 (pc + 1)) := by
    have e := u16_bv fi.fc (pc + 1); simp at e; subst hy1; simp [updX]; rw [e, ofInt_u16]
  sl_step Hc with Hcv
  all_goals try exact e15
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y2 hy2
  have g2 : JcB x y2 S fp pc := by subst hy2; jcb; exact g1
  have p2 : ∀ r, r ∉ [1, 10, 11, 12, 13, 14, 15, 27] → y2 r = y r := by
    intro r hr; simp at hr; subst hy2 hy1; simp [updX, hr]
  generalize ev : fi.consts[fi.fc.u16 (pc + 1)] = v at hv hy2 ⊢
  have hnl : i.fc.nlocals + d < 2 ^ 40 := by rw [hfc]; omega
  sl_cases c
  · skip
    have c' : v >>> 48 = 0xFFF9#64 := by bv_decide
    rw [exec_CONST_int pc d i s hv hnl c', hfc]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y3 hy3
    have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
    have e12 : (y3 12).toInt = (v.setWidth 32).toInt := by
      rw [← sext32_toInt]; subst hy3 hy2; simp [updX]
    iapply w_lix (i := i) (s := s) (S := S) (rd := T0) (P := &jit_compile+0x1414#64) g3.r0 g3.r3 g3.r2 hS hpm
      (by subst hy3; simp [updX, g2.r2]) (by subst hy3; simp [updX, g2.r0]; try rfl) (by decide)
      (by subst hy3; simp [updX]; try rfl) (by decide) (by omega) $$ Hc HR HΦ HW
    iintro %y4 %hc4 HW
    have g4 := g3.clob hc4
    rw [e12, exec_LI (rd := T0) (by decide) _ (by have := BitVec.le_toInt (v.setWidth 32); omega)
      (by have := BitVec.toInt_lt (x := v.setWidth 32); omega) i s]
    have lc := liCode_le (by decide) T0 (by decide) (v.setWidth 32) i s
    unfold jcW; icases HW with ⟨HG, HXX⟩
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y5 hy5
    have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
    iapply w_put (i := i) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x2029293#32) (s := { s with buf := s.buf ++ liCode T0 (v.setWidth 32).toInt }) g5.r0 g5.r3
      (by rw [g5.r2]; exact hS) hpm (by bv_omega) (by subst hy5; simp [updX, g4.r2])
      (by subst hy5; simp [updX, g4.r0]; try rfl) (by subst hy5; simp [updX]; try rfl) (by decide)
      (by simp only [List.length_append, List.length_singleton] at lc ⊢; omega) $$ Hc HR HΦ [HG]
    · rw [g5.r2]; iexact HG
    iintro %y6 %hc6 HG
    have g6 := g5.clob hc6
    rw [g5.r2, exec_put]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y7 hy7
    have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
    iapply w_put (i := i) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x202d293#32) (s := { s with buf := s.buf ++ liCode T0 (v.setWidth 32).toInt ++ [0x2029293#32] }) g7.r0 g7.r3
      (by rw [g7.r2]; exact hS) hpm (by bv_omega) (by subst hy7; simp [updX, g6.r2])
      (by subst hy7; simp [updX, g6.r0]; try rfl) (by subst hy7; simp [updX]; try rfl) (by decide)
      (by simp only [List.length_append, List.length_singleton] at lc ⊢; omega) $$ Hc HR HΦ [HG]
    · rw [g7.r2]; iexact HG
    iintro %y8 %hc8 HG
    have g8 := g7.clob hc8
    rw [g7.r2, exec_put]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y9 hy9
    have g9 : JcB x y9 S fp pc := by subst hy9; jcb; exact g8
    iapply w_put (i := i) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x122e2b3#32) (s := { s with buf := s.buf ++ liCode T0 (v.setWidth 32).toInt ++ [0x2029293#32] ++ [0x202d293#32] }) g9.r0 g9.r3
      (by rw [g9.r2]; exact hS) hpm (by bv_omega) (by subst hy9; simp [updX, g8.r2])
      (by subst hy9; simp [updX, g8.r0]; try rfl) (by subst hy9; simp [updX]; try rfl) (by decide)
      (by simp only [List.length_append, List.length_singleton] at lc ⊢; omega) $$ Hc HR HΦ [HG]
    · rw [g9.r2]; iexact HG
    iintro %y10 %hc10 HG
    have g10 := g9.clob hc10
    rw [g9.r2, exec_put]
    sl_step Hc
    sl_regs z hz
    have gz : JcB x z S fp pc := by subst hz; jcb; exact g10
    have pz : ∀ r ∈ [18, 23], z r = y r := by
      intro r hr; simp at hr
      rcases hr with rfl | rfl <;>
      · subst hz; simp [updX]
        rw [hc10 _ (by decide)]; subst hy9; simp [updX]
        rw [hc8 _ (by decide)]; subst hy7; simp [updX]
        rw [hc6 _ (by decide)]; subst hy5; simp [updX]
        rw [hc4 _ (by decide)]; subst hy3; simp [updX]
        exact p2 _ (by decide)
    iapply jc_cst_tail (s := { s with buf := s.buf ++ liCode T0 (v.setWidth 32).toInt ++ boxW }) (t := AT_INT) gz
      (by rw [pz 18 (by simp)]; exact h.r18) (by rw [pz 23 (by simp)]; exact h.r23)
      (by subst hz; simp [updX, g10.r0]; rfl) (by decide) hfc hd hn
      (by simp only [List.length_append, boxW, List.length_cons, List.length_nil]; omega) hS hpm hfp
      (fbp := fbp) (fb := fb) $$ Hc HR HΦ Hfn [HG HXX]
    · unfold jcW jcX; rw [boxW_eq]; simp only [List.append_assoc, List.cons_append, List.nil_append]
      iframe
    iexact K
  · skip
    have c' : ¬ v >>> 48 = 0xFFF9#64 := by intro e; apply c; bv_decide
    rw [exec_CONST_other pc d i s hv hnl c', hfc]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y3 hy3
    have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
    have e14 : y2 14 = v >>> 48#6 := by subst hy2; simp [updX]
    have k3 : ∀ r ∈ [12, 18, 23], y3 r = y2 r := by
      intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (subst hy3; simp [updX])
    have hl1 : s.buf.length + 11 < 2 ^ 28 := by omega
    have hl2 : (s.buf ++ liCode T0 v.toInt).length + 7 < 2 ^ 28 := by
      have := liCode_le (by decide) T0 (by decide) v i s; simp only [List.length_append]; omega
    have h18 : y2 18 = BitVec.ofNat 64 (pc + opSize Op.CONST) := by rw [p2 18 (by decide)]; exact h.r18
    have h23 : y2 23 = BitVec.ofNat 64 d := by rw [p2 23 (by decide)]; exact h.r23
    have h12 : y2 12 = v := by subst hy2; simp [updX]
    sl_cases c2
    · have hlt : v >>> 48 < 0xFFF9#64 := by rw [e14] at c2; bv_decide
      rw [if_pos hlt]
      iapply jc_cst_li (t := AT_DOUBLE) (fbp := fbp) (fb := fb) g3 (by rw [k3 18 (by simp)]; exact h18)
        (by rw [k3 23 (by simp)]; exact h23) (by subst hy3; simp [updX, g2.r0]; rfl) (by decide)
        (by rw [k3 12 (by simp)]; exact h12) hfc hd hn hl1 hl2 hS hpm hfp $$ Hc HR HΦ Hfn HW
      iexact K
    · have hlt : ¬ v >>> 48 < 0xFFF9#64 := by rw [e14] at c2; bv_decide
      rw [if_neg hlt]
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_regs y4 hy4
      have g4 : JcB x y4 S fp pc := by subst hy4; jcb; exact g3
      have k4 : ∀ r ∈ [12, 18, 23], y4 r = y2 r := by
        intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (subst hy4 hy3; simp [updX])
      sl_cases c3
      · have hb : v = V_TRUE ∨ v = V_FALSE := by
          rw [g3.r0, k3 12 (by simp), h12] at c3; simp only [V_TRUE, V_FALSE]; bv_decide
        rw [if_pos hb]
        sl_step Hc
        sl_step Hc
        sl_regs y5 hy5
        have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
        have k5 : ∀ r ∈ [12, 18, 23], y5 r = y2 r := by
          intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (subst hy5; simp [updX]; exact k4 _ (by simp))
        iapply jc_cst_li (t := AT_BOOL) (fbp := fbp) (fb := fb) g5 (by rw [k5 18 (by simp)]; exact h18)
          (by rw [k5 23 (by simp)]; exact h23) (by subst hy5; simp [updX, g4.r0]; rfl) (by decide)
          (by rw [k5 12 (by simp)]; exact h12) hfc hd hn hl1 hl2 hS hpm hfp $$ Hc HR HΦ Hfn HW
        iexact K
      · have hb : ¬ (v = V_TRUE ∨ v = V_FALSE) := by
          rw [g3.r0, k3 12 (by simp), h12] at c3; simp only [V_TRUE, V_FALSE]; bv_decide
        rw [if_neg hb]
        iapply jc_cst_li (t := AT_UNKNOWN) (fbp := fbp) (fb := fb) g4 (by rw [k4 18 (by simp)]; exact h18)
          (by rw [k4 23 (by simp)]; exact h23) (by subst hy4; simp [updX, g3.r0]; rfl) (by decide)
          (by rw [k4 12 (by simp)]; exact h12) hfc hd hn hl1 hl2 hS hpm hfp $$ Hc HR HΦ Hfn HW
        iexact K

/-- `40006a28` (`POP`): nothing to emit; the case is the loop's join point itself. -/
theorem jc_pop {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {i : JIn} {s : JS}
    {S fp fbp codeP : Addr} {fb : List Byte} {pc d : Nat}
    (h : JcR x y S fp codeP pc Op.POP d) (hg : s.guards.length = 0) :
    ⊢ jcW os S fp fbp fb s -∗
      jcK x f os S fp fbp fb Φ pc Op.POP (exec (genInsn pc Op.POP d) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x364#64, y, f⟩) {{ Φ }} := by
  rw [exec_POP]
  unfold jcK
  rw [if_pos hg]
  iintro HW K
  iapply K $$ %y %⟨h.toJcB, by simpa using h.r18⟩ HW

end JuicySteak.Jit
