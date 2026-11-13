import JuicySteak.Jit.JcBinop

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem exec_UNOP {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h27 : 27 ≤ op) (h32 : op ≤ 32)
    (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc op d) i s = (0, (exec (genUnop pc op d) i s).2) := by
  have hs : opSize op = 1 := by
    unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  simp only [genInsn, exec_bind, exec_read, hs]
  rw [if_neg (by simp [hfb])]
  simp only [Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP, Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL,
    Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL,
    Sep.Op.RETURN, Sep.Op.NEW_ARRAY, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]
  simp (disch := omega) only [if_neg, show isBinop op = false by simp [isBinop, Sep.Op.ADD, Sep.Op.SNE]; omega]
  simp [exec_map]

theorem exec_unG {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc ≠ S_INT) (h2 : strategy i pc ≠ S_BOOL) (h3 : strategy i pc ≠ S_DOUBLE)
    (hd : d = (k : Int) + 1) :
    (exec (genUnop pc op d) i s).2 =
      (exec (storeStack 10 (k : Int) (if op = 28 then 3 else 0)) i (exec (put 0x280e7#32) i
        (exec (put 0x8b3283#32) i (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2).2 := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genUnop, exec_bind, exec_read, if_neg h1, if_neg h2, if_neg h3, e1, callHelper]
  rfl

section
variable [G : JuicyGS]

theorem fnRo_nl {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold fnRo
  iintro ⟨-, -, Hp, -⟩
  iexact Hp

set_option maxHeartbeats 8000000 in
/-- The common tail of the generic unary path at `&jit_compile+0x1588`: `store_stack(A0, k)` with type `t`. -/
theorem jc_un_st {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k t : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 t)
    (ht : t < 256) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 7 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op (0, (exec (storeStack 10 (k : Int) t) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1588#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, -, #Hcode, -⟩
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
  have y13 : y3 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
    have e := off_bv hn; simp at e
    subst hy3; simp only [updX]; simp; rw [h24]; exact e
  iapply w_sdx (i := i) (s := s)
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g.r2])
    (by subst hy3; simp [updX, g.r0]) (by subst hy3; simp [updX, g.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl hl
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g3.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z23 : y4 23 = BitVec.ofNat 64 t := by
    rw [hc4 23 (by decide)]; subst hy3; simp [updX]; exact h23
  have z27 : y4 27 = BitVec.ofNat 64 k := by
    rw [hc4 27 (by decide)]; subst hy3; simp [updX]; exact h27
  rw [exec_storeStack (show 10 < 32 by decide) _ _ (by rw [hfc]; omega) (by rw [hfc]; omega)]
  rw [exec_SDX (show 10 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) k t
    (by simpa using hk) ht $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z27]; done)
  sl_step Hc
  sl_step Hc with Hpq
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  have hsh : y4 27 <<< 2#6 = BitVec.ofNat 64 (4 * k) := by
    rw [z27]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc with Hw4
  all_goals try (rw [hsh])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g4
  have hb : BitVec.extractLsb' 0 8 (y4 23) = BitVec.ofNat 8 t := by
    rw [z23]; apply BitVec.eq_of_toNat_eq; simp
  have hw : BitVec.extractLsb' 0 32 (y4 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g4.r0]; decide
  rw [hw]
  ihave HT := Hcl $$ Hps [Hk] Hpq Hw4
  · rw [← hb]; iexact Hk
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize op) := by
    subst hz; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; exact h18
  rw [hfc]; simp only [Int.toNat_natCast]
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ sdxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8),
      stype := s.stype.set k t, ssrc := s.ssrc.set k (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn HXX]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX Hfn HJ]
    · iframe Hs Hos HS He HA HF HG HT HX Hfn; rw [show S1 = 9 from rfl]; iexact HJ
    · iapply jcX_of (s := s0) (s' := { s with
        buf := s.buf ++ sdxCode 10 S1 (((fi.fc.nlocals : Int) + k) * 8),
        stype := s.stype.set k t, ssrc := s.ssrc.set k (-1) }) k1 k2 k3; iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW

set_option maxHeartbeats 8000000 in
/-- The S_INT unary store at `&jit_compile+0x1660`: `store_stack(A3, k)` with type `t` (loaded by `li a4`). -/
theorem jc_ui_st13 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k t : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (ht : t = 1) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 7 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op (0, (exec (storeStack A3 (k : Int) t) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1660#64, y, f⟩) {{ Φ }} := by
  subst ht
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, -, #Hcode, -⟩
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
  have y13 : y3 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
    have e := off_bv hn; simp at e
    subst hy3; simp only [updX]; simp; rw [h24]; exact e
  iapply w_sdx (i := i) (s := s)
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 13) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g.r2])
    (by subst hy3; simp [updX, g.r0]) (by subst hy3; simp [updX, g.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl hl
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g3.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z23 : y4 23 = BitVec.ofNat 64 (4 * k) := by
    rw [hc4 23 (by decide)]; subst hy3; simp [updX]; exact h23
  have z27 : y4 27 = BitVec.ofNat 64 k := by
    rw [hc4 27 (by decide)]; subst hy3; simp [updX]; exact h27
  rw [exec_storeStack (show A3 < 32 by decide) _ _ (by rw [hfc]; omega) (by rw [hfc]; omega)]
  rw [exec_SDX (show 13 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) k 1
    (by simpa using hk) (by decide) $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z27]; done)
  sl_step Hc with Hpq
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw4
  all_goals try (rw [z23])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g4
  have hb : BitVec.extractLsb' 0 8 (y4 0 + 1#64) = BitVec.ofNat 8 1 := by
    rw [g4.r0]; decide
  have hw : BitVec.extractLsb' 0 32 (y4 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g4.r0]; decide
  rw [hw]
  ihave HT := Hcl $$ Hps [Hk] Hpq Hw4
  · rw [← hb]; iexact Hk
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize op) := by
    subst hz; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; exact h18
  rw [hfc]; simp only [Int.toNat_natCast]
  iapply jc_tail2 (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ sdxCode A3 S1 (((fi.fc.nlocals : Int) + k) * 8),
      stype := s.stype.set k 1, ssrc := s.ssrc.set k (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn HXX]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX Hfn HJ]
    · iframe Hs Hos HS He HA HF HG HT HX Hfn; rw [show S1 = 9 from rfl, show A3 = 13 from rfl]; iexact HJ
    · iapply jcX_of (s := s0) (s' := { s with
        buf := s.buf ++ sdxCode A3 S1 (((fi.fc.nlocals : Int) + k) * 8),
        stype := s.stype.set k 1, ssrc := s.ssrc.set k (-1) }) k1 k2 k3; iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW

set_option maxHeartbeats 8000000 in
/-- The unary `NOT` store at `&jit_compile+0x1720`: `store_stack(A3, k)` with type `AT_BOOL`. -/
theorem jc_ui_st13n {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k t : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (ht : t = 3) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 7 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op (0, (exec (storeStack A3 (k : Int) t) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1720#64, y, f⟩) {{ Φ }} := by
  subst ht
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, -, #Hcode, -⟩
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
  have y13 : y3 13 = BitVec.ofInt 64 (((fi.fc.nlocals : Int) + (k : Int)) * 8) := by
    have e := off_bv hn; simp at e
    subst hy3; simp only [updX]; simp; rw [h27]; exact e
  iapply w_sdx (i := i) (s := s)
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 13) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g.r2])
    (by subst hy3; simp [updX, g.r0]) (by subst hy3; simp [updX, g.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl hl
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g3.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z23 : y4 23 = BitVec.ofNat 64 (4 * k) := by
    rw [hc4 23 (by decide)]; subst hy3; simp [updX]; exact h23
  have z27 : y4 27 = BitVec.ofNat 64 k := by
    rw [hc4 27 (by decide)]; subst hy3; simp [updX]; exact h27
  rw [exec_storeStack (show A3 < 32 by decide) _ _ (by rw [hfc]; omega) (by rw [hfc]; omega)]
  rw [exec_SDX (show 13 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) k 3
    (by simpa using hk) (by decide) $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z27]; done)
  sl_step Hc with Hpq
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw4
  all_goals try (rw [z23])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g4
  have hb : BitVec.extractLsb' 0 8 (y4 0 + 3#64) = BitVec.ofNat 8 3 := by
    rw [g4.r0]; decide
  have hw : BitVec.extractLsb' 0 32 (y4 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g4.r0]; decide
  rw [hw]
  ihave HT := Hcl $$ Hps [Hk] Hpq Hw4
  · rw [← hb]; iexact Hk
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize op) := by
    subst hz; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; exact h18
  rw [hfc]; simp only [Int.toNat_natCast]
  iapply jc_tail2 (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := { s with
      buf := s.buf ++ sdxCode A3 S1 (((fi.fc.nlocals : Int) + k) * 8),
      stype := s.stype.set k 3, ssrc := s.ssrc.set k (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn HXX]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX Hfn HJ]
    · iframe Hs Hos HS He HA HF HG HT HX Hfn; rw [show S1 = 9 from rfl, show A3 = 13 from rfl]; iexact HJ
    · iapply jcX_of (s := s0) (s' := { s with
        buf := s.buf ++ sdxCode A3 S1 (((fi.fc.nlocals : Int) + k) * 8),
        stype := s.stype.set k 3, ssrc := s.ssrc.set k (-1) }) k1 k2 k3; iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW

omit G in
theorem clob_upd {x y : Nat → BitVec 64} {rs : List Nat} {j : Nat} {v : BitVec 64}
    (h : Clobbers x y rs) (hj : j ∈ rs) : Clobbers x (updX y j v) rs := by
  intro i hi
  have : i ≠ j := fun e => hi (e ▸ hj)
  simp only [updX, this, false_and, if_false]; exact h i hi

set_option maxHeartbeats 8000000 in
/-- A `lui a1; addi a1; addi a0,sp,32; jal put` sequence of the unary paths. -/
theorem jc_put4 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {pc : Nat} {P : Addr} {w : W}
    (g : JcB x y S fp pc) (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hl : s.buf.length + 1 < 2 ^ 28)
    (hw : (P = &jit_compile+0x1620#64 ∧ w = 0x50693#32) ∨ (P = &jit_compile+0x1690#64 ∧ w = 0xfff54693#32) ∨ (P = &jit_compile+0x1700#64 ∧ w = 0x153693#32) ∨ (P = &jit_compile+0x1710#64 ∧ w = 0x136e6b3#32) ∨ (P = &jit_compile+0x1764#64 ∧ w = 0x40a00633#32) ∨ (P = &jit_compile+0x17b4#64 ∧ w = 0xd20280d3#32) ∨ (P = &jit_compile+0x17d0#64 ∧ w = 0xa107053#32) ∨ (P = &jit_compile+0x17e0#64 ∧ w = 0xe20006d3#32) ∨ (P = &jit_compile+0x17f0#64 ∧ w = 0x126e063#32) ∨ (P = &jit_compile+0x1818#64 ∧ w = 0x2469693#32) ∨ (P = &jit_compile+0x1890#64 ∧ w = 0x154693#32) ∨ (P = &jit_compile+0x18d8#64 ∧ w = 0x22001053#32) ∨ (P = &jit_compile+0x18ec#64 ∧ w = 0x2107053#32)) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os (S + 32) fp (.own 1) S s -∗
      (∀ y', ⌜JcB x y' S fp pc ∧ ∀ r, r ∉ callerSaved → r ≠ 1 → y' r = y r⌝ -∗
        gbW os (S + 32) fp (.own 1) S (exec (put w) i s).2 -∗
        WP (AExpr.run ⟨P + 16#64, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨P, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HG K
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y1 hy1
    have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
    iapply w_put (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1)
      g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, g.r2])
      (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; try rfl) rfl hl
      $$ Hc HR HΦ [HG]
    · rw [g1.r2]; iexact HG
    iintro %y2 %hc2 HG
    rw [g1.r2]
    iapply K $$ %y2 %⟨g1.clob hc2, fun r h1 h2 => by
      rw [hc2 r h1]; subst hy1; simp only [updX]
      have : r ≠ 11 := by rintro rfl; simp [callerSaved] at h1
      have : r ≠ 10 := by rintro rfl; simp [callerSaved] at h1
      simp_all⟩ HG

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- The S_INT unary tail at `&jit_compile+0x1630`: `boxInt A3; store_stack(A3, k)` with type `AT_INT`. -/
theorem jc_ui_box {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 10 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1630#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  rw [exec_boxInt_st]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  iapply w_put (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x2069693#32)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, g.r2])
    (by subst hy1; simp [updX]; try rfl) (by subst hy1; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have q2 : ∀ r ∈ [18, 24, 27, 23], y2 r = y r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc2 _ (by decide)]; subst hy1; simp [updX])
  obtain ⟨a1, a2⟩ := put_len' 0x2069693#32 i s
  rw [g1.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  iapply w_put (i := i) (s := (exec (put 0x2069693#32) i s).2) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x206d693#32)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX]; try rfl) (by subst hy3; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have q4 : ∀ r ∈ [18, 24, 27, 23], y4 r = y r := by
    intro r hr; rw [← q2 r hr]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc4 _ (by decide)]; subst hy3; simp [updX])
  obtain ⟨b1, b2⟩ := put_len' 0x206d693#32 i (exec (put 0x2069693#32) i s).2
  rw [g3.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
  iapply w_put (i := i) (s := (exec (put 0x206d693#32) i (exec (put 0x2069693#32) i s).2).2) (j := S + 32#64)
    (fp := fp) (dq := .own 1) (w := 0x126e6b3#32)
    g5.r0 g5.r3 (by rw [g5.r2]; exact hS) hpm (by bv_omega) (by subst hy5; simp [updX, g4.r2])
    (by subst hy5; simp [updX]; try rfl) (by subst hy5; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g5.r2]; iexact HG
  iintro %y6 %hc6 HG
  have g6 := g5.clob hc6
  have q6 : ∀ r ∈ [18, 24, 27, 23], y6 r = y r := by
    intro r hr; rw [← q4 r hr]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc6 _ (by decide)]; subst hy5; simp [updX])
  obtain ⟨c1, c2⟩ := put_len' 0x126e6b3#32 i (exec (put 0x206d693#32) i (exec (put 0x2069693#32) i s).2).2
  have e1 : (exec (put 0x126e6b3#32) i (exec (put 0x206d693#32) i (exec (put 0x2069693#32) i s).2).2).2.pcMap
      = s0.pcMap := by simp [exec_put, k1]
  have e2 : (exec (put 0x126e6b3#32) i (exec (put 0x206d693#32) i (exec (put 0x2069693#32) i s).2).2).2.deoptExit
      = s0.deoptExit := by simp [exec_put, k2]
  have e3 : (exec (put 0x126e6b3#32) i (exec (put 0x206d693#32) i (exec (put 0x2069693#32) i s).2).2).2.epilogue
      = s0.epilogue := by simp [exec_put, k3]
  generalize (exec (put 0x126e6b3#32) i (exec (put 0x206d693#32) i (exec (put 0x2069693#32) i s).2).2).2 = s'
    at c1 c2 e1 e2 e3
  rw [g5.r2]
  have hk' : k < s'.stype.length := by rw [c2, b2, a2]; exact hk
  have hl' : s'.buf.length + 7 < 2 ^ 28 := by omega
  clear c2 b2 a2
  have z24 : y6 24 = BitVec.ofNat 64 k := by rw [q6 24 (by simp), h24]
  have z27 : y6 27 = BitVec.ofNat 64 k := by rw [q6 27 (by simp), h27]
  have z23 : y6 23 = BitVec.ofNat 64 (4 * k) := by rw [q6 23 (by simp), h23]
  have z18 : y6 18 = BitVec.ofNat 64 (pc + opSize op) := by rw [q6 18 (by simp), h18]
  clear q2 q4 q6 hc2 hc4 hc6 hy1 hy3 hy5 g1 g2 g3 g4 g5
  rw [show AT_INT = 1 from rfl]
  iapply jc_ui_st13 (t := 1) g6 z18 z24 z27 z23 (by decide) hfc hk' hn hl' hS hpm hfp e1 e2 e3
    $$ Hc HR HΦ Hfn HG HXX K

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- The generic unary operator: `LI A0 op; load_stack A1; call H_UNOP; store_stack A0`. -/
theorem jc_un_gen {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + 1)) (h24 : y 24 = BitVec.ofNat 64 k)
    (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 op) (h28 : y 28 = BitVec.ofNat 64 op)
    (hfc : i.fc = fi.fc) (h27o : 27 ≤ op) (h32 : op ≤ 32)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20) (hl : s.buf.length + 40 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (kp1 : (exec (put 0x280e7#32) i (exec (put 0x8b3283#32) i
      (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2.pcMap = s.pcMap)
    (kp2 : (exec (put 0x280e7#32) i (exec (put 0x8b3283#32) i
      (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2.deoptExit = s.deoptExit)
    (kp3 : (exec (put 0x280e7#32) i (exec (put 0x8b3283#32) i
      (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2.epilogue = s.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (0, (exec (storeStack 10 (k : Int) (if op = 28 then 3 else 0)) i
        (exec (put 0x280e7#32) i (exec (put 0x8b3283#32) i
          (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1530#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HW K
  ihave #Hnl := fnRo_nl $$ Hfn
  ihave %hpure := fnRo_pure $$ Hfn
  have hnl6 : fi.fc.nlocals ≤ 65535 := hpure.1.2.2.1
  unfold jcW; icases HW with ⟨HG, HXX⟩
  unfold jcX; icases HXX with ⟨H12, ⟨%w, Hsp⟩, HPM, HDE, HFB⟩
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsp
  all_goals try exact g.r2
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  have hnl' : i.fc.nlocals + k < 2 ^ 20 := by rw [hfc]; omega
  iapply w_li (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (v := op)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, g.r2])
    (by subst hy1; simp [updX, g.r0]) (by subst hy1; simp [updX, h23]) (by decide) (by omega)
    (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have k2 : ∀ r ∈ [18, 24, 27, 23], y2 r = y r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc2 _ (by decide)]; subst hy1; simp [updX])
  obtain ⟨a1, -, a3⟩ := li_facts 10 op (by omega) i s
  generalize hS1 : (exec (LI 10 (op : Int)) i s).2 = S1 at a1 a3 kp1 kp2 kp3
  rw [g1.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  rw [← hfc]
  iapply w_ldstack (i := i) (s := S1) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 11) (k := k)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, k2 27 (by simp), h27]) (by decide) hnl'
    (by subst hy3; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ Hnl [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have k4 : ∀ r ∈ [18, 24, 27, 23], y4 r = y r := by
    intro r hr; rw [← k2 r hr]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc4 _ (by decide)]; subst hy3; simp [updX])
  obtain ⟨b1, -, b3⟩ := ls_facts 11 k (by decide) i S1 hnl' (by rw [hfc]; exact hnl6)
  generalize hS2 : (exec (loadStack 11 (k : Int)) i S1).2 = S2 at b1 b3 kp1 kp2 kp3
  rw [g3.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
  iapply w_put (i := i) (s := S2) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x8b3283#32)
    g5.r0 g5.r3 (by rw [g5.r2]; exact hS) hpm (by bv_omega) (by subst hy5; simp [updX, g4.r2])
    (by subst hy5; simp [updX]; try rfl) (by subst hy5; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g5.r2]; iexact HG
  iintro %y6 %hc6 HG
  have g6 := g5.clob hc6
  have k6 : ∀ r ∈ [18, 24, 27, 23], y6 r = y r := by
    intro r hr; rw [← k4 r hr]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc6 _ (by decide)]; subst hy5; simp [updX])
  obtain ⟨c1, c2⟩ := put_len' 0x8b3283#32 i S2
  generalize hS3 : (exec (put 0x8b3283#32) i S2).2 = S3 at c1 c2 kp1 kp2 kp3
  rw [g5.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y7 hy7
  have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
  iapply w_put (i := i) (s := S3) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x280e7#32)
    g7.r0 g7.r3 (by rw [g7.r2]; exact hS) hpm (by bv_omega) (by subst hy7; simp [updX, g6.r2])
    (by subst hy7; simp [updX]; try rfl) (by subst hy7; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g7.r2]; iexact HG
  iintro %y8 %hc8 HG
  have g8 := g7.clob hc8
  have k8 : ∀ r ∈ [18, 24, 27, 23], y8 r = y r := by
    intro r hr; rw [← k6 r hr]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc8 _ (by decide)]; subst hy7; simp [updX])
  obtain ⟨d1, d2⟩ := put_len' 0x280e7#32 i S3
  generalize hS4 : (exec (put 0x280e7#32) i S3).2 = S4 at d1 d2 kp1 kp2 kp3
  rw [g7.r2]
  sl_step Hc with Hsp
  all_goals try exact g8.r2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y9 hy9
  have g9 : JcB x y9 S fp pc := by subst hy9; jcb; exact g8
  have e28 : y9 0 + 28#64 = BitVec.ofNat 64 28 := by rw [g9.r0]; rfl
  have hos : opSize op = 1 := by
    unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  sl_cases c
  · rw [h28] at c
    have hop : op ≠ 28 := by
      intro h; apply c; rw [g8.r0, h]; rfl
    rw [if_neg hop]
    iapply jc_un_st (s0 := s) (t := 0) (by subst hy9; jcb; exact g8) (by subst hy9; simp [updX, k8 18 (by simp), h18, hos])
      (by subst hy9; simp [updX, k8 24 (by simp), h24]) (by subst hy9; simp [updX, k8 27 (by simp), h27])
      (by subst hy9; simp [updX, g8.r0])
      (by decide) hfc (by rw [d2, c2, b1, a1]; exact hk) (by omega) (by omega) hS hpm hfp kp1 kp2 kp3 $$ Hc HR HΦ Hfn [HG] [H12 Hsp HPM HDE HFB] K
    · iexact HG
    · unfold jcX; iframe H12 HPM HDE HFB; iexists _; iexact Hsp
  · rw [h28, g8.r0] at c
    have hop : op = 28 := by
      have c := Decidable.of_not_not c
      have := congrArg BitVec.toNat c; simp at this; omega
    sl_step Hc
    sl_regs y10 hy10
    rw [if_pos hop]
    iapply jc_un_st (s0 := s) (t := 3) (by subst hy10 hy9; jcb; exact g8)
      (by subst hy10 hy9; simp [updX, k8 18 (by simp), h18, hos])
      (by subst hy10 hy9; simp [updX, k8 24 (by simp), h24]) (by subst hy10 hy9; simp [updX, k8 27 (by simp), h27])
      (by subst hy10 hy9; simp [updX, g8.r0])
      (by decide) hfc (by rw [d2, c2, b1, a1]; exact hk) (by omega) (by omega) hS hpm hfp kp1 kp2 kp3 $$ Hc HR HΦ Hfn [HG] [H12 Hsp HPM HDE HFB] K
    · iexact HG
    · unfold jcX; iframe H12 HPM HDE HFB; iexists _; iexact Hsp
end

theorem exec_unI_neg (i : JIn) (s : JS) :
    (exec (unIArith 27) i s).2 = (exec (deoptIf 1 12 13) i (exec (put 0x6069b#32) i
      (exec (put 0x40a00633#32) i (exec (deoptIf 0 10 0) i s).2).2).2).2 := by
  simp only [unIArith, Sep.Op.NEG, if_true, exec_bind, JuicySteak.Jit.SUB, SEXT_W, exec_put]
  rfl

theorem exec_unI_inc (i : JIn) (s : JS) :
    (exec (unIArith 31) i s).2 = (exec (deoptIf 1 12 13) i (exec (put 0x15069b#32) i
      (exec (put 0x150613#32) i s).2).2).2 := by
  simp only [unIArith, Sep.Op.NEG, Op.INC, Sep.Op.DEC]
  simp only [if_neg (show ¬(31 = 27) by decide), if_neg (show ¬(32 = 27) by decide), if_true, true_or, or_true,
    if_pos (show (32 = 31 ∨ 32 = 32) by decide), if_neg (show ¬(32 = 31) by decide), exec_bind, ADDI, ADDIW, exec_put]
  rfl

theorem exec_unI_dec (i : JIn) (s : JS) :
    (exec (unIArith 32) i s).2 = (exec (deoptIf 1 12 13) i (exec (put 0xfff5069b#32) i
      (exec (put 0xfff50613#32) i s).2).2).2 := by
  simp only [unIArith, Sep.Op.NEG, Op.INC, Sep.Op.DEC]
  simp only [if_neg (show ¬(31 = 27) by decide), if_neg (show ¬(32 = 27) by decide), if_true, true_or, or_true,
    if_pos (show (32 = 31 ∨ 32 = 32) by decide), if_neg (show ¬(32 = 31) by decide), exec_bind, ADDI, ADDIW, exec_put]
  rfl

theorem exec_unI_bnot (i : JIn) (s : JS) :
    (exec (unIArith 29) i s).2 = (exec (put 0xfff54693#32) i s).2 := by
  simp only [unIArith, Sep.Op.NEG, Op.INC, Sep.Op.DEC, Op.BNOT, exec_bind, XORI, exec_put]
  simp
  rfl

theorem exec_unI_tonum (i : JIn) (s : JS) :
    (exec (unIArith 30) i s).2 = (exec (put 0x50693#32) i s).2 := by
  simp only [unIArith, Sep.Op.NEG, Op.INC, Sep.Op.DEC, Op.BNOT, Op.TONUM, exec_bind, ADDI, exec_put]
  simp
  rfl

theorem deoptIf_keep (f3 a b : Nat) (i : JIn) (s : JS) :
    (exec (deoptIf f3 a b) i s).2.pcMap = s.pcMap ∧ (exec (deoptIf f3 a b) i s).2.deoptExit = s.deoptExit ∧
      (exec (deoptIf f3 a b) i s).2.epilogue = s.epilogue := by
  rw [exec_deoptIf']; unfold deoptRes; split <;> simp

theorem guardInt_keep (r k : Nat) (i : JIn) (s : JS) :
    (exec (guardInt r k) i s).2.pcMap = s.pcMap ∧ (exec (guardInt r k) i s).2.deoptExit = s.deoptExit ∧
      (exec (guardInt r k) i s).2.epilogue = s.epilogue := by
  by_cases h : s.stype.getD k 0 = AT_INT
  · rw [exec_guardInt_triv' _ _ _ _ h]; simp
  · rw [exec_guardInt' _ _ _ _ h]; unfold giRes refineRes deoptRes; repeat' split
    all_goals simp

theorem exec_unN_st (k : Nat) (i : JIn) (s : JS) :
    (exec (SLTIU A3 A0 1 >>= fun _ => boxBool A3 >>= fun _ => storeStack A3 (k : Int) AT_BOOL) i s).2 =
      (exec (storeStack A3 (k : Int) 3) i (exec (put 0x136e6b3#32) i (exec (put 0x153693#32) i s).2).2).2 := by
  simp only [SLTIU, boxBool, OR, exec_bind, exec_put]
  rfl

section
variable [G : JuicyGS]

set_option maxHeartbeats 8000000 in
/-- The S_INT `NOT` case at `&jit_compile+0x1700`: `SLTIU A3 A0 1; boxBool A3; store_stack(A3, k)`. -/
theorem jc_ui_not {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 9 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (SLTIU A3 A0 1 >>= fun _ => boxBool A3 >>= fun _ => storeStack A3 (k : Int) AT_BOOL) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1700#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  rw [exec_unN_st]
  iapply jc_put4 (i := i) (s := s) (w := 0x153693#32) g hS hpm (by omega) (by simp) $$ Hc HR HΦ HG
  iintro %y1 %⟨g1, q1⟩ HG
  iapply jc_put4 (i := i) (w := 0x136e6b3#32) g1 hS hpm (by simp [exec_put]; omega) (by simp) $$ Hc HR HΦ HG
  iintro %y2 %⟨g2, q2⟩ HG
  have q : ∀ r, r ∉ callerSaved → r ≠ 1 → y2 r = y r := fun r a b => (q2 r a b).trans (q1 r a b)
  rw [show (&jit_compile+0x1700#64 : Addr) + 16#64 + 16#64 = &jit_compile+0x1720#64 from rfl]
  iapply jc_ui_st13n (t := 3) g2 (by rw [q 18 (by decide) (by decide), h18])
    (by rw [q 24 (by decide) (by decide), h24]) (by rw [q 27 (by decide) (by decide), h27])
    (by rw [q 23 (by decide) (by decide), h23]) rfl hfc (by simp [exec_put]; exact hk) hn
    (by simp [exec_put]; omega) hS hpm hfp (by simp [exec_put, k1]) (by simp [exec_put, k2])
    (by simp [exec_put, k3]) $$ Hc HR HΦ Hfn HG HXX K

set_option maxHeartbeats 8000000 in
/-- The S_INT `TONUM` case at `&jit_compile+0x1620`. -/
theorem jc_ui_tonum {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc) (hop : op = 30)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i (exec (unIArith op) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1620#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  subst hop
  rw [exec_unI_tonum]
  iapply jc_put4 (i := i) (s := s) (w := 0x50693#32) g hS hpm (by omega) (by simp) $$ Hc HR HΦ HG
  iintro %y1 %⟨g1, q⟩ HG
  rw [show (&jit_compile+0x1620#64 : Addr) + 16#64 = &jit_compile+0x1630#64 from rfl]
  iapply jc_ui_box g1 (by rw [q 18 (by decide) (by decide), h18])
    (by rw [q 24 (by decide) (by decide), h24]) (by rw [q 27 (by decide) (by decide), h27])
    (by rw [q 23 (by decide) (by decide), h23]) hfc (by simp [exec_put]; exact hk) hn
    (by simp [exec_put]; omega) hS hpm hfp (by simp [exec_put, k1]) (by simp [exec_put, k2])
    (by simp [exec_put, k3]) $$ Hc HR HΦ Hfn HG HXX K

set_option maxHeartbeats 8000000 in
/-- The S_INT `BNOT` case at `&jit_compile+0x1690`. -/
theorem jc_ui_bnot {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc) (hop : op = 29)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i (exec (unIArith op) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1690#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  subst hop
  rw [exec_unI_bnot]
  iapply jc_put4 (i := i) (s := s) (w := 0xfff54693#32) g hS hpm (by omega) (by simp) $$ Hc HR HΦ HG
  iintro %y1 %⟨g1, q⟩ HG
  rw [show (&jit_compile+0x1690#64 : Addr) + 16#64 = &jit_compile+0x16a0#64 from rfl]
  sl_step Hc
  iapply jc_ui_box g1 (by rw [q 18 (by decide) (by decide), h18])
    (by rw [q 24 (by decide) (by decide), h24]) (by rw [q 27 (by decide) (by decide), h27])
    (by rw [q 23 (by decide) (by decide), h23]) hfc (by simp [exec_put]; exact hk) hn
    (by simp [exec_put]; omega) hS hpm hfp (by simp [exec_put, k1]) (by simp [exec_put, k2])
    (by simp [exec_put, k3]) $$ Hc HR HΦ Hfn HG HXX K

set_option maxHeartbeats 8000000 in
/-- The S_INT `NEG` case at `&jit_compile+0x1750`. -/
theorem jc_ui_neg {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc) (hop : op = 27)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i (exec (unIArith op) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1750#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  subst hop
  rw [exec_unI_neg]
  obtain ⟨l1, l1'⟩ := deoptIf_len 0 10 0 i s
  obtain ⟨m1, m2, m3⟩ := deoptIf_keep 0 10 0 i s
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  iapply w_deopt (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (f3 := 0) (rs1 := 10) (rs2 := 0)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by subst hy1; simp [updX, g.r2])
    (by subst hy1; simp [updX, g.r0]) (by subst hy1; simp [updX, g.r0]) (by subst hy1; simp [updX, g.r0])
    (by decide) (by decide) (by decide) (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have q2 : ∀ r ∈ [18, 24, 27, 23], y2 r = y r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc2 _ (by decide)]; subst hy1; simp [updX])
  rw [g1.r2]
  generalize (exec (deoptIf 0 10 0) i s).2 = s1 at l1 l1' m1 m2 m3
  iapply jc_put4 (i := i) (s := s1) (w := 0x40a00633#32) g2 hS hpm (by omega) (by simp) $$ Hc HR HΦ HG
  iintro %y3 %⟨g3, q3⟩ HG
  rw [show (&jit_compile+0x1764#64 : Addr) + 16#64 = &jit_compile+0x1774#64 from rfl]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y4 hy4
  have g4 : JcB x y4 S fp pc := by subst hy4; jcb; exact g3
  iapply w_put (i := i) (s := (exec (put 0x40a00633#32) i s1).2) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (w := 0x6069b#32)
    g4.r0 g4.r3 (by rw [g4.r2]; exact hS) hpm (by bv_omega) (by subst hy4; simp [updX, g3.r2])
    (by subst hy4; simp [updX]; try rfl) (by subst hy4; simp [updX]; try rfl) rfl (by simp [exec_put]; omega)
    $$ Hc HR HΦ [HG]
  · rw [g4.r2]; iexact HG
  iintro %y5 %hc5 HG
  have g5 := g4.clob hc5
  have q5 : ∀ r ∈ [18, 24, 27, 23], y5 r = y r := by
    intro r hr; rw [← q2 r hr]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      (rw [hc5 _ (by decide)]; subst hy4; simp [updX]; exact q3 _ (by decide) (by decide))
  rw [g4.r2]
  have n1 : (exec (put 0x6069b#32) i (exec (put 0x40a00633#32) i s1).2).2.buf.length = s1.buf.length + 2 := by
    simp [exec_put]
  have n2 : (exec (put 0x6069b#32) i (exec (put 0x40a00633#32) i s1).2).2.stype = s1.stype := by
    simp [exec_put]
  have n3 : (exec (put 0x6069b#32) i (exec (put 0x40a00633#32) i s1).2).2.pcMap = s1.pcMap := by simp [exec_put]
  have n4 : (exec (put 0x6069b#32) i (exec (put 0x40a00633#32) i s1).2).2.deoptExit = s1.deoptExit := by
    simp [exec_put]
  have n5 : (exec (put 0x6069b#32) i (exec (put 0x40a00633#32) i s1).2).2.epilogue = s1.epilogue := by
    simp [exec_put]
  generalize (exec (put 0x6069b#32) i (exec (put 0x40a00633#32) i s1).2).2 = s2 at n1 n2 n3 n4 n5 ⊢
  obtain ⟨l2, l3⟩ := deoptIf_len 1 12 13 i s2
  obtain ⟨p1, p2, p3⟩ := deoptIf_keep 1 12 13 i s2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y6 hy6
  have g6 : JcB x y6 S fp pc := by subst hy6; jcb; exact g5
  iapply w_deopt (i := i) (s := s2) (j := S + 32#64) (fp := fp) (dq := .own 1) (f3 := 1) (rs1 := 12) (rs2 := 13)
    g6.r0 g6.r3 (by rw [g6.r2]; exact hS) hpm (by bv_omega) (by subst hy6; simp [updX, g5.r2])
    (by subst hy6; simp [updX, g5.r0]) (by subst hy6; simp [updX, g5.r0])
    (by subst hy6; simp [updX, g5.r0])
    (by decide) (by decide) (by decide) (by subst hy6; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g6.r2]; iexact HG
  iintro %y7 %hc7 HG
  have g7 := g6.clob hc7
  have q7 : ∀ r ∈ [18, 24, 27, 23], y7 r = y r := by
    intro r hr; rw [← q5 r hr]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc7 _ (by decide)]; subst hy6; simp [updX])
  rw [g6.r2]
  sl_step Hc
  iapply jc_ui_box g7 (by rw [q7 18 (by simp), h18])
    (by rw [q7 24 (by simp), h24]) (by rw [q7 27 (by simp), h27])
    (by rw [q7 23 (by simp), h23]) hfc (by rw [l3, n2, l1']; exact hk) hn
    (by omega) hS hpm hfp (by rw [p1, n3, m1, k1]) (by rw [p2, n4, m2, k2])
    (by rw [p3, n5, m3, k3]) $$ Hc HR HΦ Hfn HG HXX K

set_option maxHeartbeats 8000000 in
/-- The S_INT `INC`/`DEC` tail at `&jit_compile+0x16e0`: `put w; deopt_if(BNE, A2, A3); j box`. -/
theorem jc_ui_d64 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat} {w : W}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (h11 : (y 11).setWidth 32 = w) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 14 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
          (exec (deoptIf 1 12 13) i (exec (put w) i s).2).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x16e0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  sl_step Hc
  sl_step Hc
  sl_regs y4 hy4
  have g4 : JcB x y4 S fp pc := by subst hy4; jcb; exact g
  iapply w_put (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := w)
    g4.r0 g4.r3 (by rw [g4.r2]; exact hS) hpm (by bv_omega) (by subst hy4; simp [updX, g.r2])
    (by subst hy4; simp [updX]; exact h11) (by subst hy4; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g4.r2]; iexact HG
  iintro %y5 %hc5 HG
  have g5 := g4.clob hc5
  have q5 : ∀ r ∈ [18, 24, 27, 23], y5 r = y r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc5 _ (by decide)]; subst hy4; simp [updX])
  rw [g4.r2]
  have n1 : (exec (put w) i s).2.buf.length = s.buf.length + 1 := by simp [exec_put]
  have n2 : (exec (put w) i s).2.stype = s.stype := by simp [exec_put]
  have n3 : (exec (put w) i s).2.pcMap = s.pcMap := by simp [exec_put]
  have n4 : (exec (put w) i s).2.deoptExit = s.deoptExit := by simp [exec_put]
  have n5 : (exec (put w) i s).2.epilogue = s.epilogue := by simp [exec_put]
  generalize (exec (put w) i s).2 = s2 at n1 n2 n3 n4 n5 ⊢
  obtain ⟨l2, l3⟩ := deoptIf_len 1 12 13 i s2
  obtain ⟨p1, p2, p3⟩ := deoptIf_keep 1 12 13 i s2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y6 hy6
  have g6 : JcB x y6 S fp pc := by subst hy6; jcb; exact g5
  iapply w_deopt (i := i) (s := s2) (j := S + 32#64) (fp := fp) (dq := .own 1) (f3 := 1) (rs1 := 12) (rs2 := 13)
    g6.r0 g6.r3 (by rw [g6.r2]; exact hS) hpm (by bv_omega) (by subst hy6; simp [updX, g5.r2])
    (by subst hy6; simp [updX, g5.r0]) (by subst hy6; simp [updX, g5.r0])
    (by subst hy6; simp [updX, g5.r0])
    (by decide) (by decide) (by decide) (by subst hy6; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g6.r2]; iexact HG
  iintro %y7 %hc7 HG
  have g7 := g6.clob hc7
  have q7 : ∀ r ∈ [18, 24, 27, 23], y7 r = y r := by
    intro r hr; rw [← q5 r hr]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc7 _ (by decide)]; subst hy6; simp [updX])
  rw [g6.r2]
  sl_step Hc
  iapply jc_ui_box g7 (by rw [q7 18 (by simp), h18])
    (by rw [q7 24 (by simp), h24]) (by rw [q7 27 (by simp), h27])
    (by rw [q7 23 (by simp), h23]) hfc (by rw [l3, n2]; exact hk) hn
    (by omega) hS hpm hfp (by rw [p1, n3, k1]) (by rw [p2, n4, k2])
    (by rw [p3, n5, k3]) $$ Hc HR HΦ Hfn HG HXX K

set_option maxHeartbeats 8000000 in
/-- The S_INT `INC`/`DEC` code at `&jit_compile+0x16cc`: `put w1; put w2` (w2 spilled across the call). -/
theorem jc_ui_d50 {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat} {w1 w2 : W}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (h11 : (y 11).setWidth 32 = w1) (h15 : (y 15).setWidth 32 = w2) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 15 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
          (exec (deoptIf 1 12 13) i (exec (put w2) i (exec (put w1) i s).2).2).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x16cc#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  unfold jcX
  icases HXX with ⟨H12, ⟨%w, Hsp⟩, HPM, HDE, HFB⟩
  sl_step Hc
  sl_step Hc with Hsp
  all_goals try exact g.r2
  sl_step Hc
  sl_regs y4 hy4
  have g4 : JcB x y4 S fp pc := by subst hy4; jcb; exact g
  iapply w_put (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := w1)
    g4.r0 g4.r3 (by rw [g4.r2]; exact hS) hpm (by bv_omega) (by subst hy4; simp [updX, g.r2])
    (by subst hy4; simp [updX]; exact h11) (by subst hy4; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g4.r2]; iexact HG
  iintro %y5 %hc5 HG
  have g5 := g4.clob hc5
  have q5 : ∀ r ∈ [18, 24, 27, 23], y5 r = y r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc5 _ (by decide)]; subst hy4; simp [updX])
  rw [g4.r2]
  sl_step Hc with Hsp
  all_goals try exact g5.r2
  sl_step Hc
  sl_regs y6 hy6
  have g6 : JcB x y6 S fp pc := by subst hy6; jcb; exact g5
  iapply jc_ui_d64 (s := (exec (put w1) i s).2) (s0 := s0) g6
    (by subst hy6; simp [updX, q5 18 (by simp), h18]) (by subst hy6; simp [updX, q5 24 (by simp), h24])
    (by subst hy6; simp [updX, q5 27 (by simp), h27]) (by subst hy6; simp [updX, q5 23 (by simp), h23])
    (by subst hy6 hy4; simp [updX]; exact h15) hfc (by simp [exec_put]; exact hk) hn
    (by simp [exec_put]; omega) hS hpm hfp (by simp [exec_put, k1]) (by simp [exec_put, k2])
    (by simp [exec_put, k3]) $$ Hc HR HΦ Hfn HG [H12 Hsp HPM HDE HFB] K
  unfold jcX; iframe H12 HPM HDE HFB; iexists _; iexact Hsp

set_option maxHeartbeats 8000000 in
/-- The S_INT `INC`/`DEC` case at `&jit_compile+0x16a4`. -/
theorem jc_ui_incdec {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h24 : y 24 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h23 : y 23 = BitVec.ofNat 64 (4 * k))
    (hfc : i.fc = fi.fc) (hop : op = 31 ∨ op = 32) (h28 : y 28 = BitVec.ofNat 64 op)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 16 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i (exec (unIArith op) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x16a4#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  have q1 : ∀ r ∈ [18, 24, 27, 23, 28], y1 r = y r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> (subst hy1; simp [updX])
  sl_step Hc
  sl_cases c
  · have hop' : op = 32 := by
      rcases hop with rfl | rfl
      · exfalso; apply c; rw [q1 28 (by simp), h28]; subst hy1; simp [updX, g.r0]
      · rfl
    subst hop'
    rw [exec_unI_dec]
    iapply jc_ui_d50 g1 (by rw [q1 18 (by simp), h18]) (by rw [q1 24 (by simp), h24])
      (by rw [q1 27 (by simp), h27]) (by rw [q1 23 (by simp), h23]) (by subst hy1; simp [updX])
      (by subst hy1; simp [updX]) hfc hk hn (by omega) hS hpm hfp k1 k2 k3 $$ Hc HR HΦ Hfn HG HXX K
  · have hop' : op = 31 := by
      rcases hop with rfl | rfl
      · rfl
      · exfalso; apply c; rw [q1 28 (by simp), h28]; subst hy1; simp [updX, g.r0]
    subst hop'
    rw [exec_unI_inc]
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_regs y2 hy2
    have g2 : JcB x y2 S fp pc := by subst hy2; jcb; exact g1
    iapply jc_ui_d50 g2 (by subst hy2; simp [updX, q1 18 (by simp), h18])
      (by subst hy2; simp [updX, q1 24 (by simp), h24])
      (by subst hy2; simp [updX, q1 27 (by simp), h27]) (by subst hy2; simp [updX, q1 23 (by simp), h23])
      (by subst hy2; simp [updX])
      (by subst hy2; simp [updX]) hfc hk hn (by omega) hS hpm hfp k1 k2 k3 $$ Hc HR HΦ Hfn HG HXX K

end
