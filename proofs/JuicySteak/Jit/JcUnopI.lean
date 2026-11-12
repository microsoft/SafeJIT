import JuicySteak.Jit.JcUnop

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The S_INT unop jump table at `4000fd50`, indexed by `op - 27`. -/
def unTgt (k : Nat) : BitVec 32 :=
  [&jit_compile+0x1720, &jit_compile+0x16d0, &jit_compile+0x1660, &jit_compile+0x15d0, &jit_compile+0x1674, &jit_compile+0x1674].getD k 0

theorem unTgt_img : (postText.drop 7700).take (tblB unTgt 6).length = tblB unTgt 6 := by
  decide +kernel

theorem ls_keep (rd k : Nat) (hrd : rd < 32) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 20) :
    (exec (loadStack rd (k : Int)) i s).2.pcMap = s.pcMap ∧ (exec (loadStack rd (k : Int)) i s).2.deoptExit = s.deoptExit ∧
      (exec (loadStack rd (k : Int)) i s).2.epilogue = s.epilogue := by
  rw [loadStack_exec, exec_LDX hrd (by decide : S1 < 32) _ (by omega) (by omega)]; simp

theorem exec_unIA' (op k : Nat) (i : JIn) (s : JS) : (exec (unIA op k) i s).2 =
    (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
      (exec (unIArith op) i (exec (guardInt A0 (k : Int)) i s).2).2).2 := by
  simp only [unIA, unIG, exec_bind]

theorem exec_unIN' (k : Nat) (i : JIn) (s : JS) : (exec (unIN k) i s).2 =
    (exec (SLTIU A3 A0 1 >>= fun _ => boxBool A3 >>= fun _ => storeStack A3 (k : Int) AT_BOOL) i
      (exec (guardInt A0 (k : Int)) i s).2).2 := by
  simp only [unIN, exec_bind]

theorem gb_facts (k : Nat) (i : JIn) (s : JS) (hnl : i.fc.nlocals ≤ 65535) :
    (exec (guardBool A0 (k : Int)) i s).2.stype.length = s.stype.length ∧
    (exec (guardBool A0 (k : Int)) i s).2.fix = s.fix ∧
    (exec (guardBool A0 (k : Int)) i s).2.buf.length ≤ s.buf.length + 3 ∧
    (exec (guardBool A0 (k : Int)) i s).2.pcMap = s.pcMap ∧
    (exec (guardBool A0 (k : Int)) i s).2.deoptExit = s.deoptExit ∧
    (exec (guardBool A0 (k : Int)) i s).2.epilogue = s.epilogue := by
  refine ⟨?_, ?_, (guardBool_grows A0 k).le i s hnl, ?_⟩
  · by_cases h : s.stype.getD k 0 = AT_BOOL
    · rw [exec_guardBool_triv (by simpa using h)]
    · rw [(guardBool_types h).1, List.length_set]
  all_goals by_cases h : s.stype.getD k 0 = AT_BOOL
  all_goals try (rw [exec_guardBool_triv (by simpa using h)]; try simp; done)
  all_goals rw [exec_guardBool' k i s h]; unfold refineRes deoptRes; split <;> simp

theorem exec_unB' (k : Nat) (i : JIn) (s : JS) : (exec (unB k) i s).2 =
    (exec (storeStack A3 (k : Int) AT_BOOL) i (exec (put 0x154693#32) i (exec (guardBool A0 (k : Int)) i s).2).2).2 := by
  simp only [unB, unBT, exec_bind, XORI]
  rfl

theorem shl2n (k : Nat) : BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mul_mod]

section
variable [G : JuicyGS]

/-- `jcX` with the value of the spill slot known. -/
def jcXw (S fbp : Addr) (fb : List Byte) (s : JS) (w : BitVec 64) : IP :=
  iprop(slots (S - 464) 12 ∗ ptsN S (.own 1) rwPerm 8 w ∗ jPcMap (S + 32) s.pcMap ∗
    jDE (S + 32) s.deoptExit s.epilogue ∗ bytesQ fbp (.own 1) rwPerm fb)

theorem jcXw_open {S fbp : Addr} {fb : List Byte} {s : JS} {w : BitVec 64} :
    jcXw S fbp fb s w ⊢ ptsN S (.own 1) rwPerm 8 w ∗ (∀ w', ptsN S (.own 1) rwPerm 8 w' -∗ jcX S fbp fb s) := by
  unfold jcXw jcX; iintro ⟨H1, H2, H3⟩; iframe H2; iintro %w' H2; iframe H1 H3; iexists w'; iexact H2

theorem jcX_w {S fbp : Addr} {fb : List Byte} {s : JS} {w : BitVec 64} : jcXw S fbp fb s w ⊢ jcX S fbp fb s := by
  unfold jcXw jcX; iintro ⟨H1, H2, H3⟩; iframe H1 H3; iexists w; iexact H2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The S_INT unop path (`40007c34`): load, guard, then the jump table. -/
theorem jc_ui_top {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h23 : y 23 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h24 : y 24 = BitVec.ofNat 64 op)
    (hfc : i.fc = fi.fc) (h27o : 27 ≤ op) (h32 : op ≤ 32)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 40 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗
      jcXw S fbp fb s0 (BitVec.ofNat 64 op) -∗
      jcK x f os S fp fbp fb Φ pc op
        (0, (exec (if op = 28 then unIN k else unIA op k) i (exec (loadStack 10 (k : Int)) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1580#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HI #HΦ #Hfn HG HXX K
  ihave #Hnl := fnRo_nl $$ Hfn
  ihave %hpure := fnRo_pure $$ Hfn
  have hnl6 : fi.fc.nlocals ≤ 65535 := hpure.1.2.2.1
  have hnl' : i.fc.nlocals + k < 2 ^ 20 := by rw [hfc]; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  rw [← hfc]
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (k := k)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, g.r2])
    (by subst hy1; simp [updX, g.r0]) (by subst hy1; simp [updX, h27]) (by decide) hnl'
    (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ Hnl [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have q2 : ∀ r ∈ [18, 23, 27, 24], y2 r = y r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc2 _ (by decide)]; subst hy1; simp [updX])
  obtain ⟨a1, -, a3⟩ := ls_facts 10 k (by decide) i s hnl' (by rw [hfc]; exact hnl6)
  obtain ⟨a4, a5, a6⟩ := ls_keep 10 k (by decide) i s hnl'
  generalize hS1 : (exec (loadStack 10 (k : Int)) i s).2 = S1 at a1 a3 a4 a5 a6 ⊢
  rw [g1.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  iapply w_gint (i := i) (s := S1) (j := S + 32#64) (fp := fp) (dq := .own 1) (r := 10) (k := k)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, g2.r0]) (by subst hy3; simp [updX, q2 27 (by simp), h27]) (by decide)
    (by rw [a1]; exact hk) (by subst hy3; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have q4 : ∀ r ∈ [18, 23, 27, 24], y4 r = y r := by
    intro r hr; rw [← q2 r hr]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (rw [hc4 _ (by decide)]; subst hy3; simp [updX])
  obtain ⟨b1, -, b3⟩ := gi_facts 10 k i S1 (by rw [hfc]; exact hnl6)
  obtain ⟨b4, b5, b6⟩ := guardInt_keep 10 k i S1
  generalize hS2 : (exec (guardInt 10 (k : Int)) i S1).2 = S2 at b1 b3 b4 b5 b6
  have hk' : k < S2.stype.length := by rw [b1, a1]; exact hk
  have hl' : S2.buf.length + 16 < 2 ^ 28 := by omega
  have kk1 : S2.pcMap = s0.pcMap := by rw [b4, a4, k1]
  have kk2 : S2.deoptExit = s0.deoptExit := by rw [b5, a5, k2]
  have kk3 : S2.epilogue = s0.epilogue := by rw [b6, a6, k3]
  obtain ⟨t, ht, rfl⟩ : ∃ t, t < 6 ∧ op = t + 27 := ⟨op - 27, by omega, by omega⟩
  rw [g3.r2]
  ihave HT := roImg_bytes (pm := pm) 7700 _ unTgt_img (by decide) $$ HI
  ihave ⟨Ht, -⟩ := tbl_rd _ 6 t ht (&_etext#64 + BitVec.ofNat 64 7700)
    (&rodata+0x1e10#64 + BitVec.ofNat 64 (4 * t)) (by bv_omega) $$ HT
  ihave ⟨Hsp, HXk⟩ := jcXw_open $$ HXX
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  have h24' : y4 24 = BitVec.ofNat 64 (t + 27) := by rw [q4 24 (by simp), h24]
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals sl_cases c
  all_goals try (exfalso; rw [h24', g4.r0] at c; revert c; decide)
  all_goals sl_step Hc
  all_goals sl_step Hc
  all_goals sl_step Hc
  all_goals sl_step Hc
  all_goals sl_step Hc with Ht
  all_goals try (rw [h24']; decide)
  all_goals sl_step Hc with Hsp
  all_goals try exact g4.r2
  all_goals sl_step Hc
  all_goals sl_regs y5 hy5
  all_goals ihave HXX := HXk $$ Hsp
  all_goals have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
  all_goals have r18 : y5 18 = y 18 := (by subst hy5; simp [updX, q4 18 (by simp)])
  all_goals have r23 : y5 23 = BitVec.ofNat 64 k := by subst hy5; simp [updX, q4 23 (by simp), h23]
  all_goals have r27 : y5 27 = BitVec.ofNat 64 k := by subst hy5; simp [updX, q4 27 (by simp), h27]
  all_goals have r24 : y5 24 = BitVec.ofNat 64 (4 * k) := (by subst hy5; simp [updX, q4 27 (by simp), h27, shl2n])
  all_goals rw [← hS1]
  · rw [show BitVec.signExtend 64 (unTgt 0) &&& 18446744073709551614#64 = &jit_compile+0x1720#64 by decide,
      if_neg (by decide)]
    rw [exec_unIA', show A0 = 10 from rfl, hS1, hS2]
    iapply jc_ui_neg g5 (r18.trans h18) r23 r27 r24 hfc rfl hk' hn hl' hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K
  · rw [show BitVec.signExtend 64 (unTgt 1) &&& 18446744073709551614#64 = &jit_compile+0x16d0#64 by decide,
      if_pos (by decide), exec_unIN', show guardInt A0 (k : Int) = guardInt 10 (k : Int) from rfl, hS1, hS2]
    iapply jc_ui_not g5 (r18.trans h18) r23 r27 r24 hfc hk' hn (by omega) hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K
  · rw [show BitVec.signExtend 64 (unTgt 2) &&& 18446744073709551614#64 = &jit_compile+0x1660#64 by decide,
      if_neg (by decide), exec_unIA', show A0 = 10 from rfl, hS1, hS2]
    iapply jc_ui_bnot g5 (r18.trans h18) r23 r27 r24 hfc rfl hk' hn (by omega) hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K
  · rw [show BitVec.signExtend 64 (unTgt 3) &&& 18446744073709551614#64 = &jit_compile+0x15d0#64 by decide,
      if_neg (by decide), exec_unIA', show A0 = 10 from rfl, hS1, hS2]
    iapply jc_ui_tonum g5 (r18.trans h18) r23 r27 r24 hfc rfl hk' hn (by omega) hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K
  · rw [show BitVec.signExtend 64 (unTgt 4) &&& 18446744073709551614#64 = &jit_compile+0x1674#64 by decide,
      if_neg (by decide), exec_unIA', show A0 = 10 from rfl, hS1, hS2]
    iapply jc_ui_incdec g5 (r18.trans h18) r23 r27 r24 hfc (Or.inl rfl) (by subst hy5; simp [updX]) hk' hn (by omega) hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K
  · rw [show BitVec.signExtend 64 (unTgt 5) &&& 18446744073709551614#64 = &jit_compile+0x1674#64 by decide,
      if_neg (by decide), exec_unIA', show A0 = 10 from rfl, hS1, hS2]
    iapply jc_ui_incdec g5 (r18.trans h18) r23 r27 r24 hfc (Or.inr rfl) (by subst hy5; simp [updX]) hk' hn (by omega) hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K

set_option maxHeartbeats 8000000 in
/-- The S_BOOL unary store at `&jit_compile+0x1870`: `store_stack(A3, k)` with type `AT_BOOL` from the spill slot. -/
theorem jc_ub_st {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h27 : y 27 = BitVec.ofNat 64 k) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 7 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗
      jcXw S fbp fb s0 (BitVec.ofNat 64 3) -∗
      jcK x f os S fp fbp fb Φ pc op (0, (exec (storeStack A3 (k : Int) AT_BOOL) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1870#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  ihave ⟨Hsp, HXk⟩ := jcXw_open $$ HXX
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
  sl_step Hc with Hsp
  all_goals try exact g4.r2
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
  have hb : BitVec.extractLsb' 0 8 (BitVec.ofNat 64 3) = BitVec.ofNat 8 3 := by decide
  have hw : BitVec.extractLsb' 0 32 (y4 0 + 18446744073709551615#64) = BitVec.ofInt 32 (-1) := by
    rw [g4.r0]; decide
  rw [hw]
  ihave HT := Hcl $$ Hps [Hk] Hpq Hw4
  · rw [← hb]; iexact Hk
  ihave HXX := HXk $$ Hsp
  have z18 : z 18 = BitVec.ofNat 64 (pc + opSize op) := by
    subst hz; simp [updX]; rw [hc4 18 (by decide)]; subst hy3; simp [updX]; exact h18
  rw [hfc, show AT_BOOL = 3 from rfl]; simp only [Int.toNat_natCast]
  iapply jc_tail (y := z) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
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

set_option maxHeartbeats 8000000 in
/-- A call of `guard_bool(j, A0, k)` (`guard_bool.constprop.0`) from the body. -/
theorem w_gbool {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {j fp : Addr} {dq : DFrac} {k : Nat} {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hsp : (y 2).toNat % 16 = 0) (hpm : pm.r = true)
    (hj : j.toNat % 8 = 0) (h10 : y 10 = j) (h11 : y 11 = BitVec.ofNat 64 k) (hk : k < s.stype.length)
    (hnl : i.fc.nlocals ≤ 65535)
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) (hl : s.buf.length + 3 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ gbW os j fp dq (y 2) s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗ gbW os j fp dq (y 2) (exec (guardBool A0 (k : Int)) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&guard_bool#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ HW K
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 40 (by omega) $$ HW
  iapply guard_bool_bin y f os Φ pm i s k hy0 hy3 hsp hpm (by rw [h10]; exact hj) h11 hk hl
    $$ Hc HR HΦ [Hs] Hos HS He HA [HJ HF HG HT]
  · iexact Hs
  · rw [h10]; unfold jCore; iframe HJ HF HG HT
  iintro %y' %hc Hs Hos HS He HA HC
  rw [h1, hP]
  iapply K $$ %y' %hc
  iapply gbW_close 40 (by omega)
  unfold jCore; icases HC with ⟨HJ, HF, HG, HT⟩
  rw [(gb_facts k i s hnl).2.1, h10]
  iframe Hs Hos HS He HA HJ HF HG HT HX Hfn Hs1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The S_BOOL unop path (`40007ef4`): `NOT` of a known boolean. -/
theorem jc_ub {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h27 : y 27 = BitVec.ofNat 64 k) (h10 : y 10 = BitVec.ofNat 64 3) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 40 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗
      jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op (0, (exec (unB k) i (exec (loadStack 10 (k : Int)) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1840#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  ihave #Hnl := fnRo_nl $$ Hfn
  ihave %hpure := fnRo_pure $$ Hfn
  have hnl6 : fi.fc.nlocals ≤ 65535 := hpure.1.2.2.1
  have hnl' : i.fc.nlocals + k < 2 ^ 20 := by rw [hfc]; omega
  unfold jcX; icases HXX with ⟨H12, ⟨%w, Hsp⟩, HPM, HDE, HFB⟩
  sl_step Hc
  sl_step Hc with Hsp
  all_goals try exact g.r2
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  rw [← hfc]
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (k := k)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, g.r2])
    (by subst hy1; simp [updX, g.r0]) (by subst hy1; simp [updX, h27]) (by decide) hnl'
    (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ Hnl [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have q2 : ∀ r ∈ [18, 27], y2 r = y r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl <;> (rw [hc2 _ (by decide)]; subst hy1; simp [updX])
  obtain ⟨a1, -, a3⟩ := ls_facts 10 k (by decide) i s hnl' (by rw [hfc]; exact hnl6)
  obtain ⟨a4, a5, a6⟩ := ls_keep 10 k (by decide) i s hnl'
  generalize hS1 : (exec (loadStack 10 (k : Int)) i s).2 = S1 at a1 a3 a4 a5 a6 ⊢
  rw [g1.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  iapply w_gbool (i := i) (s := S1) (j := S + 32#64) (fp := fp) (dq := .own 1) (k := k)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX, q2 27 (by simp), h27]) (by rw [a1]; exact hk) (by rw [hfc]; exact hnl6)
    (by subst hy3; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have q4 : ∀ r ∈ [18, 27], y4 r = y r := by
    intro r hr; rw [← q2 r hr]; simp at hr
    rcases hr with rfl | rfl <;> (rw [hc4 _ (by decide)]; subst hy3; simp [updX])
  obtain ⟨b1, -, b3, b4, b5, b6⟩ := gb_facts k i S1 (by rw [hfc]; exact hnl6)
  generalize hS2 : (exec (guardBool A0 (k : Int)) i S1).2 = S2 at b1 b3 b4 b5 b6
  rw [← hS1, exec_unB', hS1, hS2, g3.r2]
  iapply jc_put4 (i := i) (s := S2) (w := 0x154693#32) g4 hS hpm (by omega) (by simp) $$ Hc HR HΦ HG
  iintro %y5 %⟨g5, q⟩ HG
  rw [show (&jit_compile+0x1860#64 : Addr) + 16#64 = &jit_compile+0x1870#64 from rfl]
  iapply jc_ub_st (s0 := s0) g5 (by rw [q 18 (by decide) (by decide), q4 18 (by simp), h18])
    (by rw [q 27 (by decide) (by decide), q4 27 (by simp), h27]) hfc
    (by simp [exec_put]; rw [b1, a1]; exact hk) hn (by simp [exec_put]; omega) hS hpm hfp
    (by simp [exec_put, b4, a4, k1]) (by simp [exec_put, b5, a5, k2]) (by simp [exec_put, b6, a6, k3])
    $$ Hc HR HΦ Hfn HG [H12 Hsp HPM HDE HFB] K
  unfold jcXw; rw [h10]; iframe H12 Hsp HPM HDE HFB

set_option maxHeartbeats 8000000 in
/-- The S_DOUBLE unary store at `&jit_compile+0x1808`: `store_stack(A3, k)` with type `AT_DOUBLE`. -/
theorem jc_ud_st {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h23 : y 23 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 7 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op (0, (exec (storeStack 13 (k : Int) 2) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1808#64, y, f⟩) {{ Φ }} := by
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
    subst hy3; simp only [updX]; simp; rw [h23]; exact e
  iapply w_sdx (i := i) (s := s)
    (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 13) (base := 9)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g.r2])
    (by subst hy3; simp [updX, g.r0]) (by subst hy3; simp [updX, g.r0]) y13 (by decide) (by decide)
    (by omega) (by omega) (by subst hy3; simp [updX]; rfl) rfl hl
    $$ Hc HR HΦ [Hs Hos HS He HA HJ HF HG HT HX Hfn]
  · rw [g3.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have z27 : y4 27 = BitVec.ofNat 64 k := by
    rw [hc4 27 (by decide)]; subst hy3; simp [updX]; exact h27
  rw [exec_storeStack (show 13 < 32 by decide) _ _ (by rw [hfc]; omega) (by rw [hfc]; omega)]
  rw [exec_SDX (show 13 < 32 by decide) (show 9 < 32 by decide) _ (by omega) (by omega)]
  rw [g3.r2]
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn⟩
  ihave ⟨%ps, %pq, %b0, %w0, %hpq, Hps, Hk, Hpq, Hw4, Hcl⟩ := ty_store (S + 32#64) k 2
    (by simpa using hk) (by decide) $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g4.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [z27]; done)
  sl_step Hc
  sl_step Hc with Hpq
  all_goals try (rw [g4.r2]; bv_omega)
  have hsh : y4 27 <<< 2#6 = BitVec.ofNat 64 (4 * k) := by
    rw [z27]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw4
  all_goals try (rw [hsh])
  sl_regs z hz
  have gz : JcB x z S fp pc := by subst hz; jcb; exact g4
  have hb : BitVec.extractLsb' 0 8 (y4 0 + 2#64) = BitVec.ofNat 8 2 := by
    rw [g4.r0]; decide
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
      buf := s.buf ++ sdxCode 13 S1 (((fi.fc.nlocals : Int) + k) * 8),
      stype := s.stype.set k 2, ssrc := s.ssrc.set k (-1) })
    (by simp) gz.r0 gz.r2 hS $$ Hc [Hs Hos HS He HA HJ HF HG HT HX Hfn HXX]
  · unfold jcW gbW jCore; isplitl [Hs Hos HS He HA HF HG HT HX Hfn HJ]
    · iframe Hs Hos HS He HA HF HG HT HX Hfn; rw [show S1 = 9 from rfl]; iexact HJ
    · iapply jcX_of (s := s0) (s' := { s with
        buf := s.buf ++ sdxCode 13 S1 (((fi.fc.nlocals : Int) + k) * 8),
        stype := s.stype.set k 2, ssrc := s.ssrc.set k (-1) }) k1 k2 k3; iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 gz (by rw [z18]; simp) hy') HW

set_option maxHeartbeats 16000000 in
/-- The S_DOUBLE unary tail at `&jit_compile+0x17b0`: `FMV.X.D`, the NaN canonicalisation, and the store. -/
theorem jc_ud_cn {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h23 : y 23 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 12 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op (0, cnS k i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x17b0#64, y, f⟩) {{ Φ }} := by
  have c2 : (cn2 i s).buf.length = s.buf.length + 2 ∧ (cn2 i s).stype = s.stype ∧
      (cn2 i s).pcMap = s.pcMap ∧ (cn2 i s).deoptExit = s.deoptExit ∧ (cn2 i s).epilogue = s.epilogue := by
    simp [cn2, exec_put]
  have c4 : (cn4 i s).buf.length = s.buf.length + 4 ∧ (cn4 i s).stype = s.stype ∧
      (cn4 i s).pcMap = s.pcMap ∧ (cn4 i s).deoptExit = s.deoptExit ∧ (cn4 i s).epilogue = s.epilogue := by
    simp [cn4, exec_put, c2.1, c2.2]
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  iapply jc_put4 (i := i) (s := s) (w := 0xe20006d3#32) g hS hpm (by omega) (by simp) $$ Hc HR HΦ HG
  iintro %y1 %⟨g1, q1⟩ HG
  rw [show (&jit_compile+0x17b0#64 : Addr) + 16#64 = &jit_compile+0x17c0#64 from rfl]
  iapply jc_put4 (i := i) (w := 0x126e063#32) g1 hS hpm (by simp [exec_put]; omega) (by simp) $$ Hc HR HΦ HG
  iintro %y2 %⟨g2, q2⟩ HG
  rw [show (&jit_compile+0x17c0#64 : Addr) + 16#64 = &jit_compile+0x17d0#64 from rfl]
  rw [show (exec (put 0x126e063#32) i (exec (put 0xe20006d3#32) i s).2).2 = cn2 i s from rfl]
  have p2 : ∀ r, r ∉ callerSaved → r ≠ 1 → y2 r = y r := fun r a b => by rw [q2 r a b, q1 r a b]
  ihave ⟨HL, HG⟩ := gbW_len $$ HG
  sl_step Hc with HL
  all_goals try (rw [g2.r2]; done)
  all_goals try (rw [g2.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  ispecialize HG $$ HL
  obtain ⟨n1, hn1⟩ : ∃ n, (cn2 i s).buf.length = n + 1 := ⟨s.buf.length + 1, by omega⟩
  have y24 : y3 24 = BitVec.ofNat 64 ((cn2 i s).buf.length - 1) := by
    subst hy3; simp [updX]; rw [hn1, sext_ofNat (by omega), addiw_m1 (by omega)]; simp
  iapply w_put (i := i) (s := cn2 i s) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x7ff86b7#32)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX]; try rfl) (by subst hy3; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  rw [g3.r2]
  have z24 : y4 24 = BitVec.ofNat 64 ((cn2 i s).buf.length - 1) := by rw [hc4 24 (by decide), y24]
  have p4 : ∀ r, r ∉ callerSaved → r ≠ 1 → r ≠ 24 → y4 r = y r := fun r a b c => by
    rw [hc4 r a, ← p2 r a b]; subst hy3; simp [updX]
    have : r ≠ 11 := by rintro rfl; simp [callerSaved] at a
    have : r ≠ 10 := by rintro rfl; simp [callerSaved] at a
    have : r ≠ 15 := by rintro rfl; simp [callerSaved] at a
    simp_all
  iapply jc_put4 (i := i) (w := 0x2469693#32) g4 hS hpm (by simp [exec_put]; omega) (by simp) $$ Hc HR HΦ HG
  iintro %y5 %⟨g5, q5⟩ HG
  rw [show (&jit_compile+0x17e8#64 : Addr) + 16#64 = &jit_compile+0x17f8#64 from rfl]
  rw [show (exec (put 0x2469693#32) i (exec (put 0x7ff86b7#32) i (cn2 i s)).2).2 = cn4 i s from rfl]
  ihave ⟨HL, HG⟩ := gbW_len $$ HG
  sl_step Hc with HL
  all_goals try (rw [g5.r2]; done)
  all_goals try (rw [g5.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y6 hy6
  have g6 : JcB x y6 S fp pc := by subst hy6; jcb; exact g5
  ispecialize HG $$ HL
  iapply w_patch (i := i) (s := cn4 i s) (j := S + 32#64) (at_ := (cn2 i s).buf.length - 1)
    (t := (cn4 i s).buf.length) g6.r0 (by bv_omega)
    (by subst hy6; simp [updX, g5.r2])
    (by subst hy6; simp [updX]; rw [q5 24 (by decide) (by decide), z24])
    (by subst hy6; simp [updX]; rw [sext_ofNat (by omega)])
    (by omega) (by omega) (by subst hy6; simp [updX]; rfl) rfl $$ Hc [HG]
  · rw [g6.r2]; iexact HG
  iintro %y7 %hc7 HG
  have g7 := g6.clob hc7
  have p7 : ∀ r ∈ [18, 23, 27], y7 r = y r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl <;>
      (rw [hc7 _ (by decide)]; subst hy6; simp [updX]; rw [q5 _ (by decide) (by decide), p4 _ (by decide) (by decide) (by decide)])
  rw [g6.r2]
  unfold cnS
  iapply jc_ud_st (s0 := s0) g7 (by rw [p7 18 (by simp), h18]) (by rw [p7 23 (by simp), h23])
    (by rw [p7 27 (by simp), h27]) hfc (by rw [patchTo_stype, c4.2.1]; exact hk) hn
    (by rw [patchTo_len]; omega) hS hpm hfp (by simp [exec_patchTo, c4.2.2.1, k1])
    (by simp [exec_patchTo, c4.2.2.2.1, k2]) (by simp [exec_patchTo, c4.2.2.2.2, k3])
    $$ Hc HR HΦ Hfn HG HXX K

omit G in
theorem ldd_keep (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 59) :
    (exec (loadDouble fr (k : Int)) i s).2.pcMap = s.pcMap ∧ (exec (loadDouble fr (k : Int)) i s).2.deoptExit = s.deoptExit ∧
      (exec (loadDouble fr (k : Int)) i s).2.epilogue = s.epilogue := by
  rw [exec_loadDouble fr k i s hn]
  generalize s.stype.getD k 0 = t
  by_cases hA : t = AT_INT
  · subst hA; rw [exec_ldRest_int]; simp [exec_put]
  by_cases hB : t = AT_DOUBLE
  · subst hB; rw [exec_ldRest_dbl]; simp [exec_put]
  rw [exec_ldRest_gen fr t i _ hA hB, ldG_eq]
  unfold patchRes deoptRes; repeat' split
  all_goals simp [exec_put]

omit G in
theorem dUA_eq (op k : Nat) (i : JIn) (s : JS) :
    (exec (dUA op k) i s).2 = cnS k i (exec (dUOp op) i (exec (loadDouble 0 (k : Int)) i s).2).2 := by
  simp only [dUA, dUX, dblT, exec_bind]; rfl

omit G in
theorem dUOp_neg (i : JIn) (s : JS) : (exec (dUOp 27) i s).2 = (exec (put 0x22001053#32) i s).2 := rfl

omit G in
theorem dUOp_inc (i : JIn) (s : JS) : (exec (dUOp 31) i s).2 =
    (exec (put 0x2107053#32) i (exec (put 0xd20280d3#32) i (exec (put 0x100293#32) i s).2).2).2 := rfl

omit G in
theorem dUOp_dec (op : Nat) (h1 : op ≠ 27) (h2 : op ≠ 31) (i : JIn) (s : JS) : (exec (dUOp op) i s).2 =
    (exec (put 0xa107053#32) i (exec (put 0xd20280d3#32) i (exec (put 0x100293#32) i s).2).2).2 := by
  have e1 : op ≠ Sep.Op.NEG := h1
  have e2 : op ≠ Op.INC := h2
  simp only [dUOp, if_neg e1, if_neg e2, exec_bind]; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The S_DOUBLE non-`TONUM` unop path (`40007e04`). -/
theorem jc_ud {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h23 : y 23 = BitVec.ofNat 64 k) (h27 : y 27 = BitVec.ofNat 64 k) (h28 : y 28 = BitVec.ofNat 64 op)
    (hop : op < 256) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 40 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0)
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗
      jcXw S fbp fb s0 (BitVec.ofNat 64 op) -∗
      jcK x f os S fp fbp fb Φ pc op (0, (exec (dUA op k) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1750#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  ihave #Hnl := fnRo_nl $$ Hfn
  ihave %hpure := fnRo_pure $$ Hfn
  have hnl6 : fi.fc.nlocals ≤ 65535 := hpure.1.2.2.1
  have hnl' : i.fc.nlocals + k < 2 ^ 20 := by rw [hfc]; omega
  obtain ⟨a1, -, a3⟩ := ld_facts 0 k i s hnl' (by rw [hfc]; exact hnl6)
  obtain ⟨a4, a5, a6⟩ := ldd_keep 0 k i s (by omega)
  rw [dUA_eq]
  ihave ⟨Hsp, HXk⟩ := jcXw_open $$ HXX
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hsp
  all_goals try (simp [updX, g.r2]; done)
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  rw [← hfc]
  iapply w_ldbl (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (fr := 0) (k := k)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, g.r2])
    (by subst hy1; simp [updX, g.r0]) (by subst hy1; simp [updX, h27]) (by decide) hk hnl'
    (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ Hnl [HG]
  · rw [g1.r2]; iexact HG
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have q2 : ∀ r ∈ [18, 23, 27], y2 r = y r := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl <;> (rw [hc2 _ (by decide)]; subst hy1; simp [updX])
  generalize hS1 : (exec (loadDouble 0 (k : Int)) i s).2 = S1 at a1 a3 a4 a5 a6 ⊢
  have ne27 : op ≠ 27 → BitVec.ofNat 64 op ≠ 27#64 := fun h e => by
    have := congrArg BitVec.toNat e; simp at this; omega
  have ne31 : op ≠ 31 → BitVec.ofNat 64 op ≠ 31#64 := fun h e => by
    have := congrArg BitVec.toNat e; simp at this; omega
  rw [g1.r2]
  sl_step Hc with Hsp
  all_goals try exact g2.r2
  sl_step Hc
  sl_step Hc
  sl_cases c
  · -- NEG
    sl_regs y3 hy3
    have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
    have e : op = 27 := by
      by_cases h : op = 27; exact h; exfalso; apply ne27 h; subst hy1 hy3; simp [updX, g2.r0] at c; rw [← h28]; exact c
    subst e
    rw [dUOp_neg]
    iapply jc_put4 (i := i) (s := S1) (w := 0x22001053#32) g3 hS hpm (by omega) (by simp) $$ Hc HR HΦ HG
    iintro %y4 %⟨g4, q4⟩ HG
    rw [show (&jit_compile+0x18a8#64 : Addr) + 16#64 = &jit_compile+0x18b8#64 from rfl]
    sl_step Hc
    sl_regs y5 hy5
    have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
    have p5 : ∀ r ∈ [18, 23, 27], y5 r = y r := by
      intro r hr; rw [← q2 r hr]; simp at hr
      rcases hr with rfl | rfl | rfl <;> (subst hy5; (try simp only [updX]); rw [q4 _ (by decide) (by decide)]; subst hy3; try simp [updX])
    ihave HXX := HXk $$ Hsp
    rw [← hfc] at hn
    iapply jc_ud_cn (s0 := s0) g5 (by rw [p5 18 (by simp), h18]) (by rw [p5 23 (by simp), h23])
      (by rw [p5 27 (by simp), h27]) hfc (by simp [exec_put, a1]; exact hk) (by rw [← hfc]; exact hnl')
      (by simp [exec_put]; omega) hS hpm hfp (by simp [exec_put, a4, k1]) (by simp [exec_put, a5, k2])
      (by simp [exec_put, a6, k3]) $$ Hc HR HΦ Hfn HG HXX K
  · sl_regs y3 hy3
    have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
    have e27 : op ≠ 27 := by
      intro h; subst h; subst hy1 hy3; simp [g2.r0] at c; rw [h28] at c; exact c rfl
    have p3 : ∀ r ∈ [18, 23, 27], y3 r = y r := by
      intro r hr; rw [← q2 r hr]; simp at hr
      rcases hr with rfl | rfl | rfl <;> (subst hy3; try simp [updX])
    have h3 : y3 28 = BitVec.ofNat 64 op := by subst hy1 hy3; simp [updX]; exact h28
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc with Hsp
    all_goals try (simp [updX, g3.r2]; done)
    sl_step Hc
    sl_regs y4 hy4
    have g4 : JcB x y4 S fp pc := by subst hy4; jcb; exact g3
    iapply w_put (i := i) (s := S1) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x100293#32)
      g4.r0 g4.r3 (by rw [g4.r2]; exact hS) hpm (by bv_omega) (by subst hy4; simp [updX, g3.r2])
      (by subst hy4; simp [updX]; try rfl) (by subst hy4; simp [updX]; try rfl) rfl (by omega)
      $$ Hc HR HΦ [HG]
    · rw [g4.r2]; iexact HG
    iintro %y5 %hc5 HG
    have g5 := g4.clob hc5
    have p5 : ∀ r ∈ [18, 23, 27], y5 r = y r := by
      intro r hr; rw [← p3 r hr]; simp at hr
      rcases hr with rfl | rfl | rfl <;> (rw [hc5 _ (by decide)]; subst hy4; simp [updX])
    rw [g4.r2]
    iapply jc_put4 (i := i) (w := 0xd20280d3#32) g5 hS hpm (by simp [exec_put]; omega) (by simp) $$ Hc HR HΦ HG
    iintro %y6 %⟨g6, q6⟩ HG
    rw [show (&jit_compile+0x1784#64 : Addr) + 16#64 = &jit_compile+0x1794#64 from rfl]
    have p6 : ∀ r ∈ [18, 23, 27], y6 r = y r := by
      intro r hr; rw [← p5 r hr]; simp at hr
      rcases hr with rfl | rfl | rfl <;> exact q6 _ (by decide) (by decide)
    sl_step Hc with Hsp
    all_goals try exact g6.r2
    sl_step Hc
    sl_step Hc
    sl_cases c2
    · -- INC
      sl_regs y7 hy7
      have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
      have e : op = 31 := by
        by_cases h : op = 31; exact h; exfalso; apply ne31 h; subst hy7 hy4; simp [g6.r0] at c2; rw [← h3]; exact c2
      subst e
      rw [dUOp_inc]
      iapply jc_put4 (i := i) (w := 0x2107053#32) g7 hS hpm (by simp [exec_put]; omega) (by simp) $$ Hc HR HΦ HG
      iintro %y8 %⟨g8, q8⟩ HG
      rw [show (&jit_compile+0x18bc#64 : Addr) + 16#64 = &jit_compile+0x18cc#64 from rfl]
      sl_step Hc
      sl_regs y9 hy9
      have g9 : JcB x y9 S fp pc := by subst hy9; jcb; exact g8
      have p9 : ∀ r ∈ [18, 23, 27], y9 r = y r := by
        intro r hr; rw [← p6 r hr]; simp at hr
        rcases hr with rfl | rfl | rfl <;> (subst hy9; (try simp only [updX]); rw [q8 _ (by decide) (by decide)]; subst hy7; try simp [updX])
      ihave HXX := HXk $$ Hsp
      iapply jc_ud_cn (s0 := s0) g9 (by rw [p9 18 (by simp), h18]) (by rw [p9 23 (by simp), h23])
        (by rw [p9 27 (by simp), h27]) hfc (by simp [exec_put, a1]; exact hk) (by rw [← hfc]; exact hnl')
        (by simp [exec_put]; omega) hS hpm hfp (by simp [exec_put, a4, k1]) (by simp [exec_put, a5, k2])
        (by simp [exec_put, a6, k3]) $$ Hc HR HΦ Hfn HG HXX K
    · -- DEC
      sl_regs y7 hy7
      have g7 : JcB x y7 S fp pc := by subst hy7; jcb; exact g6
      have e31 : op ≠ 31 := by
        intro h; subst h; subst hy7 hy4; simp [g6.r0] at c2; rw [h3] at c2; exact c2 rfl
      rw [dUOp_dec op e27 e31]
      iapply jc_put4 (i := i) (w := 0xa107053#32) g7 hS hpm (by simp [exec_put]; omega) (by simp) $$ Hc HR HΦ HG
      iintro %y8 %⟨g8, q8⟩ HG
      rw [show (&jit_compile+0x17a0#64 : Addr) + 16#64 = &jit_compile+0x17b0#64 from rfl]
      have p8 : ∀ r ∈ [18, 23, 27], y8 r = y r := by
        intro r hr; rw [← p6 r hr]; simp at hr
        rcases hr with rfl | rfl | rfl <;> (rw [q8 _ (by decide) (by decide)]; subst hy7; try simp [updX])
      ihave HXX := HXk $$ Hsp
      iapply jc_ud_cn (s0 := s0) g8 (by rw [p8 18 (by simp), h18]) (by rw [p8 23 (by simp), h23])
        (by rw [p8 27 (by simp), h27]) hfc (by simp [exec_put, a1]; exact hk) (by rw [← hfc]; exact hnl')
        (by simp [exec_put]; omega) hS hpm hfp (by simp [exec_put, a4, k1]) (by simp [exec_put, a5, k2])
        (by simp [exec_put, a6, k3]) $$ Hc HR HΦ Hfn HG HXX K

omit G in
theorem exec_dNC (i : JIn) (s : JS) :
    (exec dNC i s).2 = (exec (deoptIf 6 20 5) i (exec (put 0x3055293#32) i s).2).2 := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- The S_DOUBLE `TONUM` path (`40006eb4`): nothing if `k` is known to be a number, else a range check. -/
theorem jc_utn {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s s0 : JS}
    {S fp fbp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + opSize op))
    (h27 : y 27 = BitVec.ofNat 64 k) (h13 : y 13 = 1#64) (hfc : i.fc = fi.fc)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k < 2 ^ 20) (hl : s.buf.length + 40 < 2 ^ 28)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) (hg : s.guards = [])
    (k1 : s.pcMap = s0.pcMap) (k2 : s.deoptExit = s0.deoptExit) (k3 : s.epilogue = s0.epilogue) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ gbW os (S + 32) fp (.own 1) S s -∗ jcX S fbp fb s0 -∗
      jcK x f os S fp fbp fb Φ pc op (0, if s.stype.getD k 0 = AT_INT ∨ s.stype.getD k 0 = AT_DOUBLE then s
        else (exec dNC i (exec (loadStack 10 (k : Int)) i s).2).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x142c#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hfn HG HXX K
  ihave #Hnl := fnRo_nl $$ Hfn
  ihave %hpure := fnRo_pure $$ Hfn
  have hnl6 : fi.fc.nlocals ≤ 65535 := hpure.1.2.2.1
  have hnl' : i.fc.nlocals + k < 2 ^ 20 := by rw [hfc]; omega
  unfold gbW jCore
  icases HG with ⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, Hfn2⟩
  ihave ⟨%ps, %ht, Hps, Hk, Hcl⟩ := ty_read (S + 32#64) k hk $$ HT
  sl_step Hc with Hps
  all_goals try (rw [g.r2]; bv_omega)
  sl_step Hc
  sl_step Hc with Hk
  all_goals try (rw [h27]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ihave HT := Hcl $$ Hps Hk
  have key : ∀ b : BitVec 8, (b = 1#8 ∨ b = 2#8) ↔
      ¬ (1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32
        (BitVec.setWidth 64 b + 18446744073709551615#64)) &&& 255#64) := by
    intro b; bv_decide
  have tv : (s.stype.getD k 0 = 1 ∨ s.stype.getD k 0 = 2) ↔
      (BitVec.ofNat 8 (s.stype.getD k 0) = 1#8 ∨ BitVec.ofNat 8 (s.stype.getD k 0) = 2#8) := by
    constructor
    · intro h; rcases h with h | h
      · left; rw [h]
      · right; rw [h]
    · intro h; rcases h with h | h
      · left; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      · right; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
  sl_cases c
  rotate_left
  · have hb : s.stype.getD k 0 = AT_INT ∨ s.stype.getD k 0 = AT_DOUBLE := by
      apply tv.2; apply (key _).2; rw [h13] at c; exact c
    sl_step Hc
    sl_regs z hz
    have gz : JcB x z S fp pc := by subst hz; jcb; exact g
    have z18 : z 18 = BitVec.ofNat 64 (pc + opSize op) := by subst hz; simp [updX, h18]
    unfold jcK
    rw [if_pos hb, if_pos (by simp [hg])]
    iapply K $$ %z %(JcP.mk15 gz (by rw [z18]; simp) (fun _ _ => rfl))
    unfold jcW gbW jCore
    iframe Hs Hos HS He HA HJ HF HG HT HX Hfn2
    iapply jcX_of (s := s0) (s' := s) k1 k2 k3; iexact HXX
  have hb : ¬(s.stype.getD k 0 = AT_INT ∨ s.stype.getD k 0 = AT_DOUBLE) := by
    intro h; rw [h13] at c; exact ((key _).1 (tv.1 h)) c
  rw [if_neg hb]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  rw [← hfc]
  iapply w_ldstack (i := i) (s := s) (j := S + 32#64) (fp := fp) (dq := .own 1) (rd := 10) (k := k)
    g1.r0 g1.r3 (by rw [g1.r2]; exact hS) hpm (by bv_omega) (by omega) (by subst hy1; simp [updX, g.r2])
    (by subst hy1; simp [updX, g.r0]) (by subst hy1; simp [updX, h27]) (by decide) hnl'
    (by subst hy1; simp [updX]; rfl) rfl (by omega)
    $$ Hc HR HΦ Hnl [Hs Hos HS He HA HJ HF HG HT HX Hfn2]
  · rw [g1.r2]; unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX Hfn2
  iintro %y2 %hc2 HG
  have g2 := g1.clob hc2
  have q2 : y2 18 = y 18 := by rw [hc2 _ (by decide)]; subst hy1; simp [updX]
  obtain ⟨a1, -, a3⟩ := ls_facts 10 k (by decide) i s hnl' (by rw [hfc]; exact hnl6)
  obtain ⟨a4, a5, a6⟩ := ls_keep 10 k (by decide) i s hnl'
  generalize hS1 : (exec (loadStack 10 (k : Int)) i s).2 = S1 at a1 a3 a4 a5 a6 ⊢
  rw [g1.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  iapply w_put (i := i) (s := S1) (j := S + 32#64) (fp := fp) (dq := .own 1) (w := 0x3055293#32)
    g3.r0 g3.r3 (by rw [g3.r2]; exact hS) hpm (by bv_omega) (by subst hy3; simp [updX, g2.r2])
    (by subst hy3; simp [updX]; try rfl) (by subst hy3; simp [updX]; try rfl) rfl (by omega)
    $$ Hc HR HΦ [HG]
  · rw [g3.r2]; iexact HG
  iintro %y4 %hc4 HG
  have g4 := g3.clob hc4
  have q4 : y4 18 = y 18 := by rw [hc4 _ (by decide), ← q2]; subst hy3; simp [updX]
  rw [g3.r2]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y5 hy5
  have g5 : JcB x y5 S fp pc := by subst hy5; jcb; exact g4
  iapply w_deopt (i := i) (s := (exec (put 0x3055293#32) i S1).2) (j := S + 32#64) (fp := fp) (dq := .own 1)
    (f3 := 6) (rs1 := 20) (rs2 := 5)
    g5.r0 g5.r3 (by rw [g5.r2]; exact hS) hpm (by bv_omega) (by subst hy5; simp [updX, g4.r2])
    (by subst hy5; simp [updX, g4.r0]) (by subst hy5; simp [updX, g4.r0]) (by subst hy5; simp [updX, g4.r0])
    (by decide) (by decide) (by decide) (by subst hy5; simp [updX]; rfl) rfl (by simp [exec_put]; omega)
    $$ Hc HR HΦ [HG]
  · rw [g5.r2]; iexact HG
  iintro %y6 %hc6 HG
  have g6 := g5.clob hc6
  have q6 : y6 18 = BitVec.ofNat 64 (pc + opSize op) := by
    rw [hc6 _ (by decide), ← h18, ← q4]; subst hy5; simp [updX]
  rw [g5.r2, exec_dNC]
  iapply jc_tail2 (y := y6) (S := S) (fp := fp) (fbp := fbp) (fb := fb)
    (s := (exec (deoptIf 6 20 5) i (exec (put 0x3055293#32) i S1).2).2)
    (by simp) g6.r0 g6.r2 hS $$ Hc [HG HXX]
  · unfold jcW; iframe HG
    obtain ⟨b1, b2, b3⟩ := deoptIf_keep 6 20 5 i (exec (put 0x3055293#32) i S1).2
    iapply jcX_of (s := s0) (by rw [b1]; simp [exec_put, a4, k1]) (by rw [b2]; simp [exec_put, a5, k2])
      (by rw [b3]; simp [exec_put, a6, k3])
    iexact HXX
  iintro %y' %hy' HW
  iapply K $$ %y' %(JcP.mk15 g6 (by rw [q6]; simp) hy') HW

omit G in
theorem genUnop_keep (pc op : Nat) (d : Int) (i : JIn) (s : JS) (hw : FixW s) (hg : s.guards = []) :
    (exec (genUnop pc op d) i s).2.pcMap = s.pcMap ∧ (exec (genUnop pc op d) i s).2.deoptExit = s.deoptExit ∧
      (exec (genUnop pc op d) i s).2.epilogue = s.epilogue := by
  have h0 : Pre (snap s s.pcMap.length) s := ⟨pfx_snap s _ hw, by simp [snap], by simp [snap, hg], by simp [hg]⟩
  obtain ⟨⟨-, hP, hL, hD, hE, -⟩, -⟩ := triple_exec (genUnop_spec pc op d _) i s h0
  simp only [snap, List.take_length] at hP hL hD hE
  exact ⟨(hP.eq_of_length hL.symm).symm, hD, hE⟩

omit G in
theorem ls_eq (k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 20) :
    (exec (loadStack 10 (k : Int)) i s).2 = { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  rw [loadStack_exec, exec_LDX (by decide : 10 < 32) (by decide : S1 < 32) _ (by omega) (by omega)]; rfl

theorem fnRo_ptrs {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 32#64) .discard rwPerm 8 fi.codeP ∗ ptsN (fp + 80#64) .discard rwPerm 8 fi.fbP := by
  unfold fnRo
  iintro ⟨-, -, -, -, H1, -, -, -, -, -, H2, -⟩
  iframe H1 H2

omit G in
theorem bv8 {a b : Nat} (ha : a < 8) (hb : b < 8) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  · rintro rfl; rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- The unop case (`40006e68`): the strategy dispatch. -/
theorem jc_unop {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (h : JcA x y S fp fi.codeP pc op (k + 1)) (hfc : i.fc = fi.fc) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hpfb : pc < fb.length) (hop : fi.fc.byte pc = op)
    (h27o : 27 ≤ op) (h32 : op ≤ 32) (hfz : fbAt i pc ≠ 0)
    (hk : k < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20)
    (hl : s.buf.length + 58 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op ((k + 1 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x13e8#64, y, f⟩) {{ Φ }} := by
  rw [exec_UNOP h27o h32 hfz]
  have hs : opSize op = 1 := by
    unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  have hd : (((k + 1 : Nat) : Int)) = (k : Int) + 1 := by push_cast; rfl
  have hn' : i.fc.nlocals + k < 2 ^ 20 := by rw [hfc]; omega
  have hn59 : i.fc.nlocals + k + 1 < 2 ^ 59 := by rw [hfc]; omega
  obtain ⟨kp1, kp2, kp3⟩ := genUnop_keep pc op ((k + 1 : Nat) : Int) i s hw hg
  iintro #Hc #HR #HI #HΦ #Hfn HW K
  ihave ⟨#Hcp, #Hfbp⟩ := fnRo_ptrs $$ Hfn
  ihave #Hcode := fnRo_code $$ Hfn
  ihave ⟨#Hb0, -⟩ := bytesQ_read _ pc fi.codeP (by unfold Sep.FnCode.len at hpcl; omega) $$ Hcode
  unfold jcW gbW jCore jcX
  icases HW with ⟨⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, HG, HT⟩, HX, HFP⟩, ⟨H12, ⟨%w, Hsp⟩, HPM, HDE, HFB⟩⟩
  ihave ⟨Hf0, Hfc⟩ := bytesQ_read fb pc fi.fbP hpfb $$ HFB
  sl_step Hc with HFP
  all_goals try (rw [h.r2]; rfl)
  sl_step Hc
  sl_regs y0 hy0
  have e28 : y0 28 = BitVec.ofNat 64 op := by subst hy0; simp [updX, h.r28]
  sl_step Hc with Hsp
  all_goals try (subst hy0; simp [updX, h.r2]; done)
  sl_step Hc with Hfbp
  all_goals try (subst hy0; simp [updX]; done)
  sl_step Hc with Hcp
  all_goals try (subst hy0; simp [updX]; done)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have e10 : y1 10 = fi.codeP := by subst hy1; simp [updX]
  have e11 : y1 11 = fi.fbP := by subst hy1; simp [updX]
  have e12 : y1 12 = BitVec.ofNat 64 pc := by subst hy1 hy0; simp [updX, h.r25]
  have SS := strategy_spec (x := y1) (f := f) (Φ := Φ) (dq1 := .discard) (dq2 := .own 1)
    (o := fi.fc.code.getD pc 0) (b := fb.getD pc 0) (i := i)
    (by subst hy1 hy0; simp [updX, h.r0]) e12 (by rw [hfc]; rfl) (by unfold fbAt; rw [hfb])
  rw [e10, e11] at SS
  iapply SS $$ Hc Hb0 Hf0
  iintro - Hf0 %y2 %⟨hc2, hst⟩
  ihave HFB := Hfc $$ Hf0
  have ra : y1 1 &&& 18446744073709551614#64 = &jit_compile+0x1408#64 := by subst hy1; simp [updX]
  rw [ra]
  have g2 : JcB x y2 S fp pc := by
    have g1 : JcB x y1 S fp pc := by subst hy1 hy0; jcb; exact h.toJcB
    exact g1.clob hc2
  have q2 : ∀ r ∈ [18, 23, 27, 24], y2 r = (if r = 18 then BitVec.ofNat 64 (pc + opSize op)
      else if r = 24 then BitVec.ofNat 64 op else BitVec.ofNat 64 k) := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rw [hc2 _ (by decide)] <;> subst hy1 hy0 <;> simp [updX, h.r18, h.r24]
    all_goals (simp [h.r23]; exact addiw_m1 (by omega))
  have hsl := strategy_lt i pc
  sl_step Hc
  sl_step Hc with Hsp
  all_goals try (rw [g2.r2]; done)
  sl_step Hc
  sl_cases c
  · -- S_INT
    have h1 : strategy i pc = S_INT := by
      apply (bv8 hsl (by decide)).1; rw [← hst]; simp [g2.r0] at c; exact c
    rw [exec_genUnopI h1 hd hn59, ← ls_eq k i s hn', show Op.NOT = 28 from rfl]
    sl_regs y3 hy3
    have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
    have r3 : ∀ r ∈ [18, 23, 27, 24], y3 r = y2 r := by
      intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (subst hy3; simp [updX])
    iapply jc_ui_top (s0 := s) (k := k) (op := op) g3 (by rw [r3 18 (by simp), q2 18 (by simp)]; simp)
      (by rw [r3 23 (by simp), q2 23 (by simp)]; simp) (by rw [r3 27 (by simp), q2 27 (by simp)]; simp)
      (by rw [r3 24 (by simp), q2 24 (by simp)]; simp) hfc h27o h32 hk (by omega) (by omega) hS hpm hfp
      rfl rfl rfl
      $$ Hc HR HI HΦ Hfn [Hs Hos HS He HA HJ HF HG HT HX HFP] [H12 Hsp HPM HDE HFB] K
    · unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
    · unfold jcXw; rw [← e28]; iframe H12 Hsp HPM HDE HFB
  have n1 : strategy i pc ≠ S_INT := by
    intro h1; apply c; rw [hst, h1, g2.r0]; rfl
  sl_step Hc
  sl_step Hc
  sl_cases c
  rotate_left
  · have n3 : strategy i pc ≠ S_BOOL := by
      intro h1; apply c; rw [hst, h1, g2.r0]; rfl
    sl_step Hc
    sl_step Hc
    sl_cases c2
    · have n2 : strategy i pc ≠ S_DOUBLE := by
        intro h1; apply c2; rw [hst, h1, g2.r0]; rfl
      rw [exec_unG n1 n3 n2 hd]
      sl_regs y3 hy3
      have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
      have r3 : ∀ r ∈ [18, 23, 27, 24], y3 r = y2 r := by
        intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> (subst hy3; simp [updX])
      have r28 : y3 28 = BitVec.ofNat 64 op := by subst hy3; simp [updX, e28]
      iapply jc_un_gen (k := k) (op := op) g3 (by rw [r3 18 (by simp), q2 18 (by simp), hs]; simp)
        (by rw [r3 23 (by simp), q2 23 (by simp)]; simp) (by rw [r3 27 (by simp), q2 27 (by simp)]; simp)
        (by rw [r3 24 (by simp), q2 24 (by simp)]; simp) r28 hfc h27o h32 hk hn (by omega) hS hpm hfp
        (by simp only [exec_put]; rw [(ls_keep 11 k (by decide) i _ hn').1, exec_LI (by decide) _ (by omega) (by omega)])
        (by simp only [exec_put]; rw [(ls_keep 11 k (by decide) i _ hn').2.1, exec_LI (by decide) _ (by omega) (by omega)])
        (by simp only [exec_put]; rw [(ls_keep 11 k (by decide) i _ hn').2.2, exec_LI (by decide) _ (by omega) (by omega)])
        $$ Hc HR HΦ Hfn [Hs Hos HS He HA HJ HF HG HT HX HFP H12 Hsp HPM HDE HFB] K
      unfold jcW gbW jCore jcX
      iframe Hs Hos HS He HA HJ HF HG HT HX HFP H12 HPM HDE HFB
      iexists (y0 28); iexact Hsp
    have h1 : strategy i pc = S_DOUBLE := by
      apply (bv8 hsl (by decide)).1; rw [← hst, show S_DOUBLE = 2 from rfl]; rw [g2.r0] at c2; simpa using c2
    sl_step Hc
    sl_step Hc
    have h28v : y0 28 = BitVec.ofNat 64 op := e28
    sl_cases c3
    rotate_left
    · have hT : op = Op.TONUM := by
        simp only [Decidable.not_not] at c3; rw [h28v, g2.r0] at c3; have := congrArg BitVec.toNat c3
        simp only [BitVec.toNat_ofNat] at this; show op = 30; simp at this; omega
      have eK : (if s.stype.getD k 0 = AT_INT ∨ s.stype.getD k 0 = AT_DOUBLE then ((), s)
          else exec dNC i { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) }).2 =
          if s.stype.getD k 0 = AT_INT ∨ s.stype.getD k 0 = AT_DOUBLE then s
          else (exec dNC i (exec (loadStack 10 (k : Int)) i s).2).2 := by
        rw [ls_eq k i s hn']; split <;> rfl
      rw [exec_genUnopDN h1 hT hd hn59, eK]
      sl_regs y3 hy3
      have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
      iapply jc_utn (s0 := s) (k := k) (op := op) g3
        (by rw [show y3 18 = y2 18 by subst hy3; simp [updX], q2 18 (by simp)]; simp)
        (by rw [show y3 27 = y2 27 by subst hy3; simp [updX], q2 27 (by simp)]; simp)
        (by subst hy3; simp [updX, g2.r0]) hfc hk (by omega) (by omega) hS hpm hfp hg rfl rfl rfl
        $$ Hc HR HΦ Hfn [Hs Hos HS He HA HJ HF HG HT HX HFP] [H12 Hsp HPM HDE HFB] K
      · unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
      · unfold jcX; iframe H12 HPM HDE HFB; iexists (y0 28); iexact Hsp
    have hT : op ≠ Op.TONUM := by
      intro e; apply c3; rw [h28v, g2.r0, e]; rfl
    rw [exec_genUnopDA h1 hT hd]
    sl_regs y3 hy3
    have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
    have r3 : ∀ r ∈ [18, 23, 27], y3 r = y2 r := by
      intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (subst hy3; simp [updX])
    iapply jc_ud (s0 := s) (k := k) (op := op) g3 (by rw [r3 18 (by simp), q2 18 (by simp)]; simp)
      (by rw [r3 23 (by simp), q2 23 (by simp)]; simp) (by rw [r3 27 (by simp), q2 27 (by simp)]; simp)
      (by subst hy3; simp [updX, e28]) (by omega) hfc hk (by omega) (by omega) hS hpm hfp rfl rfl rfl
      $$ Hc HR HΦ Hfn [Hs Hos HS He HA HJ HF HG HT HX HFP] [H12 Hsp HPM HDE HFB] K
    · unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
    · unfold jcXw; rw [← e28]; iframe H12 Hsp HPM HDE HFB
  have h1 : strategy i pc = S_BOOL := by
    apply (bv8 hsl (by decide)).1; rw [← hst, show S_BOOL = 3 from rfl]; rw [g2.r0] at c; simpa using c
  rw [exec_genUnopB h1 hd hn59, ← ls_eq k i s hn']
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have r3 : ∀ r ∈ [18, 27, 10], y3 r = y2 r := by
    intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> (subst hy3; simp [updX])
  iapply jc_ub (s0 := s) (k := k) (op := op) g3 (by rw [r3 18 (by simp), q2 18 (by simp)]; simp)
    (by rw [r3 27 (by simp), q2 27 (by simp)]; simp) (by rw [r3 10 (by simp), hst, h1]; rfl)
    hfc hk (by omega) (by omega) hS hpm hfp rfl rfl rfl
    $$ Hc HR HΦ Hfn [Hs Hos HS He HA HJ HF HG HT HX HFP] [H12 Hsp HPM HDE HFB] K
  · unfold gbW jCore; iframe Hs Hos HS He HA HJ HF HG HT HX HFP
  · unfold jcX; iframe H12 HPM HDE HFB; iexists (y0 28); iexact Hsp

end
