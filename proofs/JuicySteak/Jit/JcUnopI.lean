import JuicySteak.Jit.JcUnop

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The S_INT unop jump table at `4000fd50`, indexed by `op - 27`. -/
def unTgt (k : Nat) : BitVec 32 :=
  [0x40007dd4, 0x40007d84, 0x40007d14, 0x40007c84, 0x40007d28, 0x40007d28].getD k 0

theorem unTgt_img : (postText.drop 7388).take (tblB unTgt 6).length = tblB unTgt 6 := by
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
      WP (AExpr.run ⟨0x40007c34#64, y, f⟩) {{ Φ }} := by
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
  ihave HT := roImg_bytes (pm := pm) 7388 _ unTgt_img (by decide) $$ HI
  ihave ⟨Ht, -⟩ := tbl_rd _ 6 t ht (0x4000e074#64 + BitVec.ofNat 64 7388)
    (0x4000fd50#64 + BitVec.ofNat 64 (4 * t)) (by bv_omega) $$ HT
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
  · rw [show BitVec.signExtend 64 (unTgt 0) &&& 18446744073709551614#64 = 0x40007dd4#64 by decide,
      if_neg (by decide)]
    rw [exec_unIA', show A0 = 10 from rfl, hS1, hS2]
    iapply jc_ui_neg g5 (r18.trans h18) r23 r27 r24 hfc rfl hk' hn hl' hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K
  · rw [show BitVec.signExtend 64 (unTgt 1) &&& 18446744073709551614#64 = 0x40007d84#64 by decide,
      if_pos (by decide), exec_unIN', show guardInt A0 (k : Int) = guardInt 10 (k : Int) from rfl, hS1, hS2]
    iapply jc_ui_not g5 (r18.trans h18) r23 r27 r24 hfc hk' hn (by omega) hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K
  · rw [show BitVec.signExtend 64 (unTgt 2) &&& 18446744073709551614#64 = 0x40007d14#64 by decide,
      if_neg (by decide), exec_unIA', show A0 = 10 from rfl, hS1, hS2]
    iapply jc_ui_bnot g5 (r18.trans h18) r23 r27 r24 hfc rfl hk' hn (by omega) hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K
  · rw [show BitVec.signExtend 64 (unTgt 3) &&& 18446744073709551614#64 = 0x40007c84#64 by decide,
      if_neg (by decide), exec_unIA', show A0 = 10 from rfl, hS1, hS2]
    iapply jc_ui_tonum g5 (r18.trans h18) r23 r27 r24 hfc rfl hk' hn (by omega) hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K
  · rw [show BitVec.signExtend 64 (unTgt 4) &&& 18446744073709551614#64 = 0x40007d28#64 by decide,
      if_neg (by decide), exec_unIA', show A0 = 10 from rfl, hS1, hS2]
    iapply jc_ui_incdec g5 (r18.trans h18) r23 r27 r24 hfc (Or.inl rfl) (by subst hy5; simp [updX]) hk' hn (by omega) hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K
  · rw [show BitVec.signExtend 64 (unTgt 5) &&& 18446744073709551614#64 = 0x40007d28#64 by decide,
      if_neg (by decide), exec_unIA', show A0 = 10 from rfl, hS1, hS2]
    iapply jc_ui_incdec g5 (r18.trans h18) r23 r27 r24 hfc (Or.inr rfl) (by subst hy5; simp [updX]) hk' hn (by omega) hS hpm hfp kk1 kk2 kk3 $$ Hc HR HΦ Hfn HG HXX K

end
