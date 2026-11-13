import JuicySteak.Jit.ObjOpSet
import JuicySteak.Jit.JcBinop

/-! `gen_obj_op`: the prologue and the dispatch on the opcode. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem exec_genObjOp (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (exec (genObjOp pc d) i s).2 =
      if i.fc.byte pc = 42 then (exec (callHelper H_NEW_OBJECT >>= fun _ => storeStack A0 d AT_UNKNOWN) i s).2
      else if i.fc.byte pc = 43 then (exec (genGetProp pc d) i s).2
      else (exec (genSetProp pc d) i s).2 := by
  simp only [genObjOp, exec_bind, exec_read, Sep.Op.NEW_OBJECT, Sep.Op.GET_PROP]
  by_cases h42 : i.fc.byte pc = 42
  · simp [h42, exec_bind]
  · by_cases h43 : i.fc.byte pc = 43
    · simp [h43]
    · simp [h42, h43]

variable [G : JuicyGS]

set_option maxHeartbeats 16000000 in
/-- `40006910`: `gen_obj_op(j, pc, d)`, called with `sp = x 2`: its 58 slots are the 46 of `gbW`, 2 below them and
its own frame of 10. -/
theorem gen_obj_op_bin {x f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp cp : Addr} {dq : DFrac} {pc d : Nat}
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0)
    (hfp : fp.toNat % 8 = 0) (h11 : x 11 = BitVec.ofNat 64 pc) (h12 : x 12 = BitVec.ofNat 64 d)
    (hpcl : pc < i.fc.code.length) (h42 : 42 ≤ i.fc.byte pc) (h44 : i.fc.byte pc ≤ 44)
    (hpc2 : i.fc.byte pc ≠ 42 → pc + 2 < i.fc.code.length)
    (hd1 : i.fc.byte pc = 43 → 1 ≤ d) (hd2 : i.fc.byte pc = 44 → 2 ≤ d)
    (hk : d ≤ s.stype.length) (hk42 : i.fc.byte pc = 42 → d < s.stype.length) (hn : i.fc.nlocals + d < 2 ^ 20) (hl : s.buf.length + 80 < 2 ^ 28)
    (hpc : pc + 2 < 2 ^ 31) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      □ ptsN (fp + 32#64) .discard rwPerm 8 cp -∗ □ ptsN (fp + 120#64) .discard rwPerm 8 i.ics -∗
      □ bytesQ cp .discard rwPerm i.fc.code -∗
      gbW os (x 10) fp dq (x 2 - 80) s -∗ slots (x 2 - 464) 2 -∗ slots (x 2 - 80) 10 -∗
      gbK x f os fp dq (exec (genObjOp pc (d : Int)) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_obj_op#64, x, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl #Hcp #Hics #Hcode HW H2 Hm K
  rw [exec_genObjOp]
  ihave ⟨#Hb0, -⟩ := bytesQ_read _ pc cp hpcl $$ Hcode
  have hb8 : i.fc.code.getD pc 0 = BitVec.ofNat 8 (i.fc.byte pc) := by unfold FnCode.byte; simp
  ihave ⟨⟨%w0, F0⟩, Hm⟩ := slots_succ.1 $$ Hm
  ihave ⟨⟨%w1, F1⟩, Hm⟩ := slots_succ.1 $$ Hm
  ihave ⟨⟨%w2, F2⟩, Hm⟩ := slots_succ.1 $$ Hm
  ihave ⟨⟨%w3, F3⟩, Hm⟩ := slots_succ.1 $$ Hm
  ihave ⟨⟨%w4, F4⟩, Hm⟩ := slots_succ.1 $$ Hm
  ihave ⟨⟨%w5, F5⟩, Hm⟩ := slots_succ.1 $$ Hm
  ihave ⟨⟨%w6, F6⟩, Hm⟩ := slots_succ.1 $$ Hm
  ihave ⟨⟨%w7, F7⟩, Hm⟩ := slots_succ.1 $$ Hm
  ihave ⟨⟨%w8, F8⟩, Hm⟩ := slots_succ.1 $$ Hm
  ihave ⟨⟨%w9, F9⟩, -⟩ := slots_succ.1 $$ Hm
  ihave F1 := ptsN_mv (b := x 2 - 72) (by bv_omega) $$ F1
  ihave F2 := ptsN_mv (b := x 2 - 64) (by bv_omega) $$ F2
  ihave F3 := ptsN_mv (b := x 2 - 56) (by bv_omega) $$ F3
  ihave F4 := ptsN_mv (b := x 2 - 48) (by bv_omega) $$ F4
  ihave F5 := ptsN_mv (b := x 2 - 40) (by bv_omega) $$ F5
  ihave F6 := ptsN_mv (b := x 2 - 32) (by bv_omega) $$ F6
  ihave F7 := ptsN_mv (b := x 2 - 24) (by bv_omega) $$ F7
  ihave F8 := ptsN_mv (b := x 2 - 16) (by bv_omega) $$ F8
  ihave F9 := ptsN_mv (b := x 2 - 8) (by bv_omega) $$ F9
  ihave ⟨Hfn, HWc⟩ := gbW_fn $$ HW
  sl_step Hc with Hfn
  sl_step Hc
  sl_step Hc with F8
  all_goals try bv_omega
  sl_step Hc with Hcp
  sl_step Hc with F5
  all_goals try bv_omega
  sl_step Hc with F9
  all_goals try bv_omega
  sl_step Hc
  sl_step Hc with Hb0
  all_goals try (rw [h11]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  ispecialize HWc $$ Hfn
  sl_regs y1 hy1
  rw [hb8]
  have hop8 : i.fc.byte pc < 256 := by unfold FnCode.byte; exact BitVec.isLt _
  by_cases e42 : i.fc.byte pc = 42
  · rw [if_pos e42, e42, if_pos (by decide)]
    have g : OoR x y1 [(19, BitVec.ofNat 64 d), (9, x 9), (18, x 18), (20, x 20), (21, x 21), (22, x 22)] := by
      subst hy1
      refine ⟨by simp [updX, hx0], by simp [updX, hgp], by simp [updX]; bv_omega, by simp [updX], ?_, ?_⟩
      · intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [updX, h12]
      · intro j h1 h2
        have a1 : j ≠ 2 ∧ j ≠ 8 ∧ j ≠ 19 := by simp [ooSaved] at h2; omega
        have a2 : j ≠ 14 ∧ j ≠ 15 := by
          refine ⟨?_, ?_⟩ <;> (rintro rfl; exact h1 (by decide))
        simp [updX, a1.1, a1.2.1, a1.2.2, a2.1, a2.2]
    iapply oo_new (d := d) g (by subst hy1; simp [updX]) hsp hpm hj hfp (hk42 e42) hn (by omega)
      $$ Hc HR HΦ Hnl HWc H2 [F0 F1 F2 F3 F4] F5 [F6 F7] F8 F9 K
    · iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
      iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
      iapply slots_succ.2; isplitl [F2]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F2
      iapply slots_succ.2; isplitl [F3]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F3
      iapply slots_succ.2; isplitl [F4]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F4
      simp only [slots]; iempintro
    · iapply slots_succ.2; isplitl [F6]; · iexists _; iexact F6
      iapply slots_succ.2; isplitl [F7]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F7
      simp only [slots]; iempintro
  rw [if_neg (show ¬BitVec.setWidth 64 (BitVec.ofNat 8 (i.fc.byte pc)) = 42#64 by
    intro h; apply e42; have := congrArg BitVec.toNat h; simp at this; omega), if_neg e42]
  sl_step Hc with F7
  all_goals try (subst hy1; simp [updX]; bv_omega)
  sl_step Hc with F4
  all_goals try (subst hy1; simp [updX]; bv_omega)
  sl_step Hc with F2
  all_goals try (subst hy1; simp [updX]; bv_omega)
  sl_step Hc with F3
  all_goals try (subst hy1; simp [updX]; bv_omega)
  iterate 5 sl_step Hc
  sl_regs y2 hy2
  have e9 : y1 9 = x 9 := by subst hy1; simp [updX]
  have e20 : y1 20 = x 20 := by subst hy1; simp [updX]
  have e21 : y1 21 = x 21 := by subst hy1; simp [updX]
  have e22 : y1 22 = x 22 := by subst hy1; simp [updX]
  have e15 : y1 15 = BitVec.setWidth 64 (BitVec.ofNat 8 (i.fc.byte pc)) := by
    have hb8' := hb8; simp at hb8'; subst hy1; simp [updX, hb8']
  have e0 : y1 0 = 0 := by subst hy1; simp [updX, hx0]
  have e11 : y1 11 = BitVec.ofNat 64 pc := by subst hy1; simp [updX, h11]
  have e12 : y1 12 = BitVec.ofNat 64 d := by subst hy1; simp [updX, h12]
  rw [e9, e20, e21, e22, e15, e0]
  rw [e11, e12] at hy2
  have hpc1 : BitVec.ofNat 64 pc + 1#64 = BitVec.ofNat 64 (pc + 1) := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [hpc1] at hy2
  have hb1 := hpc2 e42
  ihave ⟨#Hb1, -⟩ := bytesQ_read _ (pc + 1) cp (by omega) $$ Hcode
  ihave ⟨#Hb2, -⟩ := bytesQ_read _ (pc + 2) cp (by omega) $$ Hcode
  have gb : ∀ j, j ∉ callerSaved → j ∉ ooSaved → y1 j = x j := by
    intro j h1 h2; subst hy1
    have a1 : j ≠ 2 ∧ j ≠ 8 ∧ j ≠ 19 := by simp [ooSaved] at h2; omega
    have a2 : j ≠ 14 ∧ j ≠ 15 := by
      refine ⟨?_, ?_⟩ <;> (rintro rfl; exact h1 (by decide))
    simp [updX, a1.1, a1.2.1, a1.2.2, a2.1, a2.2]
  have g1 : OoR x y1 [(18, x 18)] := by
    subst hy1
    refine ⟨by simp [updX, hx0], by simp [updX, hgp], by simp [updX]; bv_omega, by simp [updX], ?_, ?_⟩
    · intro p hp; simp at hp; subst hp; simp [updX]
    · intro j h1 h2; exact gb j h1 h2
  by_cases e43 : i.fc.byte pc = 43
  · rw [if_pos (show BitVec.setWidth 64 (BitVec.ofNat 8 (i.fc.byte pc)) = 0 + 43#64 by rw [e43]; decide), if_pos e43]
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by have := hd1 e43; omega⟩
    rw [addiw_sub (k + 1) 1 (by omega) (by omega) _ rfl, show k + 1 - 1 = k from rfl] at hy2
    have g : OoR x y2 [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 k), (22, BitVec.ofNat 64 k), (18, x 18)] := by
      subst hy2; oor g1
    ihave #Hcp := Hcp
    iapply oo_get (k := k) (cp := cp) (s := s) (os := os) (dq := dq) (f := f) g (by subst hy2; subst hy1; simp [updX]) hsp hpm hj hfp (by omega) (by omega) (by omega) hpc
      $$ Hc HR HΦ Hnl Hcp Hics Hb1 Hb2 HWc H2 [F0 F1] F2 F3 F4 F5 [F6] F7 F8 F9 K
    · iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
      iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
      simp only [slots]; iempintro
    · iapply slots_succ.2; isplitl [F6]; · iexists _; iexact F6
      simp only [slots]; iempintro
  · rw [if_neg (show ¬BitVec.setWidth 64 (BitVec.ofNat 8 (i.fc.byte pc)) = 0 + 43#64 by
      intro h; apply e43; have := congrArg BitVec.toNat h; simp at this; omega), if_neg e43]
    have e44 : i.fc.byte pc = 44 := by omega
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by have := hd2 e44; omega⟩
    rw [addiw_sub (k + 2) 1 (by omega) (by omega) _ rfl, show k + 2 - 1 = k + 1 from rfl] at hy2
    have g : OoR x y2 [(9, BitVec.ofNat 64 (pc + 1)), (20, BitVec.ofNat 64 (k + 1)), (22, BitVec.ofNat 64 (k + 1)),
        (18, x 18)] := by
      subst hy2; oor g1
    ihave #Hcp := Hcp
    iapply oo_set (k := k) (cp := cp) (s := s) (os := os) (dq := dq) (f := f) g (by subst hy2; subst hy1; simp [updX]) (by subst hy2; rw [← e12]; simp [updX]) hsp hpm hj
      hfp (by omega) (by omega) (by omega) hpc
      $$ Hc HR HΦ Hnl Hcp Hics Hb1 Hb2 HWc H2 [F0 F1] F2 F3 F4 F5 [F6] F7 F8 F9 K
    · iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
      iapply slots_succ.2; isplitl [F1]; · iexists _; iapply ptsN_mv (by bv_omega) $$ F1
      simp only [slots]; iempintro
    · iapply slots_succ.2; isplitl [F6]; · iexists _; iexact F6
      simp only [slots]; iempintro

end JuicySteak.Jit
