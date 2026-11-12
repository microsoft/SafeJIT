import JuicySteak.Jit.BinopDbl

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The generic path of `genBinop` after the helper call. -/
def genTail (op : Nat) (branch : Option (Nat × Nat)) (ka : Int) : JM Unit := do
  let jumpWhen := branch.map (·.1) = some Sep.Op.JMP_IF_TRUE
  match branch with
  | some (_, target) => jumpToPcUnless (if jumpWhen then BEQ else BNE) A0 S3 target
  | none => storeStack A0 ka (if isCompare op then AT_BOOL else AT_UNKNOWN)

theorem gen_none (op k : Nat) (i : JIn) (s : JS) :
    (exec (genTail op none k) i s).2 =
      (exec (storeStack 10 (k : Int) (if 19 ≤ op ∧ op ≤ 26 then 3 else 0)) i s).2 := by
  simp [genTail, isCompare, Op.LT, Sep.Op.SNE, AT_BOOL, AT_UNKNOWN, A0]

theorem gen_some (op k b tgt : Nat) (i : JIn) (s : JS) :
    (exec (genTail op (some (b, tgt)) k) i s).2 =
      (exec (jumpToPc tgt) i (exec (put (encB 8 19 10 (if (b : Int) = 35 then 0 else 1))) i s).2).2 := by
  rw [genTail]; simp only [exec_jtpU]
  by_cases h : b = 35
  · subst h; simp [Sep.Op.JMP_IF_TRUE, BEQ, S3, A0]
  · have h' : ¬ (b : Int) = 35 := by omega
    simp [Sep.Op.JMP_IF_TRUE, BNE, S3, A0, h, h']

theorem addiw19 {op : Nat} (hop : op < 256) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op + 18446744073709551597#64)) ≤ 7#64 ↔
      19 ≤ op ∧ op ≤ 26 := by
  have hv : BitVec.ofNat 64 op < 256#64 := by apply BitVec.lt_def.2; simp; omega
  have e : BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op + 18446744073709551597#64)) ≤ 7#64 ↔
      19#64 ≤ BitVec.ofNat 64 op ∧ BitVec.ofNat 64 op ≤ 26#64 := by
    generalize BitVec.ofNat 64 op = v at hv ⊢; bv_decide
  rw [e]; simp only [BitVec.le_def]; simp; omega

variable [G : JuicyGS]

set_option maxHeartbeats 8000000 in
/-- `40005f58`: after the helper call, branch on the result or store it. -/
theorem gb_gtail {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt op : Nat} {br : Option (Nat × Nat)}
    (h : GbR x y k bop tgt) (h19 : y 19 = BitVec.ofNat 64 op) (hop : op < 256)
    (hb : BrRel br bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 7 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (genTail op br k) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0xd0#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  sl_step Hc
  sl_step Hc
  sl_cases c1
  · have hb' : ¬ bop = -1 := by intro e; apply c1; rw [h.r20, h.r0, e]; decide
    rcases hb with ⟨_, e⟩ | ⟨b, rfl, rfl, hb⟩
    · exact absurd e hb'
    rw [gen_some]
    iterate 5 sl_step Hc
    sl_regs y1 hy1
    have g1 : GbR x y1 k b tgt := by subst hy1; gbr; exact h
    iapply gb_br (f := f) (w := encB 8 19 10 (if (b : Int) = 35 then 0 else 1)) g1 (by
        subst hy1; simp only [updX]; simp [h.r24, h.r0]
        by_cases e : (b : Int) = 35
        · rw [if_pos e, e]; decide
        · rw [if_neg e]
          have : BitVec.ofInt 64 ((b : Int) - 35) ≠ 0#64 := fun q => e ((ofInt_bop35 (Or.inr ⟨by omega, by omega⟩)).1 q)
          have : 0#64 < BitVec.ofInt 64 ((b : Int) - 35) := by bv_omega
          rw [if_pos this]; decide)
      hsp hpm hj ht (by omega) hF $$ Hc HR HΦ HW Fr K
  · have hb' : bop = -1 := by rw [h.r20, h.r0] at c1; exact (bop_bv (by rcases hb with ⟨_, e⟩ | ⟨b, _, e, hb⟩ <;> omega)).1 (by simpa using c1)
    rcases hb with ⟨rfl, -⟩ | ⟨b, rfl, e, hb⟩
    · rw [gen_none]
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_step Hc
      sl_cases c2
      · have hc : 19 ≤ op ∧ op ≤ 26 := by simp only [updX, h19, h.r0] at c2; exact (addiw19 hop).1 (by bv_omega)
        sl_step Hc
        sl_step Hc
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
        rw [if_pos hc]
        iapply gb_st0 (f := f) (t := 3) g1 (by subst hy1; simp [updX, h.r0]) (by omega) hsp hpm hj hfp hk hn hl
          $$ Hc HR HΦ Hnl [HW] Fr K
        rw [g1.r2]; iexact HW
      · have hc : ¬ (19 ≤ op ∧ op ≤ 26) := by
          simp only [updX, h19, h.r0] at c2; exact fun q => by have := (addiw19 hop).2 q; bv_omega
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
        rw [if_neg hc]
        iapply gb_st0 (f := f) (t := 0) g1 (by subst hy1; simp [updX, h.r0]) (by omega) hsp hpm hj hfp hk hn hl
          $$ Hc HR HΦ Hnl [HW] Fr K
        rw [g1.r2]; iexact HW
    · omega

omit G in
theorem li_facts (rd op : Nat) (hop : op < 2048) (i : JIn) (s : JS) :
    (exec (LI rd (op : Int)) i s).2.stype = s.stype ∧ (exec (LI rd (op : Int)) i s).2.fix = s.fix ∧
    (exec (LI rd (op : Int)) i s).2.buf.length ≤ s.buf.length + 1 := by
  have e : -2048 ≤ (op : Int) ∧ (op : Int) < 2048 := by omega
  rw [LI, if_pos e]; simp [ADDI, exec_put]

/-- The state after the generic path's argument setup and helper call. -/
def genS (op k : Nat) (i : JIn) (s : JS) : JS :=
  (exec (put 0x280e7#32) i (exec (put 0xb3283#32) i (exec (loadStack 12 ((k + 1 : Nat) : Int)) i
    (exec (loadStack 11 (k : Int)) i (exec (LI 10 (op : Int)) i s).2).2).2).2).2

set_option maxHeartbeats 8000000 in
/-- `40005f08`: the generic path: `LI a0, op`, load both operands, call the helper, then the tail. -/
theorem gb_gen {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt op : Nat} {br : Option (Nat × Nat)}
    (h : GbR x y k bop tgt) (h19 : y 19 = BitVec.ofNat 64 op) (hop : op < 256)
    (hb : BrRel br bop tgt)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k + 1 < s.stype.length) (hn : i.fc.nlocals + k + 1 < 2 ^ 20)
    (hnl : i.fc.nlocals ≤ 65535) (hl : s.buf.length + 40 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (genTail op br k) i (genS op k i s)).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x80#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl HW Fr K
  obtain ⟨a1, a2, a3⟩ := li_facts 10 op (by omega) i s
  generalize hS1 : (exec (LI 10 (op : Int)) i s).2 = S1 at a1 a2 a3
  obtain ⟨b1, b2, b3⟩ := ls_facts 11 k (by decide) i S1 (by omega) hnl
  generalize hS2 : (exec (loadStack 11 (k : Int)) i S1).2 = S2 at b1 b2 b3
  obtain ⟨c1, c2, c3⟩ := ls_facts 12 (k + 1) (by decide) i S2 (by omega) hnl
  generalize hS3 : (exec (loadStack 12 ((k + 1 : Nat) : Int)) i S2).2 = S3 at c1 c2 c3
  have eS : genS op k i s = (exec (put 0x280e7#32) i (exec (put 0xb3283#32) i S3).2).2 := by
    rw [← hS3, ← hS2, ← hS1]; rfl
  rw [eS]
  iterate 4 sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift (Q := S1) (P := &gen_binop+0x90#64) g1 $$ [] HW
  · iintro HW K
    rw [← hS1]
    iapply w_li (i := i) (s := s) (j := x 10) (rd := 10) (v := op) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm
      hj (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX, h.r0]; try rfl)
      (by subst hy1; simp [updX, h19]) (by decide) (by omega) (by subst hy1; simp [updX]; try rfl) rfl
      (by omega) $$ Hc HR HΦ HW K
  iintro %y2 %g2 %e2 HW
  iterate 4 sl_step Hc
  sl_regs y3 hy3
  have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
  iapply g_lift (Q := S2) (P := &gen_binop+0xa0#64) g3 $$ [] HW
  · iintro HW K
    rw [← hS2]
    iapply w_ldstack (i := i) (s := S1) (j := x 10) (rd := 11) (k := k) g3.r0 g3.r3 (by rw [g3.r2]; bv_omega)
      hpm hj hfp (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX, g2.r0]; try rfl)
      (by subst hy3; simp [updX, g2.r21]) (by decide) (by omega) (by subst hy3; simp [updX]; try rfl) rfl
      (by omega) $$ Hc HR HΦ Hnl HW K
  iintro %y4 %g4 %e4 HW
  iterate 4 sl_step Hc
  sl_regs y5 hy5
  have g5 : GbR x y5 k bop tgt := by subst hy5; gbr; exact g4
  iapply g_lift (Q := S3) (P := &gen_binop+0xb0#64) g5 $$ [] HW
  · iintro HW K
    rw [← hS3]
    iapply w_ldstack (i := i) (s := S2) (j := x 10) (rd := 12) (k := k + 1) g5.r0 g5.r3 (by rw [g5.r2]; bv_omega)
      hpm hj hfp (by subst hy5; simp [updX, g4.r8]) (by subst hy5; simp [updX, g4.r0]; try rfl)
      (by subst hy5; simp [updX, g4.r18]) (by decide) (by omega) (by subst hy5; simp [updX]; try rfl) rfl
      (by omega) $$ Hc HR HΦ Hnl HW K
  iintro %y6 %g6 %e6 HW
  iterate 4 sl_step Hc
  sl_regs y7 hy7
  have g7 : GbR x y7 k bop tgt := by subst hy7; gbr; exact g6
  iapply g_lift (Q := (exec (put 0xb3283#32) i S3).2) (P := &gen_binop+0xc0#64) g7 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := S3) (j := x 10) (w := 0xb3283#32) g7.r0 g7.r3 (by rw [g7.r2]; bv_omega) hpm hj
      (by subst hy7; simp [updX, g6.r8]) (by subst hy7; simp [updX, g6.r0]; try rfl)
      (by subst hy7; simp [updX]; try rfl) rfl (by omega) $$ Hc HR HΦ HW K
  iintro %y8 %g8 %e8 HW
  iterate 4 sl_step Hc
  sl_regs y9 hy9
  have g9 : GbR x y9 k bop tgt := by subst hy9; gbr; exact g8
  iapply g_lift (Q := (exec (put 0x280e7#32) i (exec (put 0xb3283#32) i S3).2).2) (P := &gen_binop+0xd0#64) g9 $$ [] HW
  · iintro HW K
    iapply w_put (i := i) (s := (exec (put 0xb3283#32) i S3).2) (j := x 10) (w := 0x280e7#32) g9.r0 g9.r3
      (by rw [g9.r2]; bv_omega) hpm hj
      (by subst hy9; simp [updX, g8.r8]) (by subst hy9; simp [updX, g8.r0]; try rfl)
      (by subst hy9; simp [updX]; try rfl) rfl (by simp [exec_put]; omega) $$ Hc HR HΦ HW K
  iintro %y10 %g10 %e10 HW
  have keep : y10 19 = y 19 := by
    have n : (19 : Nat) ∉ callerSaved := by decide
    rw [e10 19 n, ← hy9]; simp [updX]
    rw [e8 19 n, ← hy7]; simp [updX]
    rw [e6 19 n, ← hy5]; simp [updX]
    rw [e4 19 n, ← hy3]; simp [updX]
    rw [e2 19 n, ← hy1]; simp [updX]
  iapply gb_gtail (f := f) g10 (by rw [keep]; exact h19) hop hb hsp hpm hj hfp ht
    (by simp [exec_put]; rw [c1, b1, a1]; omega) (by omega) (by simp [exec_put]; omega)
    (by simp [exec_put]; rw [c2, b2, a2]; exact hF) $$ Hc HR HΦ Hnl HW Fr K

omit G in
theorem genBinop_eq (pc op k : Nat) (br : Option (Nat × Nat)) (i : JIn) (s : JS) :
    (exec (genBinop pc op ((k + 2 : Nat) : Int) br) i s).2 =
      if strategy i pc = 1 then (exec (intTail op br k) i (giS k i s)).2
      else if strategy i pc = 2 then (exec (dblTail op br k) i (dblS k i s)).2
      else (exec (genTail op br k) i (genS op k i s)).2 := by
  have e1 : ((k + 2 : Nat) : Int) - 2 = (k : Int) := by omega
  have e2 : ((k + 2 : Nat) : Int) - 1 = ((k + 1 : Nat) : Int) := by omega
  simp only [genBinop, exec_bind, exec_read, e1, e2, S_INT, S_DOUBLE]
  split
  · simp only [giS, intTail, exec_bind]; rfl
  split
  · simp only [dblS, dblTail, exec_bind]; rfl
  · simp only [genS, genTail, callHelper, exec_bind]; rfl

omit G in
theorem strat_dbl {i : JIn} {pc : Nat} (h8 : 8 ≤ i.fc.byte pc) (h26 : i.fc.byte pc ≤ 26)
    (h : strategy i pc = 2) : (8 ≤ i.fc.byte pc ∧ i.fc.byte pc ≤ 11) ∨ (19 ≤ i.fc.byte pc ∧ i.fc.byte pc ≤ 26) := by
  unfold strategy at h
  generalize i.fc.byte pc = op at h8 h26 h
  generalize fbAt i pc = fb at h
  simp only [S_NO_FEEDBACK, S_ARRAY, S_GENERIC, S_BOOL, S_INT, S_DOUBLE, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM,
    Sep.Op.GET_LENGTH, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Op.NOT] at h
  have n1 : ¬ (op = 39 ∨ op = 40 ∨ op = 41) := by omega
  have n2 : ¬ (op = 34 ∨ op = 35 ∨ op = 28) := by omega
  simp only [n1, n2, if_false] at h
  split at h; · omega
  split at h; · omega
  split at h
  · rename_i hd; have := hd.2
    simp [doubleOk, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ,
      Sep.Op.SNE, Sep.Op.NEG, Op.INC, Sep.Op.DEC, Op.TONUM] at this
    omega
  · omega

theorem gb_tbl1 {pm : Perm} : roImg pm ⊢ bytesQ &rodata+0x1c78#64 .discard pm (tblB giTgt 11) :=
  roImg_bytes (pm := pm) 7292 _ giTgt_img (by decide)

theorem gb_tbl2 {pm : Perm} : roImg pm ⊢ bytesQ &rodata+0x1ca4#64 .discard pm (tblB gcTgt 7) :=
  roImg_bytes (pm := pm) 7336 _ gcTgt_img (by decide)

end JuicySteak.Jit
