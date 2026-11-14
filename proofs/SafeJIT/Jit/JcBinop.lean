import SafeJIT.Jit.JcOps

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- Whether the comparison at `pc` is fused with the conditional jump after it. -/
def fused (i : JIn) (pc op : Nat) : Prop :=
  isCompare op ∧ pc + 1 < i.fc.len ∧ (i.fc.byte (pc + 1) = 34 ∨
    i.fc.byte (pc + 1) = 35) ∧ i.tgts.getD (pc + 1) 0 = 0

instance (i : JIn) (pc op : Nat) : Decidable (fused i pc op) := by unfold fused; infer_instance

/-- `pc_map[k] = -1`. -/
def clrPc (s : JS) (k : Nat) : JS := { s with pcMap := s.pcMap.set k (-1) }

theorem exec_BINOP {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h8 : 8 ≤ op) (h26 : op ≤ 26)
    (hfb : fbAt i pc ≠ 0) :
    exec (genInsn pc op d) i s =
      if fused i pc op then
        (opSize (i.fc.byte (pc + 1)),
          clrPc (exec (genBinop pc op d (some (i.fc.byte (pc + 1), i.fc.u16 (pc + 2)))) i s).2 (pc + 1))
      else (0, (exec (genBinop pc op d none) i s).2) := by
  have hs : opSize op = 1 := by
    unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  simp only [genInsn, exec_bind, exec_read, hs]
  rw [if_neg (by simp [hfb])]
  simp only [Sep.Op.CONST, Sep.Op.POP, Sep.Op.DUP, Sep.Op.DUP2, Sep.Op.GET_LOCAL, Sep.Op.SET_LOCAL,
    Sep.Op.GET_GLOBAL, Sep.Op.SET_GLOBAL, Sep.Op.JMP, Sep.Op.JMP_IF_FALSE, Sep.Op.JMP_IF_TRUE, Sep.Op.CALL,
    Sep.Op.RETURN, Sep.Op.NEW_ARRAY, Sep.Op.GET_ELEM, Sep.Op.SET_ELEM, Sep.Op.GET_LENGTH]
  simp (disch := omega) only [if_neg, show isBinop op = true by simp [isBinop, Sep.Op.ADD, Sep.Op.SNE]; omega,
    if_true]
  by_cases hf : fused i pc op
  · rw [if_pos hf]; unfold fused at hf; rw [if_pos hf]
    simp [exec_bind, exec_map, clrPc]
  · rw [if_neg hf]; unfold fused at hf; rw [if_neg hf]
    simp [exec_map]

theorem genBinop_keep (pc op : Nat) (d : Int) (br : Option (Nat × Nat)) (i : JIn) (s : JS) (hw : FixW s)
    (hg : s.guards = []) :
    (exec (genBinop pc op d br) i s).2.pcMap = s.pcMap ∧ (exec (genBinop pc op d br) i s).2.deoptExit = s.deoptExit ∧
      (exec (genBinop pc op d br) i s).2.epilogue = s.epilogue := by
  have h0 : Pre (snap s s.pcMap.length) s := ⟨pfx_snap s _ hw, by simp [snap], by simp [snap, hg], by simp [hg]⟩
  obtain ⟨⟨-, hP, hL, hD, hE, -⟩, -⟩ := triple_exec (genBinop_spec pc op d br _) i s h0
  simp only [snap, List.take_length] at hP hL hD hE
  exact ⟨(hP.eq_of_length hL.symm).symm, hD, hE⟩

section
variable [G : EngineGS]

set_option maxHeartbeats 8000000 in
/-- A call of `gen_binop` from the main loop of `jit_compile`: its 58 stack slots take the 12 slots
of `jcX` besides the 46 of `gbW`. -/
theorem w_gbin {y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k tgt : Nat} {bop : Int} {br : Option (Nat × Nat)}
    {P : Addr}
    (hy0 : y 0 = 0) (hy3 : y 3 = gpAddr) (hy2 : y 2 = S) (hS : S.toNat % 16 = 0) (hpm : pm.r = true)
    (hfp : fp.toNat % 16 = 0) (h10 : y 10 = S + 32#64) (h11 : y 11 = BitVec.ofNat 64 pc)
    (h12 : y 12 = BitVec.ofNat 64 op) (h13 : y 13 = BitVec.ofNat 64 (k + 2)) (h14 : y 14 = BitVec.ofInt 64 bop)
    (h15 : y 15 = BitVec.ofNat 64 tgt) (hfc : i.fc = fi.fc) (hfb : i.fb = fb) (hpcl : pc < fi.fc.len)
    (hpfb : pc < fb.length) (hop : fi.fc.byte pc = op) (h8 : 8 ≤ op) (h26 : op ≤ 26) (hb : BrRel br bop tgt)
    (ht : tgt < 2 ^ 31) (hk : k + 1 < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20)
    (hl : s.buf.length + 58 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (h1 : y 1 = P) (hP : P &&& 18446744073709551614#64 = P) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      (∀ y', ⌜Clobbers y y' callerSaved⌝ -∗
        jcW os S fp fi.fbP fb (exec (genBinop pc op ((k + 2 : Nat) : Int) br) i s).2 -∗
        WP (AExpr.run ⟨P, y', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&gen_binop#64, y, f⟩) {{ Φ }} := by
  obtain ⟨hk1, hk2, hk3⟩ := genBinop_keep pc op ((k + 2 : Nat) : Int) br i s hw hg
  iintro #Hc #HR #HI #HΦ #Hfn HW K
  unfold fnRo
  icases Hfn with ⟨%hwf, -, #Hnl, -, #Hcp, -, -, -, -, -, #Hfbp, #Hcode, -⟩
  ihave ⟨#Hb, -⟩ := bytesQ_read _ pc fi.codeP (by unfold FnCode.len at hpcl; omega) $$ Hcode
  unfold jcW jcX
  icases HW with ⟨HG, Hx, Hsp, HPM, HDE, Hfb⟩
  ihave ⟨Hf, Hfk⟩ := bytesQ_read _ pc fi.fbP hpfb $$ Hfb
  ihave ⟨Hs, Hos, HS, He, HA, HJ, HF, HG, HT, HX, Hfn, Hs1⟩ := gbW_open 46 (by omega) $$ HG
  ihave Hs := (slots_split (a := S - 464) (b := S - 368) 12 46 (by bv_omega)).2 $$ [Hx Hs]
  · isplitl [Hx]
    · iexact Hx
    · iexact Hs
  have hcb : BitVec.ofNat 8 op = fi.fc.code.getD pc 0 := by
    rw [← hop]; unfold FnCode.byte; simp
  rw [← hcb]
  ihave #HT1 := (gb_tbl1 (pm := pm)) $$ HI
  ihave #HT2 := (gb_tbl2 (pm := pm)) $$ HI
  iapply gen_binop_bin y f os Φ pm i s pc op k tgt bop br fp fi.codeP fi.fbP (.own 1) .discard (.own 1)
    (fb.getD pc 0) hy0 hy3 (by rw [hy2]; exact hS) hpm (by rw [h10]; bv_omega) (by omega) h11 h12 h13 h14 h15
    (by rw [hfc]; exact hop) h8 h26 (by unfold fbAt; rw [hfb]) hb ht hk (by rw [hfc]; exact hn)
    (by rw [hfc]; exact hwf.1.2.2.1) hl hF
    $$ Hc HR HΦ [] [] [] HT1 HT2 Hb Hf [Hfn] [Hs] Hos HS He HA [HJ HF HG HT] [HX]
  · rw [hfc]; iexact Hnl
  · iexact Hcp
  · iexact Hfbp
  · rw [h10]; iexact Hfn
  · rw [hy2]; iexact Hs
  · rw [h10]; unfold jCore; iframe HJ HF HG HT
  · rw [h10]; iexact HX
  iintro Hb' Hf Hfn %y' %hc Hs Hos HS He HA HC HX
  rw [h1, hP]
  iapply K $$ %y' %hc
  rw [hy2, h10]
  ihave ⟨Hx, Hs⟩ := (slots_split (a := S - 464) (b := S - 368) 12 46 (by bv_omega)).1 $$ [Hs]
  · rw [show S - BitVec.ofNat 64 (8 * 58) = S - 464 from by bv_omega]; iexact Hs
  unfold jCore
  icases HC with ⟨HJ, HF, HG, HT⟩
  isplitr [Hx Hsp HPM HDE Hf Hfk]
  · iapply gbW_close 46 (by omega)
    rw [show S - BitVec.ofNat 64 (8 * 46) = S - 368 from by bv_omega]
    iframe Hos HS He HA HJ HF HG HT HX Hfn Hs1
    iexact Hs
  · rw [hk1, hk2, hk3]
    iframe Hx Hsp HPM HDE
    iapply Hfk $$ Hf

set_option maxHeartbeats 8000000 in
/-- A binary operation that is not fused (`40007b60`). -/
theorem jc_bin_nf {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + 1))
    (h24 : y 24 = BitVec.ofNat 64 (k + 2)) (h28 : y 28 = BitVec.ofNat 64 op) (hfc : i.fc = fi.fc) (hfb : i.fb = fb) (hpcl : pc < fi.fc.len)
    (hpfb : pc < fb.length) (hop : fi.fc.byte pc = op) (h8 : 8 ≤ op) (h26 : op ≤ 26)
    (hk : k + 1 < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20)
    (hl : s.buf.length + 58 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (0, (exec (genBinop pc op ((k + 2 : Nat) : Int) none) i s).2) -∗
      WP (AExpr.run ⟨&jit_compile+0x1504#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HI #HΦ #Hfn HW K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  have e18 : y1 18 = y 18 := by subst hy1; simp [updX]
  iapply w_gbin (i := i) (s := s) (S := S) (k := k) (tgt := 0) (bop := -1) (br := none) (P := &jit_compile+0x1520#64)
    g1.r0 g1.r3 g1.r2 hS hpm hfp (by subst hy1; simp [updX, g.r2]) (by subst hy1; simp [updX, g.r25])
    (by subst hy1; simp [updX, h28]) (by subst hy1; simp [updX, h24]) (by subst hy1; simp [updX, g.r0]; try rfl)
    (by subst hy1; simp [updX, g.r0]; try rfl) hfc hfb hpcl hpfb hop h8 h26 (Or.inl ⟨rfl, rfl⟩) (by decide) hk hn hl hF
    hw hg (by subst hy1; simp [updX]) (by decide) $$ Hc HR HI HΦ Hfn HW
  iintro %y2 %hc2 HW
  have g2 := g1.clob hc2
  iapply jc_tail2 (Or.inr (Or.inl rfl)) g2.r0 g2.r2 hS $$ Hc HW
  iintro %y3 %hy3 HW
  have hs : opSize op = 1 := by
    unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  iapply K $$ %y3 %(JcP.mk15 g2 (by rw [hc2 18 (by decide), e18, h18]; simp [hs]) hy3) HW

end

theorem sext_ext_ofNat {n : Nat} (h : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  rw [show BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n by
    apply BitVec.eq_of_toNat_eq; simp, sext_ofNat h]

theorem addiw_sub (n m : Nat) (hm : m ≤ n) (hn : n < 2 ^ 31) (c : BitVec 64) (hc : c = BitVec.ofNat 64 (2 ^ 64 - m)) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n + c)) = BitVec.ofNat 64 (n - m) := by
  subst hc
  rw [show BitVec.ofNat 64 n + BitVec.ofNat 64 (2 ^ 64 - m) = BitVec.ofNat 64 (n - m) by
    apply BitVec.eq_of_toNat_eq; simp; omega]
  exact sext_ext_ofNat (by omega)

section
variable [G : EngineGS]

theorem fnRo_code {fp : Addr} {fi : FnInfo} : fnRo fp fi ⊢ bytesQ fi.codeP .discard rwPerm fi.fc.code := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, -, -, Hc, -⟩
  iexact Hc

theorem fnRo_tgts {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 72#64) .discard rwPerm 8 fi.tgtP ∗ bytesQ fi.tgtP .discard rwPerm fi.tgts := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, -, -, -, -, Hp, -, -, -, -, Ht, -⟩
  iframe Hp Ht

theorem fnRo_len {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ptsN (fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.len) := by
  unfold fnRo
  iintro ⟨-, -, -, -, -, Hp, -⟩
  iexact Hp

theorem fnRo_pure {fp : Addr} {fi : FnInfo} :
    fnRo fp fi ⊢ ⌜fi.fc.CodeWF ∧ fi.tgts.length = fi.fc.len ∧ fi.fc.WalkWF⌝ := by
  unfold fnRo
  iintro ⟨%h, -⟩
  ipureintro; exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩

end

theorem shl2_ofNat' (k : Nat) : BitVec.ofNat 64 k <<< (2#6) = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mul_comm, Nat.mul_mod]

/-- `op_operand_bytes` at `4000fa20`. -/
def jcArgTbl (k : Nat) : BitVec 32 := BitVec.ofNat 32 (opArgBytes k)

theorem jcArgTbl_img : (postText.drop 6864).take (tblB jcArgTbl 45).length = tblB jcArgTbl 45 := by
  decide +kernel

section
variable [G : EngineGS]

set_option maxHeartbeats 16000000 in
/-- A comparison fused with the conditional jump `nop` after it (`40007970`). -/
theorem jc_bin_f {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (g : JcB x y S fp pc) (h18 : y 18 = BitVec.ofNat 64 (pc + 1)) (h27 : y 27 = BitVec.ofNat 64 (pc + 1))
    (h24 : y 24 = BitVec.ofNat 64 (k + 2)) (h28 : y 28 = BitVec.ofNat 64 op)
    (h11 : y 11 = fi.codeP + BitVec.ofNat 64 (pc + 1)) (h14 : y 14 = BitVec.ofNat 64 (fi.fc.byte (pc + 1)))
    (hnop : fi.fc.byte (pc + 1) = 34 ∨ fi.fc.byte (pc + 1) = 35) (hp3 : pc + 3 < fi.fc.len)
    (hfc : i.fc = fi.fc) (hfb : i.fb = fb) (hpfb : pc < fb.length) (hop : fi.fc.byte pc = op)
    (h8 : 8 ≤ op) (h26 : op ≤ 26)
    (hk : k + 1 < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20)
    (hl : s.buf.length + 58 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hpl : pc + 1 < s.pcMap.length)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (opSize (fi.fc.byte (pc + 1)),
        clrPc (exec (genBinop pc op ((k + 2 : Nat) : Int)
          (some (fi.fc.byte (pc + 1), fi.fc.u16 (pc + 2)))) i s).2 (pc + 1)) -∗
      WP (AExpr.run ⟨&jit_compile+0x1198#64, y, f⟩) {{ Φ }} := by
  have hlen : fi.fc.len = fi.fc.code.length := rfl
  have hs : opSize op = 1 := by
    unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  have hns : opSize (fi.fc.byte (pc + 1)) = 3 := by rcases hnop with e | e <;> rw [e] <;> decide
  have hat : jcArgTbl (fi.fc.byte (pc + 1)) = 2#32 := by rcases hnop with e | e <;> rw [e] <;> decide
  have hu := (fi.fc.code.getD (pc + 2) 0).isLt
  have hu' := (fi.fc.code.getD (pc + 3) 0).isLt
  have hnb : fi.fc.byte (pc + 1) < 36 := by omega
  iintro #Hc #HR #HI #HΦ #Hfn HW K
  ihave #Hcode := fnRo_code $$ Hfn
  ihave ⟨#Hb3, -⟩ := bytesQ_read _ (pc + 3) fi.codeP (by omega) $$ Hcode
  ihave ⟨#Hb2, -⟩ := bytesQ_read _ (pc + 2) fi.codeP (by omega) $$ Hcode
  sl_step Hc with Hb3
  all_goals try (rw [h11]; bv_omega)
  sl_step Hc with Hb2
  all_goals try (rw [h11]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact g
  have e18 : y1 18 = y 18 := by subst hy1; simp [updX]
  have e27 : y1 27 = y 27 := by subst hy1; simp [updX]
  have e23 : y1 23 = BitVec.ofNat 64 (fi.fc.byte (pc + 1)) := by
    subst hy1; simp [updX, h14]
    rw [sext_ext_ofNat (by omega)]
  iapply w_gbin (i := i) (s := s) (S := S) (k := k) (tgt := fi.fc.u16 (pc + 2)) (bop := (fi.fc.byte (pc + 1) : Int))
    (br := some (fi.fc.byte (pc + 1), fi.fc.u16 (pc + 2))) (P := &jit_compile+0x11c4#64)
    g1.r0 g1.r3 g1.r2 hS hpm hfp (by subst hy1; simp [updX, g.r2]) (by subst hy1; simp [updX, g.r25])
    (by subst hy1; simp [updX, h28]) (by subst hy1; simp [updX, h24])
    (by subst hy1; simp [updX, h14]; rw [sext_ext_ofNat (by omega)])
    (by subst hy1; simp [updX]; exact u16_bv0 fi.fc (pc + 2)) hfc hfb (by omega) hpfb hop h8 h26
    (Or.inr ⟨_, rfl, rfl, by omega⟩) (by unfold FnCode.u16 FnCode.byte; omega) hk hn hl hF
    hw hg (by subst hy1; simp [updX]) (by decide) $$ Hc HR HI HΦ Hfn HW
  iintro %y2 %hc2 HW
  have g2 := g1.clob hc2
  have hpl' : pc + 1 < (exec (genBinop pc op ((k + 2 : Nat) : Int)
      (some (fi.fc.byte (pc + 1), fi.fc.u16 (pc + 2)))) i s).2.pcMap.length := by
    rw [(genBinop_keep _ _ _ _ i s hw hg).1]; exact hpl
  generalize (exec (genBinop pc op ((k + 2 : Nat) : Int)
      (some (fi.fc.byte (pc + 1), fi.fc.u16 (pc + 2)))) i s).2 = s' at hpl' ⊢
  ihave HT := roImg_bytes (pm := pm) 6864 _ jcArgTbl_img (by decide) $$ HI
  ihave ⟨Ht, -⟩ := tbl_rd _ 45 (fi.fc.byte (pc + 1)) (by omega) (&_etext#64 + BitVec.ofNat 64 6864)
    (&op_operand_bytes#64 + BitVec.ofNat 64 (4 * fi.fc.byte (pc + 1))) (by bv_omega) $$ HT
  rw [hat]
  unfold jcW jcX gbW jCore jGuards jPcMap
  ihave %hpure := fnRo_pure $$ Hfn
  icases HW with ⟨⟨Hs, Hos, HS, He, HA, ⟨HJ, HF, ⟨%vs, %hgv, Hg, Hn, Hty⟩, HT⟩, HX, Hfp⟩, Hx, Hsp,
    ⟨%p, Hpp, Hm⟩, HDE, Hfb⟩
  ihave Hn := ptsN_mv (b := S + 344) (by bv_omega) $$ Hn
  ihave Hpp := ptsN_mv (b := S + 56) (by bv_omega) $$ Hpp
  ihave ⟨%hp4, Hw, Hmk⟩ := mb32_rw p _ (pc + 1) hpl' $$ Hm
  have e23 : y2 23 = BitVec.ofNat 64 (fi.fc.byte (pc + 1)) := by rw [hc2 23 (by decide)]; exact e23
  sl_step Hc
  have f18 : y2 18 = BitVec.ofNat 64 (pc + 1) := by rw [hc2 18 (by decide), e18, h18]
  have f27 : y2 27 = BitVec.ofNat 64 (pc + 1) := by rw [hc2 27 (by decide), e27, h27]
  sl_step Hc
  sl_step Hc with Ht
  case haa => rw [g2.r20, e23, shl2_ofNat']
  sl_step Hc with Hpp
  all_goals try (rw [g2.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with Hw
  case haa => rw [f18, shl2_ofNat']
  sl_step Hc with Hn
  all_goals try (rw [g2.r2]; bv_omega)
  sl_step Hc
  sl_step Hc
  have e : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, c → (if c then a else b) = a := fun _ _ _ _ h => if_pos h
  have e' : ∀ c : Prop, [Decidable c] → ∀ a b : Addr, ¬c → (if c then a else b) = b := fun _ _ _ _ h => if_neg h
  have hg64 := hgv.1
  sl_step Hc
  have hlen' := hpure.1.2.1
  sl_cases c
  · sl_step Hc
    sl_regs y3 hy3
    have r18 : y3 18 = BitVec.ofNat 64 (pc + opSize op + opSize (fi.fc.byte (pc + 1)) + 0) := by
      subst hy3; simp [updX, f27]
      rw [hs, hns, show 3#32 + BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (pc + 1)) = BitVec.ofNat 32 (pc + 1 + 3) by
        apply BitVec.eq_of_toNat_eq; simp; omega, sext_ofNat (by unfold FnCode.len at hlen' hp3; omega)]
    have h0 : ¬s'.guards.length = 0 := by
      intro h; apply c; rw [sext_ofNat (by omega), h, g2.r0]; rfl
    unfold jcK
    rw [e' _ _ _ (show ¬(opSize (fi.fc.byte (pc + 1)), clrPc s' (pc + 1)).2.guards.length = 0 from h0)]
    ihave Hm := Hmk $$ %(-1) [Hw]
    · rw [show y2 0 + 18446744073709551615#64 = 18446744073709551615#64 by rw [g2.r0]; decide, ← sw_m1]
      iexact Hw
    iapply K $$ %y3 %⟨by subst hy3; jcb; exact g2, r18⟩
    unfold jcW jcX gbW jCore jGuards jPcMap
    dsimp only [clrPc]
    iframe Hs Hos HS He HA HJ HF HT HX Hfp Hx Hsp HDE Hfb
    isplitl [Hg Hn Hty]
    · iexists vs; iframe Hg Hty; isplitr; · ipureintro; exact hgv
      iapply ptsN_mv (by bv_omega) $$ Hn
    · iexists p; isplitl [Hpp]
      · iapply ptsN_mv (by bv_omega) $$ Hpp
      · rw [List.length_set]; iexact Hm
  · sl_step Hc
    sl_regs y3 hy3
    have r18 : y3 18 = BitVec.ofNat 64 (pc + opSize op + opSize (fi.fc.byte (pc + 1)) + 0) := by
      subst hy3; simp [updX, f27]
      rw [hs, hns, show 3#32 + BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (pc + 1)) = BitVec.ofNat 32 (pc + 1 + 3) by
        apply BitVec.eq_of_toNat_eq; simp; omega, sext_ofNat (by unfold FnCode.len at hlen' hp3; omega)]
    have h0 : s'.guards.length = 0 := by
      simp only [Decidable.not_not] at c
      rw [sext_ofNat (by omega), g2.r0] at c; bv_omega
    unfold jcK
    rw [e _ _ _ (show (opSize (fi.fc.byte (pc + 1)), clrPc s' (pc + 1)).2.guards.length = 0 from h0)]
    ihave Hm := Hmk $$ %(-1) [Hw]
    · rw [show y2 0 + 18446744073709551615#64 = 18446744073709551615#64 by rw [g2.r0]; decide, ← sw_m1]
      iexact Hw
    iapply K $$ %y3 %⟨by subst hy3; jcb; exact g2, r18⟩
    unfold jcW jcX gbW jCore jGuards jPcMap
    dsimp only [clrPc]
    iframe Hs Hos HS He HA HJ HF HT HX Hfp Hx Hsp HDE Hfb
    isplitl [Hg Hn Hty]
    · iexists vs; iframe Hg Hty; isplitr; · ipureintro; exact hgv
      iapply ptsN_mv (by bv_omega) $$ Hn
    · iexists p; isplitl [Hpp]
      · iapply ptsN_mv (by bv_omega) $$ Hpp
      · rw [List.length_set]; iexact Hm

end

section
variable [G : EngineGS]

omit G in
theorem bsel1 (b : BitVec 8) (c : 1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b + 18446744073709551582#64))) :
    b ≠ 34#8 ∧ b ≠ 35#8 := by bv_decide
omit G in
theorem bsel2 (b : BitVec 8) (c : ¬ 1#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.setWidth 64 b + 18446744073709551582#64))) :
    b = 34#8 ∨ b = 35#8 := by bv_decide


omit G in
theorem bsel3 (b : BitVec 8) (c : BitVec.setWidth 64 b = 0#64) : b = 0 := by bv_decide

set_option maxHeartbeats 16000000 in
/-- The binary operations (`4000792c`, ops `8..26`): fuse a comparison with a following conditional
jump that is not a jump target. -/
theorem jc_binop {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {S fp : Addr} {fb : List Byte} {fi : FnInfo} {pc op k : Nat}
    (h : JcR x y S fp fi.codeP pc op (k + 2)) (hfc : i.fc = fi.fc) (hti : i.tgts = fi.tgts) (hfb : i.fb = fb)
    (hpcl : pc < fi.fc.len) (hW : fi.fc.Walk pc) (hpfb : pc < fb.length) (hop : fi.fc.byte pc = op)
    (h8 : 8 ≤ op) (h26 : op ≤ 26) (hfz : fbAt i pc ≠ 0)
    (hk : k + 1 < s.stype.length) (hn : fi.fc.nlocals + k + 1 < 2 ^ 20)
    (hl : s.buf.length + 58 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) (hw : FixW s) (hg : s.guards = [])
    (hpl : s.pcMap.length = fi.fc.len)
    (hS : S.toNat % 16 = 0) (hpm : pm.r = true) (hfp : fp.toNat % 16 = 0) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ roImg pm -∗ □ Φ 1 -∗ □ fnRo fp fi -∗ jcW os S fp fi.fbP fb s -∗
      jcK x f os S fp fi.fbP fb Φ pc op (exec (genInsn pc op ((k + 2 : Nat) : Int)) i s) -∗
      WP (AExpr.run ⟨&jit_compile+0x1154#64, y, f⟩) {{ Φ }} := by
  rw [exec_BINOP h8 h26 hfz]
  have hs : opSize op = 1 := by
    unfold opSize opArgBytes; rw [if_neg (by omega), if_neg (by omega)]
  iintro #Hc #HR #HI #HΦ #Hfn HW K
  ihave %hpure := fnRo_pure $$ Hfn
  ihave #Hlen := fnRo_len $$ Hfn
  ihave ⟨#Htp, #Htg⟩ := fnRo_tgts $$ Hfn
  ihave #Hcode := fnRo_code $$ Hfn
  obtain ⟨hwf, htl, hww⟩ := hpure
  have hlen' := hwf.2.1
  have h18 := h.r18; rw [hs] at h18
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases c
  · exfalso; rw [h.r28, h.r0, addiw_sub op 8 h8 (by omega) _ (by decide)] at c; bv_omega
  sl_step Hc with Hlen
  all_goals try (rw [h.r8])
  sl_step Hc
  sl_regs y1 hy1
  have g1 : JcB x y1 S fp pc := by subst hy1; jcb; exact h.toJcB
  have k1 : ∀ r ∈ [18, 24, 28, 27, 11], y1 r = y r := by
    intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (subst hy1; simp [updX])
  sl_cases c
  · have hc : fi.fc.len ≤ pc + 1 := by
      rw [h18, sext_ofNat (by omega)] at c
      simp only [BitVec.slt, BitVec.toInt, Bool.not_eq_true', decide_eq_false_iff_not] at c
      simp at c; omega
    rw [if_neg (fun hf => absurd hf.2.1 (by rw [hfc]; omega))]
    iapply jc_bin_nf (k := k) g1 (by rw [k1 18 (by simp), h18]) (by rw [k1 24 (by simp), h.r24])
      (by rw [k1 28 (by simp), h.r28]) hfc hfb hpcl hpfb hop h8 h26 hk hn hl hF hw hg hS hpm hfp
      $$ Hc HR HI HΦ Hfn HW K
  have hc1 : pc + 1 < fi.fc.len := by
    rw [h18, sext_ofNat (by omega)] at c
    simp only [BitVec.slt, BitVec.toInt, Bool.not_eq_true', decide_eq_false_iff_not] at c
    simp at c; omega
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y2 hy2
  have g2 : JcB x y2 S fp pc := by subst hy2; jcb; exact g1
  have k2 : ∀ r ∈ [18, 24, 28, 27, 11], y2 r = y r := by
    intro r hr; rw [← k1 r hr]; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (subst hy2; simp [updX])
  sl_cases c
  · have hc : op < 19 := by
      rw [k1 28 (by simp), h.r28, g1.r0] at c
      refine Nat.lt_of_not_le fun h19 => ?_
      rw [addiw_sub op 19 h19 (by omega) _ (by decide)] at c
      have : op - 19 < 8 := by omega
      revert c; generalize op - 19 = m at this; intro c; bv_omega
    rw [if_neg (fun hf => absurd hf.1 (by unfold isCompare Op.LT Sep.Op.SNE; simp; omega))]
    iapply jc_bin_nf (k := k) g2 (by rw [k2 18 (by simp), h18]) (by rw [k2 24 (by simp), h.r24])
      (by rw [k2 28 (by simp), h.r28]) hfc hfb hpcl hpfb hop h8 h26 hk hn hl hF hw hg hS hpm hfp
      $$ Hc HR HI HΦ Hfn HW K
  have hc19 : 19 ≤ op := by
    rw [k1 28 (by simp), h.r28, g1.r0] at c
    refine Nat.le_of_not_lt fun h19 => ?_
    have : ∀ m : Fin 19, ¬ (0 + 7#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 m.val + 18446744073709551597#64))) → False := by decide
    exact this ⟨op, h19⟩ (by simpa using c)
  ihave ⟨#Hb1, -⟩ := bytesQ_read _ (pc + 1) fi.codeP (by unfold Sep.FnCode.len at hc1; omega) $$ Hcode
  sl_step Hc
  sl_step Hc with Hb1
  case haa => rw [k2 11 (by simp), k2 18 (by simp), h.r11, h18]
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_regs y3 hy3
  have g3 : JcB x y3 S fp pc := by subst hy3; jcb; exact g2
  have k3 : ∀ r ∈ [18, 24, 28, 27], y3 r = y r := by
    intro r hr; rw [← k2 r (by simp at hr ⊢; omega)]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (subst hy3; simp [updX])
  sl_cases c
  · have hnb : ¬(fi.fc.byte (pc + 1) = 34 ∨ fi.fc.byte (pc + 1) = 35) := by
      rw [g2.r0] at c
      unfold Sep.FnCode.byte
      generalize fi.fc.code.getD (pc + 1) 0 = b at c
      have := bsel1 b (by simpa using c)
      intro hb; rcases hb with hb | hb
      · exact this.1 (BitVec.eq_of_toNat_eq hb)
      · exact this.2 (BitVec.eq_of_toNat_eq hb)
    rw [if_neg (fun hf => hnb (hfc ▸ hf.2.2.1))]
    iapply jc_bin_nf (k := k) g3 (by rw [k3 18 (by simp), h18]) (by rw [k3 24 (by simp), h.r24])
      (by rw [k3 28 (by simp), h.r28]) hfc hfb hpcl hpfb hop h8 h26 hk hn hl hF hw hg hS hpm hfp
      $$ Hc HR HI HΦ Hfn HW K
  have hnop : fi.fc.byte (pc + 1) = 34 ∨ fi.fc.byte (pc + 1) = 35 := by
    rw [g2.r0] at c
    unfold Sep.FnCode.byte
    generalize fi.fc.code.getD (pc + 1) 0 = b at c
    have := bsel2 b (by simpa using c)
    rcases this with rfl | rfl <;> simp
  have h14 : y3 14 = BitVec.ofNat 64 (fi.fc.byte (pc + 1)) := by
    subst hy3; simp [updX]; unfold Sep.FnCode.byte; apply BitVec.eq_of_toNat_eq; simp
  have h11 : y3 11 = fi.codeP + BitVec.ofNat 64 (pc + 1) := by
    subst hy3; simp [updX]; rw [k2 11 (by simp), k2 18 (by simp), h.r11, h18]
  ihave ⟨#Ht1, -⟩ := bytesQ_read _ (pc + 1) fi.tgtP (by omega) $$ Htg
  sl_step Hc with Htp
  all_goals try (rw [g3.r8])
  sl_step Hc
  sl_step Hc with Ht1
  case haa => rw [k3 18 (by simp), h18]
  sl_step Hc
  sl_regs y4 hy4
  have g4 : JcB x y4 S fp pc := by subst hy4; jcb; exact g3
  have k4 : ∀ r ∈ [18, 24, 28, 27], y4 r = y r := by
    intro r hr; rw [← k3 r hr]; simp at hr
    rcases hr with rfl | rfl | rfl | rfl <;> (subst hy4; simp [updX])
  sl_cases c
  · rw [if_neg (fun hf => c (by rw [g3.r0, ← hti, show i.tgts.getD (pc + 1) 0 = 0 from hf.2.2.2]; rfl))]
    iapply jc_bin_nf (k := k) g4 (by rw [k4 18 (by simp), h18]) (by rw [k4 24 (by simp), h.r24])
      (by rw [k4 28 (by simp), h.r28]) hfc hfb hpcl hpfb hop h8 h26 hk hn hl hF hw hg hS hpm hfp
      $$ Hc HR HI HΦ Hfn HW K
  have ht0 : i.tgts.getD (pc + 1) 0 = 0 := by
    rw [g3.r0] at c; rw [hti]; exact bsel3 _ (by simpa using c)
  have hp3 : pc + 3 < fi.fc.len := by
    have hW1 : fi.fc.Walk (pc + 1) := by
      have := Sep.FnCode.Walk.step hW hpcl; rwa [hop, hs] at this
    have := (hww (pc + 1) hW1 hc1).2
    rcases hnop with e | e <;> rw [e] at this <;> simp [opSize, opArgBytes] at this <;> omega
  rw [if_pos ⟨by unfold isCompare Op.LT Sep.Op.SNE; simp; omega, by rw [hfc]; exact hc1,
    by rw [hfc]; exact hnop, ht0⟩]
  rw [hfc]
  iapply jc_bin_f (k := k) g4 (by rw [k4 18 (by simp), h18]) (by rw [k4 27 (by simp), h.r27, hs])
    (by rw [k4 24 (by simp), h.r24]) (by rw [k4 28 (by simp), h.r28])
    (by subst hy4; simp [updX]; exact h11) (by subst hy4; simp [updX]; exact h14) hnop hp3
    hfc hfb hpfb hop h8 h26 hk hn hl hF hw hg (by omega) hS hpm hfp
    $$ Hc HR HI HΦ Hfn HW K

end

end SafeJIT.Jit
