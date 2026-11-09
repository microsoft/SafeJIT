import JuicySteak.Jit.BinopGen
import JuicySteak.Jit.StrategyBin

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option maxRecDepth 100000
variable [G : JuicyGS]

theorem strategy_lt (i : JIn) (pc : Nat) : strategy i pc < 8 := by
  unfold strategy; simp only [S_NO_FEEDBACK, S_ARRAY, S_GENERIC, S_BOOL, S_INT, S_DOUBLE]
  repeat' split
  all_goals decide
theorem addiw_m2 {n : Nat} (h : n + 2 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (n + 2) + 18446744073709551614#64)) =
      BitVec.ofNat 64 n := by
  have e : BitVec.ofNat 64 (n + 2) + 18446744073709551614#64 = BitVec.ofNat 64 n := by
    rw [show ∀ v : BitVec 64, v + 18446744073709551614#64 = v - 2#64 from fun v => by bv_decide,
      BitVec.ofNat_add, BitVec.add_sub_cancel]
  have e2 : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, e2, sext_ofNat (by omega)]
theorem ofInt_m35 (b : Int) : BitVec.ofInt 64 b + 18446744073709551581#64 = BitVec.ofInt 64 (b - 35) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add]; rfl

/-- `gen_binop(j, pc, op, d, branch_op, branch_target)` with `d = k + 2`: emit the code of a binary
operation `op` at `pc` (optionally fused with the conditional jump `branch`). -/
def GenBinopSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (i : JIn) (s : JS)
  (pc op k tgt : Nat) (bop : Int) (br : Option (Nat × Nat)) (fp cp fbp : Addr) (dq dq1 dq2 : DFrac)
  (b : BitVec 8),
  x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 → fp.toNat % 8 = 0 →
  x 11 = BitVec.ofNat 64 pc → x 12 = BitVec.ofNat 64 op → x 13 = BitVec.ofNat 64 (k + 2) →
  x 14 = BitVec.ofInt 64 bop → x 15 = BitVec.ofNat 64 tgt →
  i.fc.byte pc = op → 8 ≤ op → op ≤ 26 → fbAt i pc = b.toNat → BrRel br bop tgt → tgt < 2 ^ 31 →
  k + 1 < s.stype.length → i.fc.nlocals + k + 1 < 2 ^ 20 → i.fc.nlocals ≤ 65535 →
  s.buf.length + 58 < 2 ^ 28 → s.fix.length + 1 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
    □ ptsN (fp + 32#64) .discard rwPerm 8 cp -∗ □ ptsN (fp + 80#64) .discard rwPerm 8 fbp -∗
    □ bytesQ &rodata+0x1b40#64 .discard pm (tblB giTgt 11) -∗ □ bytesQ &rodata+0x1b6c#64 .discard pm (tblB gcTgt 7) -∗
    (cp + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, BitVec.ofNat 8 op⟩ -∗ (fbp + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
    ptsN (x 10) dq rwPerm 8 fp -∗ slots (x 2 - BitVec.ofNat 64 (8 * 58)) 58 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗ jFix (x 10) s.fix -∗
    ((cp + BitVec.ofNat 64 pc) ↦ₘ{dq1} ⟨rwPerm, BitVec.ofNat 8 op⟩ -∗ (fbp + BitVec.ofNat 64 pc) ↦ₘ{dq2} ⟨rwPerm, b⟩ -∗
      ptsN (x 10) dq rwPerm 8 fp -∗ jKf x f os 58 (exec (genBinop pc op ((k + 2 : Nat) : Int) br) i s).2 Φ) -∗
    WP (AExpr.run ⟨&gen_binop#64, x, f⟩) {{ Φ }}

set_option maxHeartbeats 16000000 in
theorem gen_binop_bin : GenBinopSpec := by
  intro x f os Φ pm i s pc op k tgt bop br fp cp fbp dq dq1 dq2 b hx0 hgp hsp hpm hj hfp h11 h12 h13 h14 h15
    hop h8 h26 hfb hb ht hk hn hnl hl hF
  iintro #Hc #HR #HΦ #Hnl #Hcp #Hfbp #HT1 #HT2 Ho Hb Hfn Hs Hos HS He HA HC HX K
  ihave Hs := (slots_mv (k := 58) (a := x 2 - BitVec.ofNat 64 (8 * 58)) (b := x 2 - 464) (by bv_omega)) $$ Hs
  ihave ⟨H46, H12⟩ := (slots_split (a := x 2 - 464) (b := x 2 - 96) 46 12 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, F0⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w1, F1⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w2, F2⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w3, F3⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w4, F4⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w5, F5⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w6, F6⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w7, F7⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w8, F8⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w9, F9⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w10, F10⟩, H12⟩ := slots_succ.1 $$ H12
  ihave ⟨⟨%w11, F11⟩, -⟩ := slots_succ.1 $$ H12
  ihave F0 := ptsN_mv (b := x 2 - 96) (by bv_omega) $$ F0
  ihave F1 := ptsN_mv (b := x 2 - 88) (by bv_omega) $$ F1
  ihave F2 := ptsN_mv (b := x 2 - 80) (by bv_omega) $$ F2
  ihave F3 := ptsN_mv (b := x 2 - 72) (by bv_omega) $$ F3
  ihave F4 := ptsN_mv (b := x 2 - 64) (by bv_omega) $$ F4
  ihave F5 := ptsN_mv (b := x 2 - 56) (by bv_omega) $$ F5
  ihave F6 := ptsN_mv (b := x 2 - 48) (by bv_omega) $$ F6
  ihave F7 := ptsN_mv (b := x 2 - 40) (by bv_omega) $$ F7
  ihave F8 := ptsN_mv (b := x 2 - 32) (by bv_omega) $$ F8
  ihave F9 := ptsN_mv (b := x 2 - 24) (by bv_omega) $$ F9
  ihave F10 := ptsN_mv (b := x 2 - 16) (by bv_omega) $$ F10
  ihave F11 := ptsN_mv (b := x 2 - 8) (by bv_omega) $$ F11
  sl_step Hc
  sl_step Hc with F10
  sl_step Hc
  sl_step Hc with Hfn
  sl_step Hc
  sl_step Hc with F7
  sl_step Hc with Hfbp
  sl_step Hc with Hcp
  sl_step Hc
  sl_step Hc
  sl_step Hc with F9
  sl_step Hc with F8
  sl_step Hc with F6
  sl_step Hc with F5
  sl_step Hc with F4
  sl_step Hc with F3
  sl_step Hc with F2
  sl_step Hc with F1
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc with F11
  sl_step Hc
  sl_step Hc
  sl_regs y hy
  have e10 : y 10 = cp := by rw [← hy]; simp [updX]
  have e11 : y 11 = fbp := by rw [← hy]; simp [updX]
  have e12 : y 12 = BitVec.ofNat 64 pc := by rw [← hy]; simp [updX, h11]
  have ho' : i.fc.byte pc = (BitVec.ofNat 8 op).toNat := by
    rw [hop]; simp; omega
  have SS := strategy_spec (x := y) (f := f) (Φ := Φ) (dq1 := dq1) (dq2 := dq2)
    (by rw [← hy]; simp [updX, hx0]) e12 ho' hfb
  rw [e10, e11] at SS
  iapply SS $$ Hc Ho Hb
  iintro Ho Hb %y' %⟨hc, hst⟩
  have ra : y 1 &&& 18446744073709551614#64 = &gen_binop+0x60#64 := by rw [← hy]; simp [updX]
  rw [ra]
  ispecialize K $$ Ho Hb
  have v0 : y' 0 = 0 := by rw [hc 0 (by decide), ← hy]; simp [updX, hx0]
  have v2 : y' 2 = x 2 - 96 := by rw [hc 2 (by decide), ← hy]; simp [updX]; bv_omega
  have v3 : y' 3 = gpAddr := by rw [hc 3 (by decide), ← hy]; simp [updX, hgp]
  have v8 : y' 8 = x 10 := by rw [hc 8 (by decide), ← hy]; simp [updX]
  have v18 : y' 18 = BitVec.ofNat 64 (k + 1) := by
    rw [hc 18 (by decide), ← hy]; simp only [updX]; simp [h13]; exact addiw_m1 (n := k + 1) (by omega)
  have v19 : y' 19 = BitVec.ofNat 64 op := by rw [hc 19 (by decide), ← hy]; simp [updX, h12]
  have v20 : y' 20 = BitVec.ofInt 64 bop := by rw [hc 20 (by decide), ← hy]; simp [updX, h14]
  have v21 : y' 21 = BitVec.ofNat 64 k := by
    rw [hc 21 (by decide), ← hy]; simp only [updX]; simp [h13]; exact addiw_m2 (by omega)
  have v23 : y' 23 = BitVec.ofNat 64 tgt := by rw [hc 23 (by decide), ← hy]; simp [updX, h15]
  have vro : ∀ j, j ∉ callerSaved → j ∉ gbSaved → y' j = x j := by
    intro j h1 h2; rw [hc j h1, ← hy]
    have : j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 8 ∧ j ≠ 10 ∧ j ≠ 11 ∧ j ≠ 12 ∧ j ≠ 16 ∧ j ≠ 18 ∧ j ≠ 19 ∧ j ≠ 20 ∧
        j ≠ 21 ∧ j ≠ 23 := by simp [callerSaved, gbSaved] at h1 h2; omega
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := this
    simp [updX, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  have hbr : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31) := by
    have hb2 := hb; rcases hb2 with ⟨_, e⟩ | ⟨b, _, e, hb2⟩ <;> omega
  have hsl := strategy_lt i pc
  iterate 6 sl_step Hc
  sl_regs z hz
  have g : GbR x z k bop tgt := by
    subst hz; constructor
    all_goals try simp [updX, v0, v2, v3, v8, v18, v20, v21, v23, ofInt_m35]
    intro j h1 h2
    have : j ≠ 9 ∧ j ≠ 15 ∧ j ≠ 22 ∧ j ≠ 24 ∧ j ≠ 25 := by simp [callerSaved, gbSaved] at h1 h2; omega
    obtain ⟨a1, a2, a3, a4, a5⟩ := this
    simp [updX, a1, a2, a3, a4, a5]; exact vro j h1 h2
  have z19 : z 19 = BitVec.ofNat 64 op := by rw [← hz]; simp [updX, v19]
  have z25 : z 25 = if bop = 35 then 1#64 else 0#64 := by
    rw [← hz]; simp only [updX]; simp only [v20, ofInt_m35]
    have e := ofInt_bop35 hbr
    have lt1 : ∀ v : BitVec 64, v < 1#64 ↔ v = 0#64 := fun v => by bv_decide
    simp [lt1, e]
  have h256 : op < 256 := by omega
  sl_cases c1
  · have z9 : z 9 = 1#64 := by rw [← hz]; simp only [updX]; simp [c1, v0]
    have e1 : strategy i pc = 1 := by simp only [hst, v0] at c1; bv_omega
    rw [genBinop_eq, if_pos e1]
    iapply gb_int (f := f) g z19 h256 z9 hb z25 hsp hpm hj hfp ht (by omega) hn hnl (by omega) hF
      $$ Hc HR HΦ Hnl HT1 HT2 [H46 Hos HS He HA HC HX Hfn] [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11] K
    · unfold gbW; iframe Hos HS He HA HC HX Hfn; iapply slots_mv (by bv_omega) $$ H46
    · unfold gbFr; iframe F11 F10 F9 F8 F7 F6 F5 F4 F3 F2 F1; iexists _; iexact F0
  have n1 : strategy i pc ≠ 1 := by intro e; apply c1; simp [hst, v0, e]
  iterate 2 sl_step Hc
  sl_regs z2 hz2
  have g2 : GbR x z2 k bop tgt := by subst hz2; gbr; exact g
  have z219 : z2 19 = BitVec.ofNat 64 op := by subst hz2; simp [updX, z19]
  have z10 : z 10 = y' 10 := by rw [← hz]; simp [updX]
  rw [genBinop_eq, if_neg n1]
  sl_cases c2
  · have e2 : strategy i pc = 2 := by
      rw [z10, g.r0, hst] at c2; bv_omega
    have z225 : z2 25 = if bop = 35 then 1#64 else 0#64 := by subst hz2; simp [updX, z25]
    have hd := strat_dbl (by omega) (by omega) e2; rw [hop] at hd
    rw [if_pos e2]
    iapply gb_dbl (f := f) g2 z219 hd hb z225 hsp hpm hj hfp ht (by omega) hn hnl (by omega) hF
      $$ Hc HR HΦ Hnl [H46 Hos HS He HA HC HX Hfn] [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11] K
    · unfold gbW; iframe Hos HS He HA HC HX Hfn; iapply slots_mv (by bv_omega) $$ H46
    · unfold gbFr; iframe F11 F10 F9 F8 F7 F6 F5 F4 F3 F2 F1; iexists _; iexact F0
  · have n2 : strategy i pc ≠ 2 := by
      intro e; apply c2; rw [z10, g.r0, hst, e]; rfl
    rw [if_neg n2]
    iapply gb_gen (f := f) g2 z219 h256 hb hsp hpm hj hfp ht (by omega) hn hnl (by omega) hF
      $$ Hc HR HΦ Hnl [H46 Hos HS He HA HC HX Hfn] [F0 F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11] K
    · unfold gbW; iframe Hos HS He HA HC HX Hfn; iapply slots_mv (by bv_omega) $$ H46
    · unfold gbFr; iframe F11 F10 F9 F8 F7 F6 F5 F4 F3 F2 F1; iexists _; iexact F0

end JuicySteak.Jit
