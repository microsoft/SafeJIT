import SafeJIT.Jit.GUnopD

/-! The binary-operation generators: `gen_binop_{generic,double,int}` and `gen_binop`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The `branch_op` argument register for a (possibly fused) binop. -/
def brOpV : Option (Nat × Nat) → BitVec 64
  | none => 18446744073709551615#64
  | some (o, _) => BitVec.ofNat 64 o

/-- The `branch_target` argument register. -/
def brTgV : Option (Nat × Nat) → BitVec 64
  | none => 0
  | some (_, t) => BitVec.ofNat 64 t

def brOk : Option (Nat × Nat) → Prop
  | none => True
  | some (o, t) => o < 256 ∧ t < 2 ^ 16

def genBinopGeneric (op : Nat) (ka kb : Int) (branch : Option (Nat × Nat)) : JM Unit := do
  LI A0 op
  loadStack A1 ka
  loadStack A2 kb
  callHelper H_BINOP
  match branch with
  | some (o, target) => jumpToPcUnless (if o = Sep.Op.JMP_IF_TRUE then BEQ else BNE) A0 S3 target
  | none => storeStack A0 ka (if isCompare op then AT_BOOL else AT_UNKNOWN)

theorem sext_sub2 {d : Nat} (h1 : 2 ≤ d) (h : d < 2 ^ 28) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 d + 18446744073709551614#64)) =
      BitVec.ofNat 64 (d - 2) := by
  have e : BitVec.ofNat 64 (d - 2) = BitVec.ofNat 64 d - 2#64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [e]
  have hx : BitVec.ofNat 64 d < 268435456#64 := by apply BitVec.lt_def.2; simp; omega
  have hx2 : 2#64 ≤ BitVec.ofNat 64 d := by apply BitVec.le_def.2; simp; omega
  generalize BitVec.ofNat 64 d = x at *
  bv_decide

theorem cmp_bv {op : Nat} (hop : op < 256) :
    (7#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op + 18446744073709551597#64))) ↔
      isCompare op = false := by
  have e : isCompare op = false ↔ ¬ (19#64 ≤ BitVec.ofNat 64 op ∧ BitVec.ofNat 64 op ≤ 26#64) := by
    simp [isCompare, Op.LT, Sep.Op.SNE, BitVec.le_def]; omega
  rw [e]
  have hx : BitVec.ofNat 64 op < 256#64 := by apply BitVec.lt_def.2; simp; omega
  generalize BitVec.ofNat 64 op = x at *
  bv_decide

variable [G : EngineGS]

theorem slots8_close {a : Addr} {w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64} :
    ptsN a (.own 1) rwPerm 8 w0 ∗ ptsN (a + 8) (.own 1) rwPerm 8 w1 ∗ ptsN (a + 8 + 8) (.own 1) rwPerm 8 w2 ∗
      ptsN (a + 8 + 8 + 8) (.own 1) rwPerm 8 w3 ∗ ptsN (a + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w4 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w5 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w6 ∗
      ptsN (a + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 w7 ⊢ slots a 8 := by
  iintro ⟨F0, F1, F2, F3, F4, F5, F6, F7⟩
  iapply slots_succ.2; isplitl [F0]; · iexists _; iexact F0
  iapply slots_succ.2; isplitl [F1]; · iexists _; iexact F1
  iapply slots_succ.2; isplitl [F2]; · iexists _; iexact F2
  iapply slots_succ.2; isplitl [F3]; · iexists _; iexact F3
  iapply slots_succ.2; isplitl [F4]; · iexists _; iexact F4
  iapply slots_succ.2; isplitl [F5]; · iexists _; iexact F5
  iapply slots_succ.2; isplitl [F6]; · iexists _; iexact F6
  iapply slots_succ.2; isplitl [F7]; · iexists _; iexact F7
  simp only [slots]; iempintro


set_option maxHeartbeats 32000000 in
theorem w_binopGeneric {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    {br : Option (Nat × Nat)}
    (hn : 48 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (h13 : y 13 = brOpV br) (h14 : y 14 = brTgV br)
    (hop : op < 256) (hbr : brOk br) (hd2 : 2 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 24 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_binop_generic#64 y f s
      (genBinopGeneric op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br) noRes := by
  unfold GSpec gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
  ihave ⟨Hf, HW⟩ := (gW_push 8 (by omega) hn').1 $$ HW
  rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl]
  ihave ⟨⟨%w0, F0⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w1, F1⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, F2⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, F3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, F4⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, F5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, F6⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w7, F7⟩, -⟩ := slots_succ.1 $$ Hf
  rinit y
  have hsp0 := hc.sp
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs z hz
  rcarry hz
  replace r21 : z 21 = BitVec.ofNat 64 (d - 2) := by rw [r21]; exact sext_sub2 hd2 (by omega)
  have hli := w_li (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (rd := A0) (v := (op : Int))
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    h11 (by rw [h12]; exact ofNat_ofInt op) (by decide) (by omega) (by omega) (by omega)
  unfold GSpec gP at hli
  iapply hli $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rw [r2]; bv_omega) rfl $$ HW
  iintro %y1 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_LI (show A0 < 32 by decide) (op : Int) (by omega) (by omega)]
  have hl1 := liCode_short A0 (op : Int) (by omega) (by omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z2 hz2
  rcarry hz2
  have hp := w_ldstack (e := e) (Φ := Φ) (n := n - 8) (y := z2) (f := f)
    (s := { s with buf := s.buf ++ liCode A0 (op : Int) }) (rd := A1) (k := d - 2)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by assumption) (by decide) (by omega) (by simp only [List.length_append]; omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y2 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [loadStack_exec, exec_LDX (by decide) (by decide) _ (by omega) (by omega)]
  have hlx := ldx_len' A1 S1 (((e.i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8) (by omega) (by omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z3 hz3
  rcarry hz3
  replace r12 : z3 12 = BitVec.ofNat 64 (d - 1) := by rw [r12]; exact sext_pred' (by omega) (by omega)
  have hp2 := w_ldstack (e := e) (Φ := Φ) (n := n - 8) (y := z3) (f := f)
    (s := { s with buf := (s.buf ++ liCode A0 (op : Int) ++
      ldxCode A1 S1 (((e.i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8)) }) (rd := A2) (k := d - 1)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by assumption) (by decide) (by omega) (by simp only [List.length_append]; omega)
  unfold GSpec gP at hp2
  iapply hp2 $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y3 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [loadStack_exec, exec_LDX (by decide) (by decide) _ (by omega) (by omega)]
  have hlx2 := ldx_len' A2 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) (by omega) (by omega)
  sl_steps Hc
  sl_step Hc
  sl_regs z4 hz4
  rcarry hz4
  have hch := w_callHelper (e := e) (Φ := Φ) (n := n - 8) (y := z4) (f := f) (h := H_BINOP)
    (s := { s with
      buf := (s.buf ++ liCode A0 (op : Int) ++ ldxCode A1 S1 (((e.i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8) ++
        ldxCode A2 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8)) })
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by assumption) (by decide) (by simp only [List.length_append]; omega)
  unfold GSpec gP at hch
  iapply hch $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %y4 %⟨hcl, -⟩ HW
  rcarry hcl
  rw [exec_callHelper']
  sl_steps Hc
  sl_step Hc
  sl_cases
  · cases br with
    | none => exfalso; rw [r19] at hpc; simp only [brOpV] at hpc; revert hpc; decide
    | some ot =>
      obtain ⟨o, t⟩ := ot
      simp only [brOk] at hbr
      sl_steps Hc
      all_goals try bv_omega
      sl_regs z5 hz5
      rcarry hz5
      replace r11 : z5 11 = BitVec.ofNat 64 (if o = Sep.Op.JMP_IF_TRUE then BEQ else BNE) := by
        rw [r11]; simp only [brOpV, Sep.Op.JMP_IF_TRUE]
        by_cases ho : o = 35
        · subst ho; simp [BEQ]
        · rw [if_neg ho, if_pos]; · rfl
          have h1 : BitVec.ofNat 64 o ≠ 35#64 := by
            intro h; have := congrArg BitVec.toNat h; simp at this; omega
          have h2 : BitVec.ofNat 64 o < 256#64 := by apply BitVec.lt_def.2; simp; omega
          generalize BitVec.ofNat 64 o = x at *
          (keep_only x)
          bv_decide
      have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      have hret : Clobbers y z5 callerSaved := by rret
      have hs := w_jtpu (e := e) (Φ := Φ) (n := n) (y := z5) (f := f) (rs1 := A0) (rs2 := S3) (t := t)
        (f3 := if o = Sep.Op.JMP_IF_TRUE then BEQ else BNE) (s := { s with
          buf := (s.buf ++ liCode A0 (op : Int) ++
            ldxCode A1 S1 (((e.i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8) ++
            ldxCode A2 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) ++ chW H_BINOP) })
        (by omega) hn' hc5 r11 (by rw [r12]; rfl) (by rw [r13]; rfl) (by rw [r14]; rfl)
        (by split <;> decide) (by decide) (by decide)
        (by simp only [chW, List.length_append, List.length_cons, List.length_nil]; omega) (by simp only; omega)
      unfold GSpec gP at hs
      sl_step Hc
      iapply hs $$ [] [HW F0 F1 F2 F3 F4 F5 F6 F7]
      · iframe Hc HR HΦ Hfi
      · rw [r2]
        iapply (gW_push 8 (by omega) hn').2
        rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl,
          show y 2 + 18446744073709551552#64 + 64#64 = y 2 by bv_omega]
        isplitl [F0 F1 F2 F3 F4 F5 F6 F7]
        · iapply slots8_close (a := y 2 - 64#64)
          iframe F0 F1 F2 F3 F4 F5 F6 F7
        · iapply gW_congr (by bv_omega) rfl $$ HW
      iintro %y5 %⟨hcl5, -⟩ HW
      rw [r1]
      iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
      iapply gW_congr (by rfacts; try bv_omega) (by
        simp only [genBinopGeneric, exec_bind, exec_LI (show A0 < 32 by decide) (op : Int) (by omega) (by omega),
          loadStack_exec, exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide)
            (((e.i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8) (by omega) (by omega),
          exec_LDX (show A2 < 32 by decide) (show S1 < 32 by decide)
            (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) (by omega) (by omega),
          exec_callHelper']) $$ HW
  · cases br with
    | some ot =>
      exfalso; obtain ⟨o, t⟩ := ot
      simp only [brOk] at hbr
      rw [r19] at hpc; simp only [brOpV] at hpc
      have : BitVec.ofNat 64 o < 256#64 := by apply BitVec.lt_def.2; simp; omega
      generalize BitVec.ofNat 64 o = x at *
      (keep_only x)
      bv_decide
    | none =>
      sl_steps Hc
      sl_step Hc
      sl_cases
      case' pos =>
        rw [r9, cmp_bv hop] at hpc
        sl_steps Hc
        all_goals try bv_omega
        sl_regs z5 hz5
        rcarry hz5
        replace r13 : z5 13 = BitVec.ofNat 64 (if isCompare op then AT_BOOL else AT_UNKNOWN) := by
          rw [r13, hpc]; rfl
      case' neg =>
        rw [r9, cmp_bv hop] at hpc
        sl_steps Hc
        all_goals try bv_omega
        sl_regs z5 hz5
        rcarry hz5
        replace r13 : z5 13 = BitVec.ofNat 64 (if isCompare op then AT_BOOL else AT_UNKNOWN) := by
          rw [r13, show isCompare op = true by simpa using hpc]; rfl
      all_goals
        have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
        have hret : Clobbers y z5 callerSaved := by rret
        have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z5) (f := f) (rs := A0) (k := d - 2)
          (t := if isCompare op then AT_BOOL else AT_UNKNOWN) (s := { s with
            buf := (s.buf ++ liCode A0 (op : Int) ++
              ldxCode A1 S1 (((e.i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8) ++
              ldxCode A2 S1 (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) ++ chW H_BINOP) })
          (by omega) hn' hc5 (by rw [r11]; rfl) (by rw [r12]) r13 (by decide) (by omega) (by simp only; omega)
          (by split <;> decide) (by simp only [chW, List.length_append, List.length_cons, List.length_nil]; omega)
        unfold GSpec gP at hs
        sl_step Hc
        iapply hs $$ [] [HW F0 F1 F2 F3 F4 F5 F6 F7]
        · iframe Hc HR HΦ Hfi
        · rw [r2]
          iapply (gW_push 8 (by omega) hn').2
          rw [show BitVec.ofNat 64 (8 * 8) = 64#64 from rfl,
            show y 2 + 18446744073709551552#64 + 64#64 = y 2 by bv_omega]
          isplitl [F0 F1 F2 F3 F4 F5 F6 F7]
          · iapply slots8_close (a := y 2 - 64#64)
            iframe F0 F1 F2 F3 F4 F5 F6 F7
          · iapply gW_congr (by bv_omega) rfl $$ HW
        iintro %y5 %⟨hcl5, -⟩ HW
        rw [r1]
        iapply K $$ %y5 %⟨hret.trans hcl5, trivial⟩
        iapply gW_congr (by rfacts; try bv_omega) (by
          simp only [genBinopGeneric, exec_bind, exec_LI (show A0 < 32 by decide) (op : Int) (by omega) (by omega),
            loadStack_exec, exec_LDX (show A1 < 32 by decide) (show S1 < 32 by decide)
              (((e.i.fc.nlocals : Int) + ((d - 2 : Nat) : Int)) * 8) (by omega) (by omega),
            exec_LDX (show A2 < 32 by decide) (show S1 < 32 by decide)
              (((e.i.fc.nlocals : Int) + ((d - 1 : Nat) : Int)) * 8) (by omega) (by omega),
            exec_callHelper']) $$ HW

end SafeJIT.Jit
