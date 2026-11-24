import SafeJIT.RV.Jit.GBinop

/-! Shared definitions, tails and tactics for `gen_binop_double`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def bdArith (op : Nat) : JM Unit :=
  if op = Sep.Op.ADD then FADD_D FT0 FT0 FT1
  else if op = Op.SUB then FSUB_D FT0 FT0 FT1
  else if op = Op.MUL then FMUL_D FT0 FT0 FT1
  else FDIV_D FT0 FT0 FT1

def bdCmp (op : Nat) : JM Unit :=
  if op = Op.LT then FLT_D A3 FT0 FT1
  else if op = Op.GT then FLT_D A3 FT1 FT0
  else if op = Op.LE then FLE_D A3 FT0 FT1
  else if op = Op.GE then FLE_D A3 FT1 FT0
  else FEQ_D A3 FT0 FT1

def genBinopDouble (op : Nat) (ka kb : Int) (branch : Option (Nat × Nat)) : JM Unit := do
  loadDouble FT0 ka
  loadDouble FT1 kb
  if op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV then
    bdArith op
    FMV_X_D A3 FT0
    canonNan A3
    storeStack A3 ka AT_DOUBLE
  else
    bdCmp op
    match branch with
    | some (o, target) =>
      jumpToPcUnless (if decide (o = Sep.Op.JMP_IF_TRUE) ≠ decide (op = Op.NE ∨ op = Sep.Op.SNE) then BEQ else BNE)
        A3 ZERO target
    | none =>
      if op = Op.NE ∨ op = Sep.Op.SNE then XORI A3 A3 1
      boxBool A3
      storeStack A3 ka AT_BOOL

def bdS2 (d : Nat) (i : JIn) (s : JS) : JS :=
  (exec (loadDouble FT1 ((d - 1 : Nat) : Int)) i (exec (loadDouble FT0 ((d - 2 : Nat) : Int)) i s).2).2

theorem pk_loc {α} {m : JM α} (h : PK m) (i : JIn) (s : JS) (hl : PLocOk s) : PLocOk (exec m i s).2 := by
  obtain ⟨h1, h2, -, -⟩ := h i s; unfold PLocOk; rw [h1, h2]; exact hl

theorem bdS2_facts [EngineGS] [GDeps] {d : Nat} (i : JIn) (s : JS) (hd : i.fc.nlocals + d < 2 ^ 20)
    (hloc : PLocOk s) :
    (bdS2 d i s).stype = s.stype ∧ (bdS2 d i s).buf.length ≤ s.buf.length + 46 := by
  have ⟨h1, h2⟩ := ldd_facts FT0 (d - 2) i s (by omega) hloc
  have ⟨h3, h4⟩ := ldd_facts FT1 (d - 1) i (exec (loadDouble FT0 ((d - 2 : Nat) : Int)) i s).2 (by omega)
    (pk_loc (pk_loadDouble _ _) i s hloc)
  unfold bdS2; exact ⟨h3.trans h1, by omega⟩

theorem bdArith_facts (op : Nat) (i : JIn) (s : JS) :
    (exec (bdArith op) i s).2.stype = s.stype ∧ (exec (bdArith op) i s).2.buf.length = s.buf.length + 1 := by
  unfold bdArith; repeat' split
  all_goals simp [FADD_D, FSUB_D, FMUL_D, FDIV_D, exec_put]

variable [G : EngineGS] [GDeps]

set_option hygiene false in
macro "bd_br" : tactic => `(tactic| (
    sl_steps Hc
    sl_step Hc
    sl_cases
    all_goals try (exfalso; rw [r9, h] at hpc; revert hpc; decide)))

set_option hygiene false in
macro "bd_aput " enc:term : tactic => `(tactic| (
    sl_steps Hc
    sl_step Hc
    sl_regs q1 hq1
    rcarry hq1
    have hp := w_put (e := e) (Φ := Φ) (n := n - 8) (y := q1) (f := f) (s := bdS2 d e.i s)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
    unfold GSpec gP at hp
    have e11 : (q1 11).setWidth 32 = $enc := by first | (rw [r11]; decide) | (rw [h11]; decide)
    rw [e11] at hp
    clear e11
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) (show (exec (loadDouble FT1 ((d - 1 : Nat) : Int)) e.i
        (exec (loadDouble FT0 ((d - 2 : Nat) : Int)) e.i s).2).2 = bdS2 d e.i s from rfl) $$ HW
    iintro %q1' %⟨hcl, -⟩ HW
    rcarry hcl
    ihave HW := gW_congr rfl (show (exec (put $enc) e.i (bdS2 d e.i s)).2 =
      (exec (bdArith op) e.i (bdS2 d e.i s)).2 by subst h; rfl) $$ HW))

set_option hygiene false in
macro "bd_atail" : tactic => `(tactic| (
    have ⟨hAt, hAl⟩ := bdArith_facts op e.i (bdS2 d e.i s)
    sl_steps Hc
    sl_step Hc
    sl_regs q4 hq4
    rcarry hq4
    have hp := w_put (e := e) (Φ := Φ) (n := n - 8) (y := q4) (f := f) (s := (exec (bdArith op) e.i (bdS2 d e.i s)).2)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
    unfold GSpec gP at hp
    have e11 : (q4 11).setWidth 32 = encR 0x71 0 FT0 0 A3 0x53 := by first | (rw [r11]; decide) | (rw [h11]; decide)
    rw [e11] at hp
    clear e11
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %q4' %⟨hcl, -⟩ HW
    rcarry hcl
    sl_steps Hc
    sl_step Hc
    sl_regs q5 hq5
    rcarry hq5
    have hp := w_canonNan (e := e) (Φ := Φ) (n := n - 8) (y := q5) (f := f)
      (s := (exec (put (encR 0x71 0 FT0 0 A3 0x53)) e.i (exec (bdArith op) e.i (bdS2 d e.i s)).2).2) (r := A3)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by first | (rw [r11] <;> rfl) | (rw [h11] <;> rfl)) (by decide)
      (by simp only [exec_put, List.length_append, List.length_singleton]; omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %q5' %⟨hcl, -⟩ HW
    rcarry hcl
    sl_steps Hc
    all_goals try bv_omega
    sl_regs z7 hz7
    rcarry hz7
    have hc5 : GC e z7 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    have hret : Clobbers y z7 callerSaved := by rret
    have hWt : (exec (canonNan A3) e.i (exec (put (encR 0x71 0 FT0 0 A3 0x53)) e.i
        (exec (bdArith op) e.i (bdS2 d e.i s)).2).2).2.stype = s.stype := by
      rw [(tyK_canonNan e.i _).1]; simp only [exec_put]; rw [hAt, hSt]
    have hWl : (exec (canonNan A3) e.i (exec (put (encR 0x71 0 FT0 0 A3 0x53)) e.i
        (exec (bdArith op) e.i (bdS2 d e.i s)).2).2).2.buf.length ≤ s.buf.length + 51 := by
      rw [exec_canonNan, patchTo_len]; simp only [exec_put, List.length_append, List.length_singleton]; omega
    have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z7) (f := f) (rs := A3) (k := d - 2)
      (t := AT_DOUBLE) (s := (exec (canonNan A3) e.i (exec (put (encR 0x71 0 FT0 0 A3 0x53)) e.i
        (exec (bdArith op) e.i (bdS2 d e.i s)).2).2).2)
      (by omega) hn' hc5 (by rw [r11]; rfl) (by rw [r12]; try rfl) (by rw [r13]; rfl) (by decide) (by omega)
      (by rw [hWt]; omega) (by decide) (by omega)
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
      simp only [genBinopDouble, exec_bind, if_pos hA', FMV_X_D]; rfl) $$ HW))

def bdL : List Nat := [1, 2, 8, 9, 18, 19, 20, 21, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- The shared tail of `gen_binop_double` at `box_bool(j, A3)`: box, store as `AT_BOOL`, return. -/
theorem bd_boxTail {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r21 : z 21 = BitVec.ofNat 64 (d - 2)) (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 9 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do boxBool A3; storeStack A3 ((d - 2 : Nat) : Int) AT_BOOL) e.i T).2) :
    ⊢ gP e Φ -∗ (∀ y', ⌜Clobbers y y' callerSaved ∧ noRes (exec m e.i s).1 (y' 10)⌝ -∗ gW e n (y 2) (exec m e.i s).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      ptsN (y 2 - 64#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 64#64 + 8) (.own 1) rwPerm 8 (y 21) -∗
      ptsN (y 2 - 64#64 + 8 + 8) (.own 1) rwPerm 8 (y 20) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 19) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 8) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 1) -∗
      gW e (n - 8) (y 2 + 18446744073709551552#64) T -∗
      WP (AExpr.run ⟨1073803888#64, z, f⟩) {{ Φ }} := by
  unfold gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ K F0 F1 F2 F3 F4 F5 F6 F7 HW
  unfold bdL at hclT
  sl_steps Hc
  sl_step Hc
  sl_regs q hq
  rcarry hq
  have hp := w_boxBool (e := e) (Φ := Φ) (n := n - 8) (y := q) (f := f) (s := T) (r := A3)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [r11]; rfl) (by decide) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %q' %⟨hcl, -⟩ HW
  rcarry hcl
  have hBt : (exec (boxBool A3) e.i T).2.stype = T.stype := by simp [boxBool, OR, exec_put]
  have hBl : (exec (boxBool A3) e.i T).2.buf.length = T.buf.length + 1 := by simp [boxBool, OR, exec_put]
  sl_steps Hc
  sl_step Hc
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z7 hz7
  rcarry hz7
  have hc5 : GC e z7 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z7 callerSaved := by rret
  have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z7) (f := f) (rs := A3) (k := d - 2)
    (t := AT_BOOL) (s := (exec (boxBool A3) e.i T).2)
    (by omega) hn' hc5 (by rw [r11]; rfl) (by rw [r12]; try rfl) (by rw [r13]; rfl) (by decide) (by omega)
    (by rw [hBt]; omega) (by decide) (by omega)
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
  iapply gW_congr (by rfacts; try bv_omega) (by rw [hm]; simp only [exec_bind]) $$ HW

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- The shared fused tail of `gen_binop_double`: `jump_to_pc_unless(j, s2, A3, ZERO, s3)`. -/
theorem bd_jtpuTail {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {f3 t : Nat} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r18 : z 18 = BitVec.ofNat 64 f3) (r19 : z 19 = BitVec.ofNat 64 t) (hf3 : f3 < 8)
    (hl : T.buf.length + 2 < 2 ^ 28) (hF : T.fix.length + 1 < 2 ^ 28) (ht : t < e.i.fc.len)
    (hm : (exec m e.i s).2 = (exec (jumpToPcUnless f3 A3 ZERO t) e.i T).2) :
    ⊢ gP e Φ -∗ (∀ y', ⌜Clobbers y y' callerSaved ∧ noRes (exec m e.i s).1 (y' 10)⌝ -∗ gW e n (y 2) (exec m e.i s).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      ptsN (y 2 - 64#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 64#64 + 8) (.own 1) rwPerm 8 (y 21) -∗
      ptsN (y 2 - 64#64 + 8 + 8) (.own 1) rwPerm 8 (y 20) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 19) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 8) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 1) -∗
      gW e (n - 8) (y 2 + 18446744073709551552#64) T -∗
      WP (AExpr.run ⟨1073804000#64, z, f⟩) {{ Φ }} := by
  unfold gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ K F0 F1 F2 F3 F4 F5 F6 F7 HW
  unfold bdL at hclT
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z5 hz5
  rcarry hz5
  have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z5 callerSaved := by rret
  have hs := w_jtpu (e := e) (Φ := Φ) (n := n) (y := z5) (f := f) (rs1 := A3) (rs2 := ZERO) (t := t)
    (f3 := f3) (s := T) (by omega) hn' hc5 (by rw [r11]; try rfl) (by rw [r12]; rfl) (by rw [r13]; rfl)
    (by rw [r14]; try rfl) hf3 (by decide) (by decide) hl hF ht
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
  iapply gW_congr (by rfacts; try bv_omega) (by rw [hm]) $$ HW

theorem put_congr {w w' : BitVec 32} {i : JIn} {s : JS} (h : w = w') : exec (put w) i s = exec (put w') i s := by
  rw [h]

theorem bdCmp_facts (op : Nat) (i : JIn) (s : JS) :
    (exec (bdCmp op) i s).2.stype = s.stype ∧ (exec (bdCmp op) i s).2.buf.length = s.buf.length + 1 := by
  unfold bdCmp; repeat' split
  all_goals simp [FLT_D, FLE_D, FEQ_D, exec_put]

omit G in
theorem ldd_fix (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 40) :
    (exec (loadDouble fr (k : Int)) i s).2.fix = s.fix := by
  rw [exec_loadDouble fr k i s hn]
  generalize s.stype.getD k 0 = t
  by_cases hA : t = AT_INT
  · simp [ldRest, hA, exec_bind, SEXT_W, ADDIW, FCVT_D_W, exec_put]
  by_cases hB : t = AT_DOUBLE
  · subst hB; simp [ldRest, exec_bind, FMV_D_X, exec_put, AT_DOUBLE, AT_INT]
  rw [exec_ldRest_gen fr t i _ hA hB, patchTo_fix]
  simp only [ldS8, ldS5, deoptRes]; split <;> simp [patchTo_fix]

omit G in
theorem bdS2_fix {d : Nat} (i : JIn) (s : JS) (hd : i.fc.nlocals + d < 2 ^ 20) :
    (bdS2 d i s).fix = s.fix := by
  unfold bdS2; rw [ldd_fix _ _ _ _ (by omega), ldd_fix _ _ _ _ (by omega)]

omit G in
theorem bdCmp_fix (op : Nat) (i : JIn) (s : JS) : (exec (bdCmp op) i s).2.fix = s.fix := by
  unfold bdCmp; repeat' split
  all_goals simp [FLT_D, FLE_D, FEQ_D, exec_put]

set_option hygiene false in
macro "bd_prefix" : tactic => `(tactic| (
    unfold GSpec gP
    iintro #⟨Hc, HR, HΦ, Hfi⟩ HW K
    ihave ⟨%hloc, HW⟩ := gW_loc $$ HW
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
    have hp := w_loadDouble (e := e) (Φ := Φ) (n := n - 8) (y := z) (f := f) (s := s) (fr := FT0) (k := d - 2)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by first | (rw [r11]; rfl) | (rw [h11]; rfl)) (by first | (rw [r12, r21]) | (rw [h12, r21]) | (rw [h12]; exact sext_sub2 hd2 (by omega))) (by decide) (by omega) (by omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %y1 %⟨hcl, -⟩ HW
    rcarry hcl
    have ⟨hL1t, hL1l⟩ := ldd_facts FT0 (d - 2) e.i s (by omega) hloc
    sl_steps Hc
    sl_step Hc
    sl_regs z2 hz2
    rcarry hz2
    replace r12 : z2 12 = BitVec.ofNat 64 (d - 1) := by rw [r12]; exact sext_pred' (by omega) (by omega)
    have hp := w_loadDouble (e := e) (Φ := Φ) (n := n - 8) (y := z2) (f := f)
      (s := (exec (loadDouble FT0 ((d - 2 : Nat) : Int)) e.i s).2) (fr := FT1) (k := d - 1)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rw [r11]; rfl) r12 (by decide) (by rw [hL1t]; omega) (by omega) (by omega)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %y2 %⟨hcl, -⟩ HW
    rcarry hcl
    have ⟨hL2t, hL2l⟩ := ldd_facts FT1 (d - 1) e.i (exec (loadDouble FT0 ((d - 2 : Nat) : Int)) e.i s).2 (by omega)
      (pk_loc (pk_loadDouble _ _) e.i s hloc)
    have ⟨hSt, hSl⟩ := bdS2_facts (d := d) e.i s (by omega) hloc
    have h22 : y2 22 = y 22 := hclT 22 (by decide)))

set_option hygiene false in
macro "bd_prune" : tactic => `(tactic| (
    exfalso
    (try rw [r9] at hpc); (try rw [r20] at hpc); (try rw [r22] at hpc)
    first | bv_omega | (revert hpc; decide) | (simp [BitVec.slt, BitVec.toInt] at hpc; omega)))

set_option hygiene false in
macro "bd_walk" : tactic => `(tactic| (
    repeat' (sl_pc_notin 1073792208 1073803888 1073804000; sl_step Hc; try (sl_cases; all_goals try bd_prune))
    all_goals try bv_omega))

set_option hygiene false in
macro "bd_f3" : tactic => `(tactic| (
    by_cases ho35 : o = Sep.Op.JMP_IF_TRUE
    · rw [decide_eq_true ho35]; simp only [Sep.Op.JMP_IF_TRUE] at ho35; subst ho35; decide
    · rw [decide_eq_false ho35]; simp only [Sep.Op.JMP_IF_TRUE] at ho35
      simp only [BEQ, BNE, ne_eq, Bool.false_eq_true, not_false_eq_true, if_true, if_false, Bool.true_eq_false,
        not_true_eq_false]
      split <;> (first | rfl | bv_omega | (exfalso; bv_omega))))

set_option hygiene false in
macro "bd_cput" : tactic => `(tactic| (
    sl_regs q1 hq1
    rcarry hq1
    have hE : exec (put ((q1 11).setWidth 32)) e.i (bdS2 d e.i s) = exec (bdCmp op) e.i (bdS2 d e.i s) := by
      rw [r11]; unfold bdCmp FLT_D FLE_D FEQ_D
      (repeat' split) <;> first | (apply put_congr; decide) |
        (exfalso; simp only [Op.LT, Op.GT, Op.LE, Op.GE] at * <;> omega)
    have hp := w_put (e := e) (Φ := Φ) (n := n - 8) (y := q1) (f := f) (s := bdS2 d e.i s)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
    unfold GSpec gP at hp
    rw [hE] at hp
    clear hE
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) (show (exec (loadDouble FT1 ((d - 1 : Nat) : Int)) e.i
        (exec (loadDouble FT0 ((d - 2 : Nat) : Int)) e.i s).2).2 = bdS2 d e.i s from rfl) $$ HW
    iintro %q1' %⟨hcl, -⟩ HW
    rcarry hcl
    have ⟨hCt, hCl⟩ := bdCmp_facts op e.i (bdS2 d e.i s)))

set_option hygiene false in
macro "bd_xput" : tactic => `(tactic| (
    sl_regs q2 hq2
    rcarry hq2
    have hE : exec (put ((q2 11).setWidth 32)) e.i (exec (bdCmp op) e.i (bdS2 d e.i s)).2 =
        exec (XORI A3 A3 1) e.i (exec (bdCmp op) e.i (bdS2 d e.i s)).2 := by
      rw [r11]; apply put_congr; decide
    have hp := w_put (e := e) (Φ := Φ) (n := n - 8) (y := q2) (f := f) (s := (exec (bdCmp op) e.i (bdS2 d e.i s)).2)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
    unfold GSpec gP at hp
    rw [hE] at hp
    clear hE
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %q2' %⟨hcl, -⟩ HW
    rcarry hcl))

set_option hygiene false in
macro "bd_box " T:term : tactic => `(tactic| (
    sl_regs q9 hq9
    rcarry hq9
    iapply (bd_boxTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q9) (f := f) (s := s) (T := $T)
      (m := genBinopDouble op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) none) (by omega) hn' hsp0 (by unfold bdL; rret)
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) hd
      (by simp only [XORI, exec_put, hCt, hSt]; omega)
      (by simp only [XORI, exec_put, List.length_append, List.length_singleton, hCl]; omega)
      (by simp only [genBinopDouble, bdS2, exec_bind, if_neg hA]; simp [exec_bind, hX]))
      $$ [] K F0 F1 F2 F3 F4 F5 F6 F7 HW
    unfold gP; iframe Hc HR HΦ Hfi))

set_option hygiene false in
macro "bd_jt" : tactic => `(tactic| (
    sl_regs q9 hq9
    rcarry hq9
    iapply (bd_jtpuTail (e := e) (Φ := Φ) (n := n) (y := y) (z := q9) (f := f) (s := s)
      (T := (exec (bdCmp op) e.i (bdS2 d e.i s)).2) (t := t)
      (f3 := if decide (o = Sep.Op.JMP_IF_TRUE) ≠ decide (op = Op.NE ∨ op = Sep.Op.SNE) then BEQ else BNE)
      (m := genBinopDouble op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) (some (o, t))) (by omega) hn' hsp0
      (by unfold bdL; rret) (by assumption) (by assumption) (by assumption) (by assumption)
      (by rw [r18]; (first | rw [decide_eq_true hX] | rw [decide_eq_false hX]); bd_f3) (by assumption) (by split <;> decide)
      (by simp only [hCl]; omega) (by rw [bdCmp_fix, bdS2_fix _ _ hd]; omega) (by omega)
      (by simp only [genBinopDouble, bdS2, exec_bind, if_neg hA]))
      $$ [] K F0 F1 F2 F3 F4 F5 F6 F7 HW
    unfold gP; iframe Hc HR HΦ Hfi))

set_option hygiene false in
macro "bd_plain" : tactic => `(tactic| (
    have hX : ¬ (op = Op.NE ∨ op = Sep.Op.SNE) := by simp only [Op.NE, Sep.Op.SNE]; omega
    cases br with
    | none =>
      simp only [brOpV, brTgV] at h13 h14
      bd_prefix
      bd_walk
      all_goals (bd_cput; bd_walk)
      all_goals bd_box (exec (bdCmp op) e.i (bdS2 d e.i s)).2
    | some p =>
      obtain ⟨o, t⟩ := p
      simp only [brOpV, brTgV, brOk] at h13 h14 hbr
      bd_prefix
      bd_walk
      all_goals (bd_cput; bd_walk)
      all_goals bd_jt))

set_option hygiene false in
macro "bd_ne" : tactic => `(tactic| (
    have hX : (op = Op.NE ∨ op = Sep.Op.SNE) := by simp only [Op.NE, Sep.Op.SNE]; omega
    cases br with
    | none =>
      simp only [brOpV, brTgV] at h13 h14
      bd_prefix
      bd_walk
      all_goals (bd_cput; bd_walk)
      all_goals (bd_xput; bd_walk)
      all_goals bd_box (exec (XORI A3 A3 1) e.i (exec (bdCmp op) e.i (bdS2 d e.i s)).2).2
    | some p =>
      obtain ⟨o, t⟩ := p
      simp only [brOpV, brTgV, brOk] at h13 h14 hbr
      bd_prefix
      bd_walk
      all_goals (bd_cput; bd_walk)
      all_goals bd_jt))

end SafeJIT.Jit
