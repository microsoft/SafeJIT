import SafeJIT.RV.Jit.GBinopD

/-! Shared definitions, tails and segment lemmas for `gen_binop_int`. -/

set_option linter.unusedSimpArgs false

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def biIntTl (ka : Int) : JM Unit := do
  boxInt A3
  storeStack A3 ka AT_INT

def biBoolTl (ka : Int) : JM Unit := do
  boxBool A3
  storeStack A3 ka AT_BOOL

def biS4 (d : Nat) (i : JIn) (s : JS) : JS :=
  (exec (guardInt A1 ((d - 1 : Nat) : Int)) i (exec (guardInt A0 ((d - 2 : Nat) : Int)) i
    (exec (loadStack A1 ((d - 1 : Nat) : Int)) i (exec (loadStack A0 ((d - 2 : Nat) : Int)) i s).2).2).2).2


theorem gi_fix (r k : Nat) (i : JIn) (s : JS) : (exec (guardInt r (k : Int)) i s).2.fix = s.fix := by
  rw [guardInt_eq]; split
  · simp [SEXT_W, ADDIW, exec_put]
  · simp only [SEXT_W, ADDIW, exec_put, exec_gIntChk, refineRes, deoptRes]; split <;> rfl

theorem ls_loc {rd : Nat} {k : Int} (hrd : rd < 32) (i : JIn) (hk : SmallS i k) (s : JS) (h : PLocOk s) :
    PLocOk (exec (loadStack rd k) i s).2 := by
  rw [exec_loadStack hrd i hk]; exact h

theorem biS4_facts [EngineGS] [GDeps] {d : Nat} (i : JIn) (s : JS) (hd : i.fc.nlocals + d < 2 ^ 20)
    (hloc : PLocOk s) :
    (biS4 d i s).stype.length = s.stype.length ∧ (biS4 d i s).buf.length ≤ s.buf.length + 28 ∧
      (biS4 d i s).fix = s.fix := by
  have ⟨a1, a2⟩ := ls_facts (rd := A0) (k := d - 2) i s (by decide) (by omega) hloc
  have ⟨b1, b2⟩ := ls_facts (rd := A1) (k := d - 1) i (exec (loadStack A0 ((d - 2 : Nat) : Int)) i s).2 (by decide) (by omega)
    (ls_loc (by decide) i (by unfold SmallS; omega) s hloc)
  have ⟨c1, c2⟩ := gi_facts' A0 (d - 2) i
    (exec (loadStack A1 ((d - 1 : Nat) : Int)) i (exec (loadStack A0 ((d - 2 : Nat) : Int)) i s).2).2
  have ⟨d1, d2⟩ := gi_facts' A1 (d - 1) i (exec (guardInt A0 ((d - 2 : Nat) : Int)) i
    (exec (loadStack A1 ((d - 1 : Nat) : Int)) i (exec (loadStack A0 ((d - 2 : Nat) : Int)) i s).2).2).2
  refine ⟨?_, ?_, ?_⟩
  · unfold biS4; rw [d1, c1, b1, a1]
  · unfold biS4; omega
  · unfold biS4; rw [gi_fix, gi_fix, exec_loadStack (by decide) i (by unfold SmallS; omega),
      exec_loadStack (by decide) i (by unfold SmallS; omega)]

theorem xor1_lt8 {f : Nat} (h : f < 8) : f ^^^ 1 < 8 := by
  rcases (by omega : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 ∨ f = 7) with
    h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem seqz_iff {o : Nat} (ho : o < 256) :
    BitVec.ofNat 64 o + 18446744073709551581#64 < 1#64 ↔ o = Sep.Op.JMP_IF_TRUE := by
  rw [BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Sep.Op.JMP_IF_TRUE]
  rw [show (18446744073709551581#64).toNat = 18446744073709551581 from rfl,
    show (1#64).toNat = 1 from rfl]
  omega

theorem jw_bv {o f3 : Nat} (ho : o < 256) (hf : f3 < 8) :
    (if BitVec.ofNat 64 o + 18446744073709551581#64 < 1#64 then (1 : BitVec 64) else 0) ^^^ BitVec.ofNat 64 f3 =
      BitVec.ofNat 64 (if o = Sep.Op.JMP_IF_TRUE then f3 ^^^ 1 else f3) := by
  by_cases h : o = Sep.Op.JMP_IF_TRUE
  · rw [if_pos ((seqz_iff ho).2 h), if_pos h]
    rcases (by omega : f3 = 0 ∨ f3 = 1 ∨ f3 = 2 ∨ f3 = 3 ∨ f3 = 4 ∨ f3 = 5 ∨ f3 = 6 ∨ f3 = 7) with
      h | h | h | h | h | h | h | h <;> subst h <;> rfl
  · rw [if_neg (fun h' => h ((seqz_iff ho).1 h')), if_neg h]
    exact BitVec.zero_xor

def biCmpN (op : Nat) : JM Unit := do
  let f3 := (compareCond op).1
  let x := if (compareCond op).2 then A1 else A0
  let y := if (compareCond op).2 then A0 else A1
  if f3 = BLT then SLT A3 x y
  else if f3 = BGE then
    SLT A3 x y
    XORI A3 A3 1
  else
    XOR A3 x y
    if f3 = BEQ then SLTIU A3 A3 1 else SLTU A3 ZERO A3

def biBody (op : Nat) (ka : Int) (br : Option (Nat × Nat)) : JM Unit := do
  let jumpWhen := br.map (·.1) = some Sep.Op.JMP_IF_TRUE
  if isCompare op then
    let f3 := (compareCond op).1
    let x := if (compareCond op).2 then A1 else A0
    let y := if (compareCond op).2 then A0 else A1
    match br with
    | some (_, target) => jumpToPcUnless (if jumpWhen then f3 ^^^ 1 else f3) x y target
    | none =>
      biCmpN op
      biBoolTl ka
  else
    genIntArith op
    biIntTl ka

theorem biBody_add (ka : Int) (br : Option (Nat × Nat)) (i : JIn) (T : JS) :
    (exec (biBody 8 ka br) i T).2 = (exec (do ADD A2 A0 A1; ADDW A3 A0 A1; deoptIf BNE A2 A3; biIntTl ka) i T).2 := by
  simp only [biBody, genIntArith, isCompare, exec_bind]; rfl

theorem biBody_mul (ka : Int) (br : Option (Nat × Nat)) (i : JIn) (T : JS) :
    (exec (biBody 10 ka br) i T).2 = (exec (do MUL A2 A0 A1; SEXT_W A3 A2; deoptIf BNE A2 A3; let nz ← branchFwd BNE A3 ZERO; OR T0 A0 A1; deoptIf BLT T0 ZERO; patchHere nz; biIntTl ka) i T).2 := by
  simp only [biBody, genIntArith, isCompare, exec_bind]; rfl

theorem biBody_ltN (ka : Int) (i : JIn) (T : JS) :
    (exec (biBody 19 ka none) i T).2 = (exec (do SLT A3 A0 A1; biBoolTl ka) i T).2 := by
  simp only [biBody, biCmpN, isCompare, exec_bind]; rfl

theorem biBody_leS (ka : Int) (o t : Nat) (i : JIn) (T : JS) :
    (exec (biBody 20 ka (some (o, t))) i T).2 =
      (exec (jumpToPcUnless (if o = Sep.Op.JMP_IF_TRUE then BGE ^^^ 1 else BGE) A1 A0 t) i T).2 := by
  simp only [biBody, isCompare, exec_bind, Option.map_some, Option.some.injEq]; rfl

theorem biBody_dflt (op : Nat) (ka : Int) (br : Option (Nat × Nat)) (i : JIn) (T : JS)
    (h : ¬ (8 ≤ op ∧ op ≤ 26)) :
    (exec (biBody op ka br) i T).2 = (exec (biIntTl ka) i T).2 := by
  have h1 : isCompare op = false := by
    simp only [isCompare, Op.LT, Sep.Op.SNE, decide_eq_false_iff_not]; omega
  unfold biBody genIntArith
  simp only [h1, Bool.false_eq_true, if_false, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.MOD, Op.BAND, Op.BOR, Op.BXOR,
    Op.SHL, Op.SHR, Op.USHR]
  repeat rw [if_neg (by omega)]
  simp [exec_bind]

def genBinopInt (op : Nat) (ka kb : Int) (br : Option (Nat × Nat)) : JM Unit := do
  loadStack A0 ka
  loadStack A1 kb
  guardInt A0 ka
  guardInt A1 kb
  biBody op ka br

theorem genBinopInt_exec (op d : Nat) (br : Option (Nat × Nat)) (i : JIn) (s : JS) :
    (exec (genBinopInt op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br) i s).2 =
      (exec (biBody op ((d - 2 : Nat) : Int) br) i (biS4 d i s)).2 := by
  simp only [genBinopInt, exec_bind]; rfl

variable [G : EngineGS] [GDeps]

/-- The resources and continuation shared by every tail of `gen_binop_int` (frame of 8 slots). -/
def biTail (e : GEnv) (Φ : Byte → IP) (n : Nat) (y z f : Nat → BitVec 64) (s : JS) (m : JM Unit)
    (w0 : BitVec 64) (T : JS) (pc : Addr) : IP :=
  iprop(gP e Φ -∗ (∀ y', ⌜Clobbers y y' callerSaved ∧ noRes (exec m e.i s).1 (y' 10)⌝ -∗ gW e n (y 2) (exec m e.i s).2 -∗
        WP (AExpr.run ⟨y 1 &&& 18446744073709551614#64, y', f⟩) {{ Φ }}) -∗
      ptsN (y 2 - 64#64) (.own 1) rwPerm 8 w0 -∗ ptsN (y 2 - 64#64 + 8) (.own 1) rwPerm 8 (y 21) -∗
      ptsN (y 2 - 64#64 + 8 + 8) (.own 1) rwPerm 8 (y 20) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 19) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 18) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 9) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 8) -∗
      ptsN (y 2 - 64#64 + 8 + 8 + 8 + 8 + 8 + 8 + 8) (.own 1) rwPerm 8 (y 1) -∗
      gW e (n - 8) (y 2 + 18446744073709551552#64) T -∗
      WP (AExpr.run ⟨pc, z, f⟩) {{ Φ }})

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `box_bool(j, A3)` then the shared store/return at `+0x16c`. -/
theorem bi_boolTail {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 9 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (biBoolTl ((d - 2 : Nat) : Int)) e.i T).2) (hpc : pc = 1073802864#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  subst hpc
  unfold biTail gP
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
  iapply gW_congr (by rfacts; try bv_omega) (by rw [hm]; simp only [biBoolTl, exec_bind]) $$ HW

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `box_int(j, A3)` then the shared store/return at `+0x16c`. -/
theorem bi_intTail {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 11 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (biIntTl ((d - 2 : Nat) : Int)) e.i T).2) (hpc : pc = 1073802692#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  subst hpc
  unfold biTail gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ K F0 F1 F2 F3 F4 F5 F6 F7 HW
  unfold bdL at hclT
  sl_steps Hc
  sl_step Hc
  sl_regs q hq
  rcarry hq
  have hp := w_boxInt (e := e) (Φ := Φ) (n := n - 8) (y := q) (f := f) (s := T) (r := A3)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [r11]; rfl) (by decide) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %q' %⟨hcl, -⟩ HW
  rcarry hcl
  have hBt : (exec (boxInt A3) e.i T).2.stype = T.stype := by simp [boxInt, SLLI, SRLI, OR, exec_bind, exec_put]
  have hBl : (exec (boxInt A3) e.i T).2.buf.length = T.buf.length + 3 := by simp [boxInt, SLLI, SRLI, OR, exec_bind, exec_put]
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z7 hz7
  rcarry hz7
  have hc5 : GC e z7 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z7 callerSaved := by rret
  have hs := w_storeStack (e := e) (Φ := Φ) (n := n) (y := z7) (f := f) (rs := A3) (k := d - 2)
    (t := AT_INT) (s := (exec (boxInt A3) e.i T).2)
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
  iapply gW_congr (by rfacts; try bv_omega) (by rw [hm]; simp only [biIntTl, exec_bind]) $$ HW

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- The fused tail: `jump_to_pc_unless(j, jump_when ? f3 ^ 1 : f3, x, y, branch_target)`. -/
theorem bi_jtpuTail {e : GEnv} {Φ : Byte → IP} {n : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {f3 x yv o t : Nat} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r11 : z 11 = BitVec.ofNat 64 f3) (r12 : z 12 = BitVec.ofNat 64 x)
    (r13 : z 13 = BitVec.ofNat 64 yv) (r19 : z 19 = BitVec.ofNat 64 o) (r21 : z 21 = BitVec.ofNat 64 t)
    (hf3 : f3 < 8) (hx : x < 32) (hy : yv < 32) (ho : o < 256)
    (hl : T.buf.length + 2 < 2 ^ 28) (hF : T.fix.length + 1 < 2 ^ 28) (ht : t < e.i.fc.len)
    (hm : (exec m e.i s).2 = (exec (jumpToPcUnless (if o = Sep.Op.JMP_IF_TRUE then f3 ^^^ 1 else f3) x yv t) e.i T).2)
    (hpc : pc = 1073803388#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  subst hpc
  unfold biTail gP
  iintro #⟨Hc, HR, HΦ, Hfi⟩ K F0 F1 F2 F3 F4 F5 F6 F7 HW
  unfold bdL at hclT
  sl_steps Hc
  all_goals try bv_omega
  sl_regs z5 hz5
  rcarry hz5
  have hc5 : GC e z5 := ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
  have hret : Clobbers y z5 callerSaved := by rret
  have hs := w_jtpu (e := e) (Φ := Φ) (n := n) (y := z5) (f := f) (rs1 := x) (rs2 := yv) (t := t)
    (f3 := if o = Sep.Op.JMP_IF_TRUE then f3 ^^^ 1 else f3) (s := T) (by omega) hn' hc5 (by rw [r11]; exact jw_bv ho hf3) (by rw [r12]; try rfl) (by rw [r13]; try rfl)
    (by rw [r14]; try rfl) (by split; exact xor1_lt8 hf3; exact hf3) hx hy hl hF ht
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


set_option hygiene false in
macro "bi_seg_open" : tactic => `(tactic| (
    subst hpc
    unfold biTail gP
    iintro #⟨Hc, HR, HΦ, Hfi⟩ K F0 F1 F2 F3 F4 F5 F6 F7 HW
    unfold bdL at hclT))

set_option hygiene false in
macro "bi_seg_tail " t:term : tactic => `(tactic| (
    have ht := $t
    unfold biTail at ht
    iapply ht $$ [] K F0 F1 F2 F3 F4 F5 F6 F7 HW
    unfold gP; iframe Hc HR HΦ Hfi))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `+0x148`: `deopt_if(j, BNE, A2, A3)`, then box as int. -/
theorem bi_dne {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 12 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do deoptIf BNE A2 A3; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073802672#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  sl_steps Hc
  sl_step Hc
  sl_regs q hq
  rcarry hq
  have hp := w_deopt (e := e) (Φ := Φ) (n := n - 8) (y := q) (f := f) (s := T) (f3 := BNE) (rs1 := A2) (rs2 := A3)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [r11] <;> rfl) (by rw [r12] <;> rfl) (by rw [r13] <;> rfl) (by decide) (by decide) (by decide) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %q' %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hDt, hDl⟩ := dl_facts BNE A2 A3 e.i T
  bi_seg_tail (bi_intTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q') (f := f) (s := s) (pc := 1073802692#64)
    (T := (exec (deoptIf BNE A2 A3) e.i T).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by rw [hDt]; exact hds) (by omega) (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `+0x140`: `put(j, a1)`, then `+0x148`. -/
theorem bi_pdne {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {w : BitVec 32} {v : BitVec 64} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r11 : z 11 = v) (hw : v.setWidth 32 = w)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 13 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do put w; deoptIf BNE A2 A3; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073802664#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  sl_steps Hc
  sl_step Hc
  sl_regs q hq
  rcarry hq
  have hp := w_put (e := e) (Φ := Φ) (n := n - 8) (y := q) (f := f) (s := T)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
  unfold GSpec gP at hp
  have e11 : (q 11).setWidth 32 = w := by rw [r11]; exact hw
  rw [e11] at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %q' %⟨hcl, -⟩ HW
  rcarry hcl
  bi_seg_tail (bi_dne (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q') (f := f) (s := s) (pc := 1073802672#64)
    (T := (exec (put w) e.i T).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [exec_put]; exact hds) (by simp only [exec_put, List.length_append, List.length_singleton]; omega)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `+0x200`: `put(j, a1)`, then box as bool. -/
theorem bi_pbool {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {w : BitVec 32} {v : BitVec 64} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r11 : z 11 = v) (hw : v.setWidth 32 = w)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 10 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do put w; biBoolTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073802856#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  sl_steps Hc
  sl_step Hc
  sl_regs q hq
  rcarry hq
  have hp := w_put (e := e) (Φ := Φ) (n := n - 8) (y := q) (f := f) (s := T)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
  unfold GSpec gP at hp
  have e11 : (q 11).setWidth 32 = w := by rw [r11]; exact hw
  rw [e11] at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %q' %⟨hcl, -⟩ HW
  rcarry hcl
  bi_seg_tail (bi_boolTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q') (f := f) (s := s) (pc := 1073802864#64)
    (T := (exec (put w) e.i T).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [exec_put]; exact hds) (by simp only [exec_put, List.length_append, List.length_singleton]; omega)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `+0x3a8`: `put(j, a1); XORI(j, A3, A3, 1)`, then box as bool. -/
theorem bi_pxbool {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {w : BitVec 32} {v : BitVec 64} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r11 : z 11 = v) (hw : v.setWidth 32 = w)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 11 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do put w; XORI A3 A3 1; biBoolTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073803280#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  sl_steps Hc
  sl_step Hc
  sl_regs q hq
  rcarry hq
  have hp := w_put (e := e) (Φ := Φ) (n := n - 8) (y := q) (f := f) (s := T)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by omega)
  unfold GSpec gP at hp
  have e11 : (q 11).setWidth 32 = w := by rw [r11]; exact hw
  rw [e11] at hp
  clear e11
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %q' %⟨hcl, -⟩ HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs q2 hq2
  rcarry hq2
  have hp := w_put (e := e) (Φ := Φ) (n := n - 8) (y := q2) (f := f) (s := (exec (put w) e.i T).2)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by simp only [exec_put, List.length_append, List.length_singleton]; omega)
  unfold GSpec gP at hp
  have hE : exec (put ((q2 11).setWidth 32)) e.i (exec (put w) e.i T).2 =
      exec (XORI A3 A3 1) e.i (exec (put w) e.i T).2 := by
    rw [r11]; apply put_congr; decide
  rw [hE] at hp
  clear hE
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %q2' %⟨hcl, -⟩ HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_boolTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802864#64)
    (T := (exec (XORI A3 A3 1) e.i (exec (put w) e.i T).2).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [XORI, exec_put]; exact hds) (by simp only [XORI, exec_put, List.length_append, List.length_singleton]; omega)
    (by rw [hm]; simp only [exec_bind]) rfl)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
/-- `+0x288`: `deopt_if(j, BLT, r, ZERO); patch_to(j, nz, len)`, then box as int. -/
theorem bi_patch {e : GEnv} {Φ : Byte → IP} {n d : Nat} {y z f : Nat → BitVec 64} {s T : JS} {m : JM Unit}
    {w0 : BitVec 64} {pc : Addr} {r nz : Nat} (hn : 54 ≤ n) (hn' : n < 2 ^ 60) (hsp0 : (y 2).toNat % 16 = 0)
    (hclT : Clobbers y z bdL) (r0 : z 0 = 0) (r3 : z 3 = gpAddr) (r2 : z 2 = y 2 + 18446744073709551552#64)
    (r8 : z 8 = e.j) (r20 : z 20 = BitVec.ofNat 64 (d - 2)) (r9 : z 9 = BitVec.ofNat 64 nz)
    (r10 : z 10 = e.j) (r11 : z 11 = BitVec.ofNat 64 BLT) (r12 : z 12 = BitVec.ofNat 64 r) (r13 : z 13 = BitVec.ofNat 64 ZERO)
    (hr : r < 32) (hnz : nz < T.buf.length)
    (hd : e.i.fc.nlocals + d < 2 ^ 20)
    (hds : d - 2 < T.stype.length) (hl : T.buf.length + 12 < 2 ^ 28)
    (hm : (exec m e.i s).2 = (exec (do deoptIf BLT r ZERO; patchHere nz; biIntTl ((d - 2 : Nat) : Int)) e.i T).2)
    (hpc : pc = 1073802992#64) :
    ⊢ biTail e Φ n y z f s m w0 T pc := by
  bi_seg_open
  sl_step Hc
  sl_regs q hq
  rcarry hq
  have hp := w_deopt (e := e) (Φ := Φ) (n := n - 8) (y := q) (f := f) (s := T) (f3 := BLT) (rs1 := r) (rs2 := ZERO)
    (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
    (by rw [r11]) (by rw [r12]) (by rw [r13]) (by decide) hr (by decide) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %q' %⟨hcl, -⟩ HW
  rcarry hcl
  have ⟨hDt, hDl⟩ := dl_facts BLT r ZERO e.i T
  have hDg : T.buf.length ≤ (exec (deoptIf BLT r ZERO) e.i T).2.buf.length := by
    rw [exec_deoptIf']; exact deoptRes_buf_len_ge ..
  ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
  have hj := e.hj
  rw [← r8] at hj ⊢
  sl_steps Hc
  all_goals try bv_omega
  sl_step Hc
  sl_regs q2 hq2
  rcarry hq2
  ihave HW := HWk $$ Hlen
  generalize hT1 : (exec (deoptIf BLT r ZERO) e.i T).2 = T1 at *
  have h12' : q2 12 = BitVec.ofNat 64 T1.buf.length := by
    rw [r12]; exact sext_ofNat (by omega)
  have hp := w_patch (e := e) (Φ := Φ) (n := n - 8) (f := f) (s := T1) (at_ := nz) (t := T1.buf.length)
    (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by rw [r11]) h12' (by omega) (by omega)
  unfold GSpec gP at hp
  iapply hp $$ [] [HW]
  · iframe Hc HR HΦ Hfi
  · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
  iintro %q2' %⟨hcl, -⟩ HW
  rcarry hcl
  sl_steps Hc
  sl_step Hc
  sl_regs q3 hq3
  rcarry hq3
  bi_seg_tail (bi_intTail (e := e) (Φ := Φ) (n := n) (d := d) (y := y) (z := q3) (f := f) (s := s) (pc := 1073802692#64)
    (T := (exec (patchTo nz T1.buf.length) e.i T1).2) (m := m) (w0 := w0) (by omega) hn' hsp0 hclT r0 r3 r2 r8 r20 hd
    (by simp only [exec_patchTo]; rw [hDt]; exact hds) (by rw [patchTo_len]; omega)
    (by rw [hm, ← hT1]; simp only [exec_bind, exec_patchHere]) rfl)

set_option hygiene false in
macro "bi_len" : tactic => `(tactic| (
    simp only [exec_put, ADD, SUB, ADDW, SUBW, MUL, ADDIW, SEXT_W, REM, DIV, OR, AND, XOR, SLLW, SRAW, SRLW, SLT, SLTU, SLTIU, XORI, List.length_append, List.length_singleton] at *; omega))

set_option hygiene false in
macro "bi_deopt " T:term "," f3:term "," a:term "," b:term : tactic => `(tactic| (
    (try sl_steps Hc)
    sl_step Hc
    sl_regs q hq
    rcarry hq
    have hp := w_deopt (e := e) (Φ := Φ) (n := n - 8) (y := q) (f := f) (s := $T) (f3 := $f3) (rs1 := $a) (rs2 := $b)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩
      (by rw [r11] <;> rfl) (by rw [r12] <;> rfl) (by rw [r13] <;> rfl) (by decide) (by decide) (by decide) (by bi_len)
    unfold GSpec gP at hp
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %q' %⟨hcl, -⟩ HW
    clear hp
    rcarry hcl
    have ⟨hDt, hDl⟩ := dl_facts $f3 $a $b e.i $T
    have hDg : ($T).buf.length ≤ (exec (deoptIf $f3 $a $b) e.i $T).2.buf.length := by
      rw [exec_deoptIf']; exact deoptRes_buf_len_ge ..))

set_option hygiene false in
macro "bi_lw" : tactic => `(tactic| (
    ihave ⟨Hlen, HWk⟩ := gW_len $$ HW
    have hj := e.hj
    rw [← r8] at hj ⊢
    sl_steps Hc
    all_goals try bv_omega
    ihave HW := HWk $$ Hlen))

set_option hygiene false in
macro "bi_put " T:term "," I:term : tactic => `(tactic| (
    (try sl_steps Hc)
    sl_step Hc
    sl_regs q hq
    rcarry hq
    have hp := w_put (e := e) (Φ := Φ) (n := n - 8) (y := q) (f := f) (s := $T)
      (by omega) (by omega) ⟨by assumption, by assumption, by rfacts; bv_omega, by assumption⟩ (by bi_len)
    unfold GSpec gP at hp
    have hE : exec (put ((q 11).setWidth 32)) e.i $T = exec $I e.i $T := by
      rw [r11]; (try simp only [ADD, SUB, ADDW, SUBW, MUL, ADDIW, SEXT_W, REM, DIV, OR, AND, XOR, SLLW, SRAW,
        SRLW, SLT, SLTU, SLTIU, XORI]); apply put_congr; decide
    rw [hE] at hp
    clear hE
    iapply hp $$ [] [HW]
    · iframe Hc HR HΦ Hfi
    · iapply gW_congr (by rfacts; try bv_omega) rfl $$ HW
    iintro %q' %⟨hcl, -⟩ HW
    clear hp
    rcarry hcl))

set_option hygiene false in
macro "bi_prune" : tactic => `(tactic| (
    exfalso
    rw [r19] at hpc
    first | (revert hpc; decide) | bv_omega | (simp [BitVec.slt, BitVec.toInt] at hpc; omega)))

set_option hygiene false in
macro "bi_br" : tactic => `(tactic| (
    (try sl_steps Hc)
    sl_step Hc
    sl_cases
    all_goals try bi_prune))

end SafeJIT.Jit
