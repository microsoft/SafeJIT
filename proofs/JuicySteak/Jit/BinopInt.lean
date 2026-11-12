import JuicySteak.Jit.BinopCmp
import JuicySteak.Jit.BinopMd

/-! `gen_binop`: the integer path against the model. -/

namespace JuicySteak.Jit
open JuicySteak.Proc JuicySteak.Sep JuicySteak.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The integer path of `genBinop` after the operand guards. -/
def intTail (op : Nat) (branch : Option (Nat × Nat)) (ka : Int) : JM Unit := do
  let jumpWhen := branch.map (·.1) = some Sep.Op.JMP_IF_TRUE
  if isCompare op then
    let f3 := (compareCond op).1
    let x := if (compareCond op).2 then A1 else A0
    let y := if (compareCond op).2 then A0 else A1
    match branch with
    | some (_, target) =>
      jumpToPcUnless (if jumpWhen then f3 ^^^ 1 else f3) x y target
    | none =>
      if f3 = BLT then SLT A3 x y
      else if f3 = BGE then
        SLT A3 x y
        XORI A3 A3 1
      else
        XOR A3 x y
        if f3 = BEQ then SLTIU A3 A3 1 else SLTU A3 ZERO A3
      boxBool A3
      storeStack A3 ka AT_BOOL
  else
    genIntArith op
    boxInt A3
    storeStack A3 ka AT_INT

/-- How `gen_binop`'s `bop`/`tgt` arguments encode the fused branch. -/
def BrRel (branch : Option (Nat × Nat)) (bop : Int) (tgt : Nat) : Prop :=
  (branch = none ∧ bop = -1) ∨ (∃ b, branch = some (b, tgt) ∧ bop = b ∧ b < 2 ^ 31)

theorem int_LT (br : Option (Nat × Nat)) (bop : Int) (tgt k : Nat) (i : JIn) (s : JS) (hb : BrRel br bop tgt) :
    (exec (intTail 19 br k) i s).2 = if bop = -1 then sltS 0xb526b3#32 false k i s else
        (exec (jumpToPcUnless (if bop = 35 then 4 ^^^ 1 else 4) 10 11 tgt) i s).2 := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, hb⟩
  · simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE]
    simp only [sltS, exec_bind, SLT, XORI, XOR, SLTIU, SLTU, boxBool, OR, exec_put, A3, A0, A1, ZERO]
    rfl
  · have : ¬ (b : Int) = -1 := by omega
    simp only [this, if_false]
    simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE, Sep.Op.JMP_IF_TRUE]
    by_cases h35 : b = 35
    · subst h35; rfl
    · rw [if_neg h35, if_neg (by omega)]; rfl

theorem int_LE (br : Option (Nat × Nat)) (bop : Int) (tgt k : Nat) (i : JIn) (s : JS) (hb : BrRel br bop tgt) :
    (exec (intTail 20 br k) i s).2 = if bop = -1 then sltS 0xa5a6b3#32 true k i s else
        (exec (jumpToPcUnless (if bop = 35 then 5 ^^^ 1 else 5) 11 10 tgt) i s).2 := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, hb⟩
  · simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE]
    simp only [sltS, exec_bind, SLT, XORI, XOR, SLTIU, SLTU, boxBool, OR, exec_put, A3, A0, A1, ZERO]
    rfl
  · have : ¬ (b : Int) = -1 := by omega
    simp only [this, if_false]
    simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE, Sep.Op.JMP_IF_TRUE]
    by_cases h35 : b = 35
    · subst h35; rfl
    · rw [if_neg h35, if_neg (by omega)]; rfl

theorem int_GT (br : Option (Nat × Nat)) (bop : Int) (tgt k : Nat) (i : JIn) (s : JS) (hb : BrRel br bop tgt) :
    (exec (intTail 21 br k) i s).2 = if bop = -1 then sltS 0xa5a6b3#32 false k i s else
        (exec (jumpToPcUnless (if bop = 35 then 4 ^^^ 1 else 4) 11 10 tgt) i s).2 := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, hb⟩
  · simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE]
    simp only [sltS, exec_bind, SLT, XORI, XOR, SLTIU, SLTU, boxBool, OR, exec_put, A3, A0, A1, ZERO]
    rfl
  · have : ¬ (b : Int) = -1 := by omega
    simp only [this, if_false]
    simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE, Sep.Op.JMP_IF_TRUE]
    by_cases h35 : b = 35
    · subst h35; rfl
    · rw [if_neg h35, if_neg (by omega)]; rfl

theorem int_GE (br : Option (Nat × Nat)) (bop : Int) (tgt k : Nat) (i : JIn) (s : JS) (hb : BrRel br bop tgt) :
    (exec (intTail 22 br k) i s).2 = if bop = -1 then sltS 0xb526b3#32 true k i s else
        (exec (jumpToPcUnless (if bop = 35 then 5 ^^^ 1 else 5) 10 11 tgt) i s).2 := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, hb⟩
  · simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE]
    simp only [sltS, exec_bind, SLT, XORI, XOR, SLTIU, SLTU, boxBool, OR, exec_put, A3, A0, A1, ZERO]
    rfl
  · have : ¬ (b : Int) = -1 := by omega
    simp only [this, if_false]
    simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE, Sep.Op.JMP_IF_TRUE]
    by_cases h35 : b = 35
    · subst h35; rfl
    · rw [if_neg h35, if_neg (by omega)]; rfl

theorem int_EQ (br : Option (Nat × Nat)) (bop : Int) (tgt k : Nat) (i : JIn) (s : JS) (hb : BrRel br bop tgt) :
    (exec (intTail 23 br k) i s).2 = if bop = -1 then sltS 0x16b693#32 false k i (exec (put 0xb546b3#32) i s).2 else
        (exec (jumpToPcUnless (if bop = 35 then 0 ^^^ 1 else 0) 10 11 tgt) i s).2 := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, hb⟩
  · simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE]
    simp only [sltS, exec_bind, SLT, XORI, XOR, SLTIU, SLTU, boxBool, OR, exec_put, A3, A0, A1, ZERO]
    rfl
  · have : ¬ (b : Int) = -1 := by omega
    simp only [this, if_false]
    simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE, Sep.Op.JMP_IF_TRUE]
    by_cases h35 : b = 35
    · subst h35; rfl
    · rw [if_neg h35, if_neg (by omega)]; rfl

theorem int_NE (br : Option (Nat × Nat)) (bop : Int) (tgt k : Nat) (i : JIn) (s : JS) (hb : BrRel br bop tgt) :
    (exec (intTail 24 br k) i s).2 = if bop = -1 then sltS 0xd036b3#32 false k i (exec (put 0xb546b3#32) i s).2 else
        (exec (jumpToPcUnless (if bop = 35 then 1 ^^^ 1 else 1) 10 11 tgt) i s).2 := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, hb⟩
  · simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE]
    simp only [sltS, exec_bind, SLT, XORI, XOR, SLTIU, SLTU, boxBool, OR, exec_put, A3, A0, A1, ZERO]
    rfl
  · have : ¬ (b : Int) = -1 := by omega
    simp only [this, if_false]
    simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE, Sep.Op.JMP_IF_TRUE]
    by_cases h35 : b = 35
    · subst h35; rfl
    · rw [if_neg h35, if_neg (by omega)]; rfl

theorem int_SEQ (br : Option (Nat × Nat)) (bop : Int) (tgt k : Nat) (i : JIn) (s : JS) (hb : BrRel br bop tgt) :
    (exec (intTail 25 br k) i s).2 = if bop = -1 then sltS 0x16b693#32 false k i (exec (put 0xb546b3#32) i s).2 else
        (exec (jumpToPcUnless (if bop = 35 then 0 ^^^ 1 else 0) 10 11 tgt) i s).2 := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, hb⟩
  · simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE]
    simp only [sltS, exec_bind, SLT, XORI, XOR, SLTIU, SLTU, boxBool, OR, exec_put, A3, A0, A1, ZERO]
    rfl
  · have : ¬ (b : Int) = -1 := by omega
    simp only [this, if_false]
    simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE, Sep.Op.JMP_IF_TRUE]
    by_cases h35 : b = 35
    · subst h35; rfl
    · rw [if_neg h35, if_neg (by omega)]; rfl

theorem int_SNE (br : Option (Nat × Nat)) (bop : Int) (tgt k : Nat) (i : JIn) (s : JS) (hb : BrRel br bop tgt) :
    (exec (intTail 26 br k) i s).2 = if bop = -1 then sltS 0xd036b3#32 false k i (exec (put 0xb546b3#32) i s).2 else
        (exec (jumpToPcUnless (if bop = 35 then 1 ^^^ 1 else 1) 10 11 tgt) i s).2 := by
  rcases hb with ⟨rfl, rfl⟩ | ⟨b, rfl, rfl, hb⟩
  · simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE]
    simp only [sltS, exec_bind, SLT, XORI, XOR, SLTIU, SLTU, boxBool, OR, exec_put, A3, A0, A1, ZERO]
    rfl
  · have : ¬ (b : Int) = -1 := by omega
    simp only [this, if_false]
    simp [intTail, isCompare, compareCond, Op.LT, Op.LE, Op.GT, Op.GE, Op.EQ, Op.NE, Op.SEQ, Sep.Op.SNE,
      BGE, BLT, BEQ, BNE, Sep.Op.JMP_IF_TRUE]
    by_cases h35 : b = 35
    · subst h35; rfl
    · rw [if_neg h35, if_neg (by omega)]; rfl

theorem int_arith (op : Nat) (br : Option (Nat × Nat)) (k : Nat) (i : JIn) (s : JS)
    (h : op < 19 ∨ 26 < op) :
    (exec (intTail op br k) i s).2 = (exec (boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT) i
      (exec (genIntArith op) i s).2).2 := by
  have : isCompare op = false := by
    simp [isCompare, Op.LT, Sep.Op.SNE]; omega
  simp only [intTail, this, Bool.false_eq_true, if_false, exec_bind]

theorem ia_none (op : Nat) (h : op < 8 ∨ 18 < op) (i : JIn) (s : JS) :
    (exec (genIntArith op) i s).2 = s := by
  have h1 : ¬ op = 8 := by omega
  have h2 : ¬ op = 9 := by omega
  have h3 : ¬ op = 10 := by omega
  have h4 : ¬ op = 11 := by omega
  have h5 : ¬ op = 12 := by omega
  have h6 : ¬ op = 13 := by omega
  have h7 : ¬ op = 14 := by omega
  have h8 : ¬ op = 15 := by omega
  have h9 : ¬ op = 16 := by omega
  have h10 : ¬ op = 17 := by omega
  have h11 : ¬ op = 18 := by omega
  simp only [genIntArith, Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV, Op.MOD, Op.BAND, Op.BOR, Op.BXOR, Op.SHL, Op.SHR, Op.USHR, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, if_false]
  rfl

theorem ia_add (i : JIn) (s : JS) : (exec (genIntArith 8) i s).2 =
    (exec (deoptIf 1 12 13) i (exec (put 0xb506bb#32) i (exec (put 0xb50633#32) i s).2).2).2 := rfl
theorem ia_sub (i : JIn) (s : JS) : (exec (genIntArith 9) i s).2 =
    (exec (deoptIf 1 12 13) i (exec (put 0x40b506bb#32) i (exec (put 0x40b50633#32) i s).2).2).2 := rfl
theorem ia_and (i : JIn) (s : JS) : (exec (genIntArith 13) i s).2 = (exec (put 0xb576b3#32) i s).2 := rfl
theorem ia_or (i : JIn) (s : JS) : (exec (genIntArith 14) i s).2 = (exec (put 0xb566b3#32) i s).2 := rfl
theorem ia_xor (i : JIn) (s : JS) : (exec (genIntArith 15) i s).2 = (exec (put 0xb546b3#32) i s).2 := rfl
theorem ia_shl (i : JIn) (s : JS) : (exec (genIntArith 16) i s).2 = (exec (put 0xb516bb#32) i s).2 := rfl
theorem ia_shr (i : JIn) (s : JS) : (exec (genIntArith 17) i s).2 = (exec (put 0x40b556bb#32) i s).2 := rfl
theorem ia_ushr (i : JIn) (s : JS) : (exec (genIntArith 18) i s).2 =
    (exec (deoptIf 4 13 0) i (exec (put 0xb556bb#32) i s).2).2 := rfl
theorem ia_mod (i : JIn) (s : JS) : (exec (genIntArith 12) i s).2 =
    (exec (patchTo ((modS i s).buf.length - 1) (exec (deoptIf 4 10 0) i (modS i s)).2.buf.length) i
          (exec (deoptIf 4 10 0) i (modS i s)).2).2 := by
  rfl
theorem ia_mul (i : JIn) (s : JS) : (exec (genIntArith 10) i s).2 =
    (exec (patchTo ((mulS i s).buf.length - 1)
            (exec (deoptIf 4 5 0) i (exec (put 0xb562b3#32) i (mulS i s)).2).2.buf.length) i
          (exec (deoptIf 4 5 0) i (exec (put 0xb562b3#32) i (mulS i s)).2).2).2 := by
  rfl
theorem ia_div (i : JIn) (s : JS) : (exec (genIntArith 11) i s).2 =
    (exec (deoptIf 1 12 13) i (exec (put 0x6069b#32) i
          (exec (put 0x2b54633#32) i (divP i s)).2).2).2 := by
  rfl

/-- `gen_binop`'s jump table for the integer arithmetic ops `8..18`. -/
def giTgt (k : Nat) : BitVec 32 :=
  [&gen_binop+0x368, &gen_binop+0x368, &gen_binop+0x638, &gen_binop+0x5a8, &gen_binop+0x544, &gen_binop+0x530, &gen_binop+0x6e4, &gen_binop+0x6d0,
   &gen_binop+0x6f8, &gen_binop+0x51c, &gen_binop+0x6a8].getD k 0

/-- `gen_binop`'s jump table for the integer comparisons `19..25`. -/
def gcTgt (k : Nat) : BitVec 32 :=
  [&gen_binop+0x4dc, &gen_binop+0x508, &gen_binop+0x4c8, &gen_binop+0x49c, &gen_binop+0x430, &gen_binop+0x70c, &gen_binop+0x430].getD k 0

theorem giTgt_img : (postText.drop 7292).take (tblB giTgt 11).length = tblB giTgt 11 := by
  decide +kernel
theorem gcTgt_img : (postText.drop 7336).take (tblB gcTgt 7).length = tblB gcTgt 7 := by
  decide +kernel

theorem gi_bv0 : ∀ o : BitVec 64, o < 256#64 →
    ((0 : BitVec 64) + 7#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (o + 18446744073709551597#64)))) ↔ (o < 19#64 ∨ 26#64 < o)) ∧
    ((0 : BitVec 64) + 6#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (o + 18446744073709551597#64)))) ↔ (o < 19#64 ∨ 25#64 < o)) ∧
    ((0 : BitVec 64) + 10#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (o + 18446744073709551608#64)))) ↔ (o < 8#64 ∨ 18#64 < o)) := by
  intro o; bv_decide

theorem gi_bv (op : Nat) (hop : op < 256) :
    ((0 : BitVec 64) + 7#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op + 18446744073709551597#64)))) ↔ (op < 19 ∨ 26 < op)) ∧
    ((0 : BitVec 64) + 6#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op + 18446744073709551597#64)))) ↔ (op < 19 ∨ 25 < op)) ∧
    ((0 : BitVec 64) + 10#64 < BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.signExtend 64
      (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 op + 18446744073709551608#64)))) ↔ (op < 8 ∨ 18 < op)) := by
  obtain ⟨a, b, c⟩ := gi_bv0 (BitVec.ofNat 64 op) (by bv_omega)
  refine ⟨a.trans ?_, b.trans ?_, c.trans ?_⟩ <;> bv_omega

theorem gi_addr : ∀ t < 11, BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.ofNat 64 (t + 8) + 18446744073709551608#64)) <<< 32#6 >>> 30#6 + &rodata+0x1c78#64 =
    &rodata+0x1c78#64 + BitVec.ofNat 64 (4 * t) := by decide

theorem gi_al : ∀ t < 11, (&rodata+0x1c78#64 + BitVec.ofNat 64 (4 * t)).toNat % 4 = 0 := by decide

theorem gc_addr : ∀ t < 7, BitVec.signExtend 64 (BitVec.extractLsb' 0 32
    (BitVec.ofNat 64 (t + 19) + 18446744073709551597#64)) <<< 32#6 >>> 30#6 + &rodata+0x1ca4#64 =
    &rodata+0x1ca4#64 + BitVec.ofNat 64 (4 * t) := by decide

theorem gc_al : ∀ t < 7, (&rodata+0x1ca4#64 + BitVec.ofNat 64 (4 * t)).toNat % 4 = 0 := by decide

theorem BrRel.hb {br : Option (Nat × Nat)} {bop : Int} {tgt : Nat} (hb : BrRel br bop tgt) :
    bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31) := by
  rcases hb with ⟨-, rfl⟩ | ⟨b, -, rfl, hb⟩ <;> omega

variable [G : JuicyGS]

omit G in
theorem ls_facts (rd k : Nat) (hrd : rd < 32) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hnl : i.fc.nlocals ≤ 65535) :
    (exec (loadStack rd (k : Int)) i s).2.stype = s.stype ∧ (exec (loadStack rd (k : Int)) i s).2.fix = s.fix ∧
    (exec (loadStack rd (k : Int)) i s).2.buf.length ≤ s.buf.length + 13 := by
  refine ⟨?_, ?_, (loadStack_grows rd k (by simp [SmallK]; omega)).le i s hnl⟩ <;>
    rw [loadStack_exec, exec_LDX hrd (by decide : S1 < 32) _ (by omega) (by omega)]

omit G in
theorem gi_facts (r k : Nat) (i : JIn) (s : JS) (hnl : i.fc.nlocals ≤ 65535) :
    (exec (guardInt r (k : Int)) i s).2.stype.length = s.stype.length ∧
    (exec (guardInt r (k : Int)) i s).2.fix = s.fix ∧
    (exec (guardInt r (k : Int)) i s).2.buf.length ≤ s.buf.length + 4 := by
  refine ⟨?_, guardInt_fix r k i s, (guardInt_grows r k).le i s hnl⟩
  by_cases h : s.stype.getD k 0 = AT_INT
  · rw [(guardInt_types_triv h).1]
  · rw [(guardInt_types h).1, List.length_set]

/-- The state after the integer path's operand loads and guards. -/
def giS (k : Nat) (i : JIn) (s : JS) : JS :=
  (exec (guardInt 11 ((k + 1 : Nat) : Int)) i (exec (guardInt 10 (k : Int)) i
    (exec (loadStack 11 ((k + 1 : Nat) : Int)) i (exec (loadStack 10 (k : Int)) i s).2).2).2).2


set_option maxHeartbeats 8000000 in
/-- `40006110`: the integer path's dispatch on the opcode. -/
theorem gb_idisp {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt op : Nat} {br : Option (Nat × Nat)}
    (h : GbR x y k bop tgt) (h19 : y 19 = BitVec.ofNat 64 op) (hop : op < 256) (h9 : y 9 = 1#64)
    (hb : BrRel br bop tgt) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k < s.stype.length) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hl : s.buf.length + 22 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      □ bytesQ &rodata+0x1c78#64 .discard pm (tblB giTgt 11) -∗ □ bytesQ &rodata+0x1ca4#64 .discard pm (tblB gcTgt 7) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (intTail op br k) i s).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x288#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl #HT1 #HT2 HW Fr K
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_step Hc
  sl_cases hc
  · sl_step Hc
    sl_step Hc
    sl_cases he
    · have : op = 26 := by
        simp only [h19, h.r0, Classical.not_not, (gi_bv op hop).1, (gi_bv op hop).2.1] at hc he
        omega
      subst this
      sl_regs y1 hy1
      have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
      iapply gb_cNE (f := f) g1 (by subst hy1; simpa [updX] using h9) hb.hb
        (by subst hy1; simpa [updX] using h25) hsp hpm hj hfp ht hk hn (by omega) hF $$ Hc HR HΦ Hnl HW Fr
      rw [← int_SNE br bop tgt k i s hb]; iexact K
    · obtain ⟨t, htl, rfl⟩ : ∃ t, t < 7 ∧ op = t + 19 := by
        simp only [h19, h.r0, Classical.not_not, (gi_bv op hop).1, (gi_bv op hop).2.1] at hc he
        exact ⟨op - 19, by omega, by omega⟩
      iterate 5 sl_step Hc
      sl_regs v hv
      have hva : v 15 = &rodata+0x1ca4#64 + BitVec.ofNat 64 (4 * t) := by
        subst hv; sl_simp; rw [h19]; exact gc_addr t htl
      have hal : (v 15).toNat % 4 = 0 := by rw [hva]; exact gc_al t htl
      ihave ⟨Ht, -⟩ := tbl_rd gcTgt 7 t htl &rodata+0x1ca4#64 (v 15) hva $$ HT2
      iapply (wp_text_load 6774 (by decide) rfl (by exact (by decide : (&gen_binop+0x344#64 : BitVec 64) = textAddr 6774)) rfl
        ?ha ?haa (Or.inr (Or.inr (Or.inl rfl))) hal hpm) $$ Hc Ht
      case ha => simp only [Instr.access]; sl_simp; with_reducible rfl
      case haa => sl_simp
      iintro !> Ht %fl %m %hld
      sl_simp
      sl_simp at hld
      rw [hld, Option.getD_some]
      sl_step Hc
      have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show BitVec.signExtend 64 (gcTgt 0) &&& 18446744073709551614#64 = &gen_binop+0x4dc#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_cLT (f := f) g1 hb.hb (by subst hy1 hv; simpa [updX] using h25) hsp hpm hj hfp ht hk hn
          (by omega) hF $$ Hc HR HΦ Hnl HW Fr
        rw [← int_LT br bop tgt k i s hb]; iexact K
      · rw [show BitVec.signExtend 64 (gcTgt 1) &&& 18446744073709551614#64 = &gen_binop+0x508#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_cLE (f := f) g1 hb.hb (by subst hy1 hv; simpa [updX] using h25) hsp hpm hj hfp ht hk hn
          (by omega) hF $$ Hc HR HΦ Hnl HW Fr
        rw [← int_LE br bop tgt k i s hb]; iexact K
      · rw [show BitVec.signExtend 64 (gcTgt 2) &&& 18446744073709551614#64 = &gen_binop+0x4c8#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_cGT (f := f) g1 hb.hb (by subst hy1 hv; simpa [updX] using h25) hsp hpm hj hfp ht hk hn
          (by omega) hF $$ Hc HR HΦ Hnl HW Fr
        rw [← int_GT br bop tgt k i s hb]; iexact K
      · rw [show BitVec.signExtend 64 (gcTgt 3) &&& 18446744073709551614#64 = &gen_binop+0x49c#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_cGE (f := f) g1 hb.hb (by subst hy1 hv; simpa [updX] using h25) hsp hpm hj hfp ht hk hn
          (by omega) hF $$ Hc HR HΦ Hnl HW Fr
        rw [← int_GE br bop tgt k i s hb]; iexact K
      · rw [show BitVec.signExtend 64 (gcTgt 4) &&& 18446744073709551614#64 = &gen_binop+0x430#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_cEQ (f := f) g1 hb.hb (by subst hy1 hv; simpa [updX] using h25) hsp hpm hj hfp ht hk hn
          (by omega) hF $$ Hc HR HΦ Hnl HW Fr
        rw [← int_EQ br bop tgt k i s hb]; iexact K
      · rw [show BitVec.signExtend 64 (gcTgt 5) &&& 18446744073709551614#64 = &gen_binop+0x70c#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_cNE (f := f) g1 (by subst hy1 hv; simpa [updX] using h9) hb.hb (by subst hy1 hv; simpa [updX] using h25) hsp hpm hj hfp ht hk hn
          (by omega) hF $$ Hc HR HΦ Hnl HW Fr
        rw [← int_NE br bop tgt k i s hb]; iexact K
      · rw [show BitVec.signExtend 64 (gcTgt 6) &&& 18446744073709551614#64 = &gen_binop+0x430#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_cEQ (f := f) g1 hb.hb (by subst hy1 hv; simpa [updX] using h25) hsp hpm hj hfp ht hk hn
          (by omega) hF $$ Hc HR HΦ Hnl HW Fr
        rw [← int_SEQ br bop tgt k i s hb]; iexact K
  · sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_step Hc
    sl_cases hd
    · have hd' : op < 8 ∨ 18 < op := by
        simp only [h19, h.r0, Classical.not_not, (gi_bv op hop).1, (gi_bv op hop).2.2] at hc hd
        omega
      have hc' : op < 19 ∨ 26 < op := by
        simp only [h19, h.r0, Classical.not_not, (gi_bv op hop).1] at hc; exact hc
      sl_regs y1 hy1
      have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
      have e := int_arith op br k i s (by omega)
      rw [ia_none op hd' i s] at e
      iapply gb_boxInt (f := f) g1 hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
      rw [← e]; iexact K
    · obtain ⟨t, htl, rfl⟩ : ∃ t, t < 11 ∧ op = t + 8 := by
        simp only [h19, h.r0, Classical.not_not, (gi_bv op hop).1, (gi_bv op hop).2.2] at hc hd
        exact ⟨op - 8, by omega, by omega⟩
      iterate 5 sl_step Hc
      sl_regs v hv
      have hva : v 15 = &rodata+0x1c78#64 + BitVec.ofNat 64 (4 * t) := by
        subst hv; sl_simp; rw [h19]; exact gi_addr t htl
      have hal : (v 15).toNat % 4 = 0 := by rw [hva]; exact gi_al t htl
      ihave ⟨Ht, -⟩ := tbl_rd giTgt 11 t htl &rodata+0x1c78#64 (v 15) hva $$ HT1
      iapply (wp_text_load 6740 (by decide) rfl (by exact (by decide : (&gen_binop+0x2bc#64 : BitVec 64) = textAddr 6740)) rfl
        ?ha ?haa (Or.inr (Or.inr (Or.inl rfl))) hal hpm) $$ Hc Ht
      case ha => simp only [Instr.access]; sl_simp; with_reducible rfl
      case haa => sl_simp
      iintro !> Ht %fl %m %hld
      sl_simp
      sl_simp at hld
      rw [hld, Option.getD_some]
      sl_step Hc
      have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show BitVec.signExtend 64 (giTgt 0) &&& 18446744073709551614#64 = &gen_binop+0x368#64 by decide]
        sl_step Hc
        sl_step Hc
        sl_cases hq
        all_goals first
          | (exfalso; subst hv; simp [updX, h19, h.r0] at hq; done)
          | skip
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_op2 (f := f) g1 (Or.inl ⟨rfl, rfl, rfl⟩) hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_add, ← int_arith 8 br k i s (by omega)]; iexact K
      · rw [show BitVec.signExtend 64 (giTgt 1) &&& 18446744073709551614#64 = &gen_binop+0x368#64 by decide]
        sl_step Hc
        sl_step Hc
        sl_cases hq
        all_goals first
          | (exfalso; subst hv; simp [updX, h19, h.r0] at hq; done)
          | skip
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_op2 (f := f) g1 (Or.inr ⟨rfl, rfl, rfl⟩) hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_sub, ← int_arith 9 br k i s (by omega)]; iexact K
      · rw [show BitVec.signExtend 64 (giTgt 2) &&& 18446744073709551614#64 = &gen_binop+0x638#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_mul (f := f) g1 hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_mul, ← int_arith 10 br k i s (by omega)]; iexact K
      · rw [show BitVec.signExtend 64 (giTgt 3) &&& 18446744073709551614#64 = &gen_binop+0x5a8#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_div (f := f) g1 hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_div, ← int_arith 11 br k i s (by omega)]; iexact K
      · rw [show BitVec.signExtend 64 (giTgt 4) &&& 18446744073709551614#64 = &gen_binop+0x544#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_mod (f := f) g1 hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_mod, ← int_arith 12 br k i s (by omega)]; iexact K
      · rw [show BitVec.signExtend 64 (giTgt 5) &&& 18446744073709551614#64 = &gen_binop+0x530#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_op1 (f := f) g1 (Or.inl ⟨rfl, rfl⟩) hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_and, ← int_arith 13 br k i s (by omega)]; iexact K
      · rw [show BitVec.signExtend 64 (giTgt 6) &&& 18446744073709551614#64 = &gen_binop+0x6e4#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_op1 (f := f) g1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_or, ← int_arith 14 br k i s (by omega)]; iexact K
      · rw [show BitVec.signExtend 64 (giTgt 7) &&& 18446744073709551614#64 = &gen_binop+0x6d0#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_op1 (f := f) g1 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_xor, ← int_arith 15 br k i s (by omega)]; iexact K
      · rw [show BitVec.signExtend 64 (giTgt 8) &&& 18446744073709551614#64 = &gen_binop+0x6f8#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_op1 (f := f) g1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_shl, ← int_arith 16 br k i s (by omega)]; iexact K
      · rw [show BitVec.signExtend 64 (giTgt 9) &&& 18446744073709551614#64 = &gen_binop+0x51c#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_op1 (f := f) g1 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_shr, ← int_arith 17 br k i s (by omega)]; iexact K
      · rw [show BitVec.signExtend 64 (giTgt 10) &&& 18446744073709551614#64 = &gen_binop+0x6a8#64 by decide]
        sl_regs y1 hy1
        have g1 : GbR x y1 k bop tgt := by subst hy1 hv; gbr; exact h
        iapply gb_ushr (f := f) g1 hsp hpm hj hfp hk hn (by omega) $$ Hc HR HΦ Hnl HW Fr
        rw [← ia_ushr, ← int_arith 18 br k i s (by omega)]; iexact K

set_option maxHeartbeats 8000000 in
/-- `400060d0`: the integer path of `gen_binop`. -/
theorem gb_int {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt op : Nat} {br : Option (Nat × Nat)}
    (h : GbR x y k bop tgt) (h19 : y 19 = BitVec.ofNat 64 op) (hop : op < 256) (h9 : y 9 = 1#64)
    (hb : BrRel br bop tgt) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k + 1 < s.stype.length) (hn : i.fc.nlocals + k + 1 < 2 ^ 20)
    (hnl : i.fc.nlocals ≤ 65535) (hl : s.buf.length + 56 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      □ bytesQ &rodata+0x1c78#64 .discard pm (tblB giTgt 11) -∗ □ bytesQ &rodata+0x1ca4#64 .discard pm (tblB gcTgt 7) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (intTail op br k) i (giS k i s)).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x248#64, y, f⟩) {{ Φ }} := by
  iintro #Hc #HR #HΦ #Hnl #HT1 #HT2 HW Fr K
  obtain ⟨a1, a2, a3⟩ := ls_facts 10 k (by decide) i s (by omega) hnl
  generalize hS1 : (exec (loadStack 10 (k : Int)) i s).2 = S1 at a1 a2 a3
  obtain ⟨b1, b2, b3⟩ := ls_facts 11 (k + 1) (by decide) i S1 (by omega) hnl
  generalize hS2 : (exec (loadStack 11 ((k + 1 : Nat) : Int)) i S1).2 = S2 at b1 b2 b3
  obtain ⟨c1, c2, c3⟩ := gi_facts 10 k i S2 hnl
  generalize hS3 : (exec (guardInt 10 (k : Int)) i S2).2 = S3 at c1 c2 c3
  obtain ⟨d1, d2, d3⟩ := gi_facts 11 (k + 1) i S3 hnl
  have eS : giS k i s = (exec (guardInt 11 ((k + 1 : Nat) : Int)) i S3).2 := by
    rw [← hS3, ← hS2, ← hS1]; rfl
  rw [eS]
  iterate 4 sl_step Hc
  sl_regs y1 hy1
  have g1 : GbR x y1 k bop tgt := by subst hy1; gbr; exact h
  iapply g_lift (Q := S1) (P := &gen_binop+0x258#64) g1 $$ [] HW
  · iintro HW K
    rw [← hS1]
    iapply w_ldstack (i := i) (s := s) (j := x 10) (rd := 10) (k := k) g1.r0 g1.r3 (by rw [g1.r2]; bv_omega) hpm
      hj hfp (by subst hy1; simp [updX, h.r8]) (by subst hy1; simp [updX, h.r0]; try rfl)
      (by subst hy1; simp [updX, h.r21]) (by decide) (by omega) (by subst hy1; simp [updX]; try rfl) rfl (by omega)
      $$ Hc HR HΦ Hnl HW K
  iintro %y2 %g2 %e2 HW
  iterate 4 sl_step Hc
  sl_regs y3 hy3
  have g3 : GbR x y3 k bop tgt := by subst hy3; gbr; exact g2
  iapply g_lift (Q := S2) (P := &gen_binop+0x268#64) g3 $$ [] HW
  · iintro HW K
    rw [← hS2]
    iapply w_ldstack (i := i) (s := S1) (j := x 10) (rd := 11) (k := k + 1) g3.r0 g3.r3 (by rw [g3.r2]; bv_omega)
      hpm hj hfp (by subst hy3; simp [updX, g2.r8]) (by subst hy3; simp [updX, g2.r0]; try rfl)
      (by subst hy3; simp [updX, g2.r18]) (by decide) (by omega) (by subst hy3; simp [updX]; try rfl) rfl (by omega)
      $$ Hc HR HΦ Hnl HW K
  iintro %y4 %g4 %e4 HW
  iterate 4 sl_step Hc
  sl_regs y5 hy5
  have g5 : GbR x y5 k bop tgt := by subst hy5; gbr; exact g4
  iapply g_lift (Q := S3) (P := &gen_binop+0x278#64) g5 $$ [] HW
  · iintro HW K
    rw [← hS3]
    iapply w_gint (i := i) (s := S2) (j := x 10) (r := 10) (k := k) g5.r0 g5.r3 (by rw [g5.r2]; bv_omega)
      hpm hj (by subst hy5; simp [updX, g4.r8]) (by subst hy5; simp [updX, g4.r0]; try rfl)
      (by subst hy5; simp [updX, g4.r21]) (by decide) (by rw [b1, a1]; omega) (by subst hy5; simp [updX]; try rfl) rfl (by omega)
      $$ Hc HR HΦ HW K
  iintro %y6 %g6 %e6 HW
  iterate 4 sl_step Hc
  sl_regs y7 hy7
  have g7 : GbR x y7 k bop tgt := by subst hy7; gbr; exact g6
  iapply g_lift (Q := (exec (guardInt 11 ((k + 1 : Nat) : Int)) i S3).2) (P := &gen_binop+0x288#64) g7 $$ [] HW
  · iintro HW K
    iapply w_gint (i := i) (s := S3) (j := x 10) (r := 11) (k := k + 1) g7.r0 g7.r3 (by rw [g7.r2]; bv_omega)
      hpm hj (by subst hy7; simp [updX, g6.r8]) (by subst hy7; simp [updX, g6.r0]; try rfl)
      (by subst hy7; simp [updX, g6.r18]) (by decide) (by rw [c1, b1, a1]; omega) (by subst hy7; simp [updX]; try rfl) rfl (by omega)
      $$ Hc HR HΦ HW K
  iintro %y8 %g8 %e8 HW
  have keep : ∀ r, r ∉ callerSaved → r ∈ [9, 19, 25] → y8 r = y r := by
    intro r hr hm
    have q : ∀ r ∈ [9, 19, 25], r ∉ [1, 10, 11, 12] := by decide
    have q' := q r hm
    simp only [List.mem_cons, List.not_mem_nil, _root_.or_false, not_or] at q'
    obtain ⟨n1, n10, n11, n12⟩ := q'
    rw [e8 r hr, ← hy7]; simp [updX, n1, n10, n11, n12]
    rw [e6 r hr, ← hy5]; simp [updX, n1, n10, n11, n12]
    rw [e4 r hr, ← hy3]; simp [updX, n1, n10, n11, n12]
    rw [e2 r hr, ← hy1]; simp [updX, n1, n10, n11, n12]
  iapply gb_idisp (f := f) g8 (by rw [keep 19 (by decide) (by decide)]; exact h19) hop
    (by rw [keep 9 (by decide) (by decide)]; exact h9) hb (by rw [keep 25 (by decide) (by decide)]; exact h25)
    hsp hpm hj hfp ht (by rw [d1, c1, b1, a1]; omega) (by omega) (by omega) (by rw [d2, c2, b2, a2]; exact hF)
    $$ Hc HR HΦ Hnl HT1 HT2 HW Fr K

end JuicySteak.Jit
