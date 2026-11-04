import JuicySteak.Jit.Model
import JuicySteak.Proc.ISA

/-!
# Decoding the JIT's instruction words

Each emitter of the JIT model `put`s the encoding of a specific `Proc.Instr` (for registers
`< 32`), and the patched branches and jumps are again encodings of branches and jumps. This
connects the code the model generates to the instruction semantics of `Proc.ISA`.

Proofs: rewrite the registers on the left into `(rg r).toNat`, generalize the fields to
bitvector variables and `bv_decide`.
-/

namespace JuicySteak.Jit
open JuicySteak.Proc

/-- The register `r` as an instruction field. -/
abbrev rg (r : Nat) : BitVec 5 := BitVec.ofNat 5 r

theorem toNat_rg {r : Nat} (h : r < 32) : (rg r).toNat = r := by
  simp only [rg, BitVec.toNat_ofNat]; omega

theorem ofInt12_shamt {sh : Int} (h : 0 ≤ sh ∧ sh < 64) :
    BitVec.ofInt 12 sh = (BitVec.ofInt 6 sh).setWidth 12 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth]
  omega

theorem ADD_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ADD rd a b = put (Instr.add (rg rd) (rg a) (rg b)).encode := by
  unfold ADD; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem SUB_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    SUB rd a b = put (Instr.sub (rg rd) (rg a) (rg b)).encode := by
  unfold SUB; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem SLT_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    SLT rd a b = put (Instr.slt (rg rd) (rg a) (rg b)).encode := by
  unfold SLT; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem SLTU_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    SLTU rd a b = put (Instr.sltu (rg rd) (rg a) (rg b)).encode := by
  unfold SLTU; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem XOR_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    XOR rd a b = put (Instr.xor (rg rd) (rg a) (rg b)).encode := by
  unfold XOR; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem OR_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    OR rd a b = put (Instr.or (rg rd) (rg a) (rg b)).encode := by
  unfold OR; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem AND_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    AND rd a b = put (Instr.and (rg rd) (rg a) (rg b)).encode := by
  unfold AND; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem MUL_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    MUL rd a b = put (Instr.mul (rg rd) (rg a) (rg b)).encode := by
  unfold MUL; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem DIV_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    DIV rd a b = put (Instr.div (rg rd) (rg a) (rg b)).encode := by
  unfold DIV; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem REM_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    REM rd a b = put (Instr.rem (rg rd) (rg a) (rg b)).encode := by
  unfold REM; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem ADDW_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    ADDW rd a b = put (Instr.addw (rg rd) (rg a) (rg b)).encode := by
  unfold ADDW; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem SUBW_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    SUBW rd a b = put (Instr.subw (rg rd) (rg a) (rg b)).encode := by
  unfold SUBW; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem SLLW_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    SLLW rd a b = put (Instr.sllw (rg rd) (rg a) (rg b)).encode := by
  unfold SLLW; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem SRLW_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    SRLW rd a b = put (Instr.srlw (rg rd) (rg a) (rg b)).encode := by
  unfold SRLW; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem SRAW_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    SRAW rd a b = put (Instr.sraw (rg rd) (rg a) (rg b)).encode := by
  unfold SRAW; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FADD_D_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    FADD_D rd a b = put (Instr.fadd_d (rg rd) (rg a) (rg b)).encode := by
  unfold FADD_D; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FSUB_D_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    FSUB_D rd a b = put (Instr.fsub_d (rg rd) (rg a) (rg b)).encode := by
  unfold FSUB_D; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FMUL_D_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    FMUL_D rd a b = put (Instr.fmul_d (rg rd) (rg a) (rg b)).encode := by
  unfold FMUL_D; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FDIV_D_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    FDIV_D rd a b = put (Instr.fdiv_d (rg rd) (rg a) (rg b)).encode := by
  unfold FDIV_D; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FLE_D_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    FLE_D rd a b = put (Instr.fle_d (rg rd) (rg a) (rg b)).encode := by
  unfold FLE_D; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FLT_D_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    FLT_D rd a b = put (Instr.flt_d (rg rd) (rg a) (rg b)).encode := by
  unfold FLT_D; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FEQ_D_eq {rd a b : Nat} (h1 : rd < 32) (h2 : a < 32) (h3 : b < 32) :
    FEQ_D rd a b = put (Instr.feq_d (rg rd) (rg a) (rg b)).encode := by
  unfold FEQ_D; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2, ← toNat_rg h3]
  generalize rg rd = x; generalize rg a = y; generalize rg b = z
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FNEG_D_eq {rd a : Nat} (h1 : rd < 32) (h2 : a < 32) :
    FNEG_D rd a = put (Instr.fsgnjn_d (rg rd) (rg a) (rg a)).encode := by
  unfold FNEG_D; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FCVT_D_W_eq {rd a : Nat} (h1 : rd < 32) (h2 : a < 32) :
    FCVT_D_W rd a = put (Instr.fcvt_d_w (rg rd) (rg a)).encode := by
  unfold FCVT_D_W; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FMV_X_D_eq {rd a : Nat} (h1 : rd < 32) (h2 : a < 32) :
    FMV_X_D rd a = put (Instr.fmv_x_d (rg rd) (rg a)).encode := by
  unfold FMV_X_D; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem FMV_D_X_eq {rd a : Nat} (h1 : rd < 32) (h2 : a < 32) :
    FMV_D_X rd a = put (Instr.fmv_d_x (rg rd) (rg a)).encode := by
  unfold FMV_D_X; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encR, BitVec.ofNat_toNat, Instr.encode]; congr 1; bv_decide

theorem ADDI_eq {rd a : Nat} (imm : Int) (h1 : rd < 32) (h2 : a < 32) :
    ADDI rd a imm = put (Instr.addi (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode := by
  unfold ADDI; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encI, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 12 imm = w
  congr 1; bv_decide

theorem SLTIU_eq {rd a : Nat} (imm : Int) (h1 : rd < 32) (h2 : a < 32) :
    SLTIU rd a imm = put (Instr.sltiu (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode := by
  unfold SLTIU; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encI, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 12 imm = w
  congr 1; bv_decide

theorem XORI_eq {rd a : Nat} (imm : Int) (h1 : rd < 32) (h2 : a < 32) :
    XORI rd a imm = put (Instr.xori (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode := by
  unfold XORI; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encI, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 12 imm = w
  congr 1; bv_decide

theorem ANDI_eq {rd a : Nat} (imm : Int) (h1 : rd < 32) (h2 : a < 32) :
    ANDI rd a imm = put (Instr.andi (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode := by
  unfold ANDI; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encI, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 12 imm = w
  congr 1; bv_decide

theorem ADDIW_eq {rd a : Nat} (imm : Int) (h1 : rd < 32) (h2 : a < 32) :
    ADDIW rd a imm = put (Instr.addiw (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode := by
  unfold ADDIW; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encI, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 12 imm = w
  congr 1; bv_decide

theorem LD_eq {rd a : Nat} (imm : Int) (h1 : rd < 32) (h2 : a < 32) :
    LD rd a imm = put (Instr.ld (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode := by
  unfold LD; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encI, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 12 imm = w
  congr 1; bv_decide

theorem LWU_eq {rd a : Nat} (imm : Int) (h1 : rd < 32) (h2 : a < 32) :
    LWU rd a imm = put (Instr.lwu (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode := by
  unfold LWU; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encI, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 12 imm = w
  congr 1; bv_decide

theorem JALR_eq {rd a : Nat} (imm : Int) (h1 : rd < 32) (h2 : a < 32) :
    JALR rd a imm = put (Instr.jalr (rg rd) (rg a) (BitVec.ofInt 12 imm)).encode := by
  unfold JALR; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encI, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 12 imm = w
  congr 1; bv_decide

theorem SEXT_W_eq {rd a : Nat} (h1 : rd < 32) (h2 : a < 32) :
    SEXT_W rd a = put (Instr.addiw (rg rd) (rg a) 0).encode := ADDIW_eq 0 h1 h2

theorem SLLI_eq {rd a : Nat} {sh : Int} (h1 : rd < 32) (h2 : a < 32) (h : 0 ≤ sh ∧ sh < 64) :
    SLLI rd a sh = put (Instr.slli (rg rd) (rg a) (BitVec.ofInt 6 sh)).encode := by
  unfold SLLI; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encI, BitVec.ofNat_toNat, Instr.encode, ofInt12_shamt h]
  generalize BitVec.ofInt 6 sh = w
  congr 1; bv_decide

theorem SRLI_eq {rd a : Nat} {sh : Int} (h1 : rd < 32) (h2 : a < 32) (h : 0 ≤ sh ∧ sh < 64) :
    SRLI rd a sh = put (Instr.srli (rg rd) (rg a) (BitVec.ofInt 6 sh)).encode := by
  unfold SRLI; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rd = x; generalize rg a = y
  simp only [encI, BitVec.ofNat_toNat, Instr.encode, ofInt12_shamt h]
  generalize BitVec.ofInt 6 sh = w
  congr 1; bv_decide

theorem SD_eq {rs base : Nat} (off : Int) (h1 : rs < 32) (h2 : base < 32) :
    SD rs base off = put (Instr.sd (rg base) (rg rs) ((BitVec.ofInt 12 off).extractLsb' 5 7)
      ((BitVec.ofInt 12 off).extractLsb' 0 5)).encode := by
  unfold SD; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rs = x; generalize rg base = y
  simp only [encS, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 12 off = w
  congr 1; bv_decide

theorem SW_eq {rs base : Nat} (off : Int) (h1 : rs < 32) (h2 : base < 32) :
    SW rs base off = put (Instr.sw (rg base) (rg rs) ((BitVec.ofInt 12 off).extractLsb' 5 7)
      ((BitVec.ofInt 12 off).extractLsb' 0 5)).encode := by
  unfold SW; conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rs = x; generalize rg base = y
  simp only [encS, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 12 off = w
  congr 1; bv_decide

theorem LUI_eq {rd : Nat} (imm : Int) (h1 : rd < 32) :
    LUI rd imm = put (Instr.lui (rg rd) (BitVec.ofInt 20 imm)).encode := by
  unfold LUI; conv => lhs; rw [← toNat_rg h1]
  generalize rg rd = x
  simp only [encU, BitVec.ofNat_toNat, Instr.encode]; generalize BitVec.ofInt 20 imm = w
  congr 1; bv_decide

/-! ## Branches and jumps -/

/-- The conditional branch with `funct3 = f3` and byte offset `off`. -/
def brInstr (f3 : Nat) (x y : BitVec 5) (off : Int) : Instr :=
  let b := BitVec.ofInt 13 off
  match f3 with
  | 0 => .beq x y (b.extractLsb' 12 1) (b.extractLsb' 5 6) (b.extractLsb' 1 4) (b.extractLsb' 11 1)
  | 1 => .bne x y (b.extractLsb' 12 1) (b.extractLsb' 5 6) (b.extractLsb' 1 4) (b.extractLsb' 11 1)
  | 4 => .blt x y (b.extractLsb' 12 1) (b.extractLsb' 5 6) (b.extractLsb' 1 4) (b.extractLsb' 11 1)
  | 5 => .bge x y (b.extractLsb' 12 1) (b.extractLsb' 5 6) (b.extractLsb' 1 4) (b.extractLsb' 11 1)
  | 6 => .bltu x y (b.extractLsb' 12 1) (b.extractLsb' 5 6) (b.extractLsb' 1 4) (b.extractLsb' 11 1)
  | _ => .bgeu x y (b.extractLsb' 12 1) (b.extractLsb' 5 6) (b.extractLsb' 1 4) (b.extractLsb' 11 1)

/-- The `funct3` of the branches. -/
def BrF3 (f3 : Nat) : Prop := f3 = 0 ∨ f3 = 1 ∨ f3 = 4 ∨ f3 = 5 ∨ f3 = 6 ∨ f3 = 7

theorem encB_eq {rs2 rs1 f3 : Nat} (off : Int) (h1 : rs2 < 32) (h2 : rs1 < 32) (hf : BrF3 f3) :
    encB off rs2 rs1 f3 = (brInstr f3 (rg rs1) (rg rs2) off).encode := by
  conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  generalize rg rs2 = y; generalize rg rs1 = x
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [encB, BitVec.ofNat_toNat, brInstr, Instr.encode]
    generalize BitVec.ofInt 13 off = w
    bv_decide

/-- The jump `jal rd, off`. -/
def jalInstr (x : BitVec 5) (off : Int) : Instr :=
  let b := BitVec.ofInt 21 off
  .jal x (b.extractLsb' 20 1) (b.extractLsb' 1 10) (b.extractLsb' 11 1) (b.extractLsb' 12 8)

theorem encJ_eq {rd : Nat} (off : Int) (h1 : rd < 32) :
    encJ off rd = (jalInstr (rg rd) off).encode := by
  conv => lhs; rw [← toNat_rg h1]
  generalize rg rd = x
  simp only [encJ, BitVec.ofNat_toNat, jalInstr, Instr.encode]
  generalize BitVec.ofInt 21 off = w
  bv_decide

/-- `patchTo` on a branch: same branch, new offset. -/
theorem encB_patch {rs2 rs1 f3 : Nat} (off off' : Int) (h1 : rs2 < 32) (h2 : rs1 < 32)
    (h3 : f3 < 8) :
    (encB off' rs2 rs1 f3 &&& 0x01fff07f ||| encB off 0 0 0 &&& ~~~0x7f) = encB off rs2 rs1 f3 := by
  conv => lhs; rw [← toNat_rg h1, ← toNat_rg h2]
  conv => rhs; rw [← toNat_rg h1, ← toNat_rg h2]
  have : f3 = (BitVec.ofNat 3 f3).toNat := by simp only [BitVec.toNat_ofNat]; omega
  rw [this]
  generalize rg rs2 = y; generalize rg rs1 = x; generalize BitVec.ofNat 3 f3 = f
  simp only [encB, BitVec.ofNat_toNat]
  generalize BitVec.ofInt 13 off = w; generalize BitVec.ofInt 13 off' = w'
  unfold W; bv_decide

/-- `patchTo` on a jump: same jump, new offset. -/
theorem encJ_patch {rd : Nat} (off off' : Int) (h1 : rd < 32) :
    (encJ off' rd &&& 0xfff ||| encJ off 0 &&& ~~~0xfff) = encJ off rd := by
  conv => lhs; rw [← toNat_rg h1]
  conv => rhs; rw [← toNat_rg h1]
  generalize rg rd = x
  simp only [encJ, BitVec.ofNat_toNat]
  generalize BitVec.ofInt 21 off = w; generalize BitVec.ofInt 21 off' = w'
  unfold W; bv_decide

/-- Branches and jumps are told apart by the opcode. -/
theorem encB_opc (off : Int) (rs2 rs1 f3 : Nat) : encB off rs2 rs1 f3 &&& 0x7f = 0x63 := by
  simp only [encB]; generalize BitVec.ofInt 13 off = w
  generalize BitVec.ofNat 32 rs2 = a; generalize BitVec.ofNat 32 rs1 = b
  generalize BitVec.ofNat 32 f3 = c
  unfold W; bv_decide

theorem encJ_opc (off : Int) (rd : Nat) : encJ off rd &&& 0x7f ≠ 0x63 := by
  simp only [encJ]; generalize BitVec.ofInt 21 off = w; generalize BitVec.ofNat 32 rd = a
  unfold W; bv_decide

end JuicySteak.Jit
