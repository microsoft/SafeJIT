import JuicySteak.Sep.Decode

/-!
# Decoding encoded instructions

`Instr.decode i.encode = some i` for symbolic fields, for every instruction the JIT emits.
-/

namespace JuicySteak.Proc

@[simp] theorem decode_addi (rd rs1 : BitVec 5) (imm : BitVec 12) :
    Instr.decode (Instr.addi rd rs1 imm).encode = some (.addi rd rs1 imm) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_add (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.add rd rs1 rs2).encode = some (.add rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_sub (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.sub rd rs1 rs2).encode = some (.sub rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_slt (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.slt rd rs1 rs2).encode = some (.slt rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_sltu (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.sltu rd rs1 rs2).encode = some (.sltu rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_xor (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.xor rd rs1 rs2).encode = some (.xor rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_or (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.or rd rs1 rs2).encode = some (.or rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_and (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.and rd rs1 rs2).encode = some (.and rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_addw (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.addw rd rs1 rs2).encode = some (.addw rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_subw (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.subw rd rs1 rs2).encode = some (.subw rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_sllw (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.sllw rd rs1 rs2).encode = some (.sllw rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_srlw (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.srlw rd rs1 rs2).encode = some (.srlw rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_sraw (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.sraw rd rs1 rs2).encode = some (.sraw rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_sltiu (rd rs1 : BitVec 5) (imm : BitVec 12) :
    Instr.decode (Instr.sltiu rd rs1 imm).encode = some (.sltiu rd rs1 imm) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_xori (rd rs1 : BitVec 5) (imm : BitVec 12) :
    Instr.decode (Instr.xori rd rs1 imm).encode = some (.xori rd rs1 imm) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_andi (rd rs1 : BitVec 5) (imm : BitVec 12) :
    Instr.decode (Instr.andi rd rs1 imm).encode = some (.andi rd rs1 imm) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_slli (rd rs1 : BitVec 5) (shamt : BitVec 6) :
    Instr.decode (Instr.slli rd rs1 shamt).encode = some (.slli rd rs1 shamt) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_srli (rd rs1 : BitVec 5) (shamt : BitVec 6) :
    Instr.decode (Instr.srli rd rs1 shamt).encode = some (.srli rd rs1 shamt) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_addiw (rd rs1 : BitVec 5) (imm : BitVec 12) :
    Instr.decode (Instr.addiw rd rs1 imm).encode = some (.addiw rd rs1 imm) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_lui (rd : BitVec 5) (imm : BitVec 20) :
    Instr.decode (Instr.lui rd imm).encode = some (.lui rd imm) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_beq (rs1 rs2 : BitVec 5) (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    Instr.decode (Instr.beq rs1 rs2 a b c d).encode = some (.beq rs1 rs2 a b c d) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_bne (rs1 rs2 : BitVec 5) (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    Instr.decode (Instr.bne rs1 rs2 a b c d).encode = some (.bne rs1 rs2 a b c d) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_blt (rs1 rs2 : BitVec 5) (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    Instr.decode (Instr.blt rs1 rs2 a b c d).encode = some (.blt rs1 rs2 a b c d) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_bge (rs1 rs2 : BitVec 5) (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    Instr.decode (Instr.bge rs1 rs2 a b c d).encode = some (.bge rs1 rs2 a b c d) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_bltu (rs1 rs2 : BitVec 5) (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    Instr.decode (Instr.bltu rs1 rs2 a b c d).encode = some (.bltu rs1 rs2 a b c d) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_bgeu (rs1 rs2 : BitVec 5) (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    Instr.decode (Instr.bgeu rs1 rs2 a b c d).encode = some (.bgeu rs1 rs2 a b c d) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_jal (rd : BitVec 5) (a : BitVec 1) (b : BitVec 10) (c : BitVec 1) (d : BitVec 8) :
    Instr.decode (Instr.jal rd a b c d).encode = some (.jal rd a b c d) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_jalr (rd rs1 : BitVec 5) (imm : BitVec 12) :
    Instr.decode (Instr.jalr rd rs1 imm).encode = some (.jalr rd rs1 imm) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_ld (rd rs1 : BitVec 5) (imm : BitVec 12) :
    Instr.decode (Instr.ld rd rs1 imm).encode = some (.ld rd rs1 imm) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_lwu (rd rs1 : BitVec 5) (imm : BitVec 12) :
    Instr.decode (Instr.lwu rd rs1 imm).encode = some (.lwu rd rs1 imm) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_sw (rs1 rs2 : BitVec 5) (a : BitVec 7) (b : BitVec 5) :
    Instr.decode (Instr.sw rs1 rs2 a b).encode = some (.sw rs1 rs2 a b) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_sd (rs1 rs2 : BitVec 5) (a : BitVec 7) (b : BitVec 5) :
    Instr.decode (Instr.sd rs1 rs2 a b).encode = some (.sd rs1 rs2 a b) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_mul (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.mul rd rs1 rs2).encode = some (.mul rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_div (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.div rd rs1 rs2).encode = some (.div rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_rem (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.rem rd rs1 rs2).encode = some (.rem rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_fadd_d (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.fadd_d rd rs1 rs2).encode = some (.fadd_d rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_fcvt_d_w (rd rs1 : BitVec 5) :
    Instr.decode (Instr.fcvt_d_w rd rs1).encode = some (.fcvt_d_w rd rs1) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_fdiv_d (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.fdiv_d rd rs1 rs2).encode = some (.fdiv_d rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_feq_d (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.feq_d rd rs1 rs2).encode = some (.feq_d rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_fle_d (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.fle_d rd rs1 rs2).encode = some (.fle_d rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_flt_d (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.flt_d rd rs1 rs2).encode = some (.flt_d rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_fmul_d (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.fmul_d rd rs1 rs2).encode = some (.fmul_d rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_fmv_d_x (rd rs1 : BitVec 5) :
    Instr.decode (Instr.fmv_d_x rd rs1).encode = some (.fmv_d_x rd rs1) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_fmv_x_d (rd rs1 : BitVec 5) :
    Instr.decode (Instr.fmv_x_d rd rs1).encode = some (.fmv_x_d rd rs1) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_fsgnjn_d (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.fsgnjn_d rd rs1 rs2).encode = some (.fsgnjn_d rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

@[simp] theorem decode_fsub_d (rd rs1 rs2 : BitVec 5) :
    Instr.decode (Instr.fsub_d rd rs1 rs2).encode = some (.fsub_d rd rs1 rs2) := by
  simp only [Instr.decode, Instr.encode]
  repeat (first | (rw [if_pos (by bv_decide)]) | (rw [if_neg (by bv_decide)]))
  congr 2 <;> bv_decide

end JuicySteak.Proc
