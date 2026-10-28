/-
A decoder for the instruction words of `Instr`.

The instruction-level language (`Sep.Lang`) steps a fetched word `w` by the
instruction `i` with `Instr.decode w = some i` and `i.encode = w`.  Soundness
does not depend on `decode` being a correct decoder: a word it does not
decode is a stuck state, so the logic simply cannot prove safety there.
Program proofs discharge `decode i.encode = some i` for concrete words by
evaluation.
-/
import JuicySteak.Proc.ISA

namespace JuicySteak.Proc

/-- Decode an instruction word. -/
def Instr.decode (w : BitVec 32) : Option Instr :=
  let op := w.extractLsb' 0 7
  let rd := w.extractLsb' 7 5
  let f3 := w.extractLsb' 12 3
  let rs1 := w.extractLsb' 15 5
  let rs2 := w.extractLsb' 20 5
  let f7 := w.extractLsb' 25 7
  let i12 := w.extractLsb' 20 12
  let sA := w.extractLsb' 25 7
  let sB := w.extractLsb' 7 5
  if op = 0x13#7 then
    if f3 = 0 then some (.addi rd rs1 i12)
    else if f3 = 2 then some (.slti rd rs1 i12)
    else if f3 = 3 then some (.sltiu rd rs1 i12)
    else if f3 = 4 then some (.xori rd rs1 i12)
    else if f3 = 6 then (if h : rd ≠ 0 then some (.ori rd rs1 i12 h) else none)
    else if f3 = 7 then some (.andi rd rs1 i12)
    else if f3 = 1 then
      (if w.extractLsb' 26 6 = 0 then some (.slli rd rs1 (w.extractLsb' 20 6)) else none)
    else
      if w.extractLsb' 26 6 = 0 then some (.srli rd rs1 (w.extractLsb' 20 6))
      else if w.extractLsb' 26 6 = 0x10 then some (.srai rd rs1 (w.extractLsb' 20 6))
      else none
  else if op = 0x33#7 then
    if f7 = 0 then
      if f3 = 0 then some (.add rd rs1 rs2) else if f3 = 1 then some (.sll rd rs1 rs2)
      else if f3 = 2 then some (.slt rd rs1 rs2) else if f3 = 3 then some (.sltu rd rs1 rs2)
      else if f3 = 4 then some (.xor rd rs1 rs2) else if f3 = 5 then some (.srl rd rs1 rs2)
      else if f3 = 6 then some (.or rd rs1 rs2) else some (.and rd rs1 rs2)
    else if f7 = 0x20 then
      if f3 = 0 then some (.sub rd rs1 rs2) else if f3 = 5 then some (.sra rd rs1 rs2) else none
    else if f7 = 1 then
      if f3 = 0 then some (.mul rd rs1 rs2) else if f3 = 1 then some (.mulh rd rs1 rs2)
      else if f3 = 2 then some (.mulhsu rd rs1 rs2) else if f3 = 3 then some (.mulhu rd rs1 rs2)
      else if f3 = 4 then some (.div rd rs1 rs2) else if f3 = 5 then some (.divu rd rs1 rs2)
      else if f3 = 6 then some (.rem rd rs1 rs2) else some (.remu rd rs1 rs2)
    else none
  else if op = 0x3b#7 then
    if f7 = 0 then
      if f3 = 0 then some (.addw rd rs1 rs2) else if f3 = 1 then some (.sllw rd rs1 rs2)
      else if f3 = 5 then some (.srlw rd rs1 rs2) else none
    else if f7 = 0x20 then
      if f3 = 0 then some (.subw rd rs1 rs2) else if f3 = 5 then some (.sraw rd rs1 rs2) else none
    else if f7 = 1 then
      if f3 = 0 then some (.mulw rd rs1 rs2) else if f3 = 4 then some (.divw rd rs1 rs2)
      else if f3 = 5 then some (.divuw rd rs1 rs2) else if f3 = 6 then some (.remw rd rs1 rs2)
      else if f3 = 7 then some (.remuw rd rs1 rs2) else none
    else none
  else if op = 0x1b#7 then
    if f3 = 0 then some (.addiw rd rs1 i12)
    else if f3 = 1 then (if f7 = 0 then some (.slliw rd rs1 rs2) else none)
    else if f3 = 5 then
      (if f7 = 0 then some (.srliw rd rs1 rs2) else if f7 = 0x20 then some (.sraiw rd rs1 rs2) else none)
    else none
  else if op = 0x37#7 then some (.lui rd (w.extractLsb' 12 20))
  else if op = 0x17#7 then some (.auipc rd (w.extractLsb' 12 20))
  else if op = 0x63#7 then
    let a := w.extractLsb' 31 1
    let b := w.extractLsb' 25 6
    let c := w.extractLsb' 8 4
    let d := w.extractLsb' 7 1
    if f3 = 0 then some (.beq rs1 rs2 a b c d) else if f3 = 1 then some (.bne rs1 rs2 a b c d)
    else if f3 = 4 then some (.blt rs1 rs2 a b c d) else if f3 = 5 then some (.bge rs1 rs2 a b c d)
    else if f3 = 6 then some (.bltu rs1 rs2 a b c d) else if f3 = 7 then some (.bgeu rs1 rs2 a b c d)
    else none
  else if op = 0x6f#7 then
    some (.jal rd (w.extractLsb' 31 1) (w.extractLsb' 21 10) (w.extractLsb' 20 1) (w.extractLsb' 12 8))
  else if op = 0x67#7 then (if f3 = 0 then some (.jalr rd rs1 i12) else none)
  else if op = 0x03#7 then
    if f3 = 0 then some (.lb rd rs1 i12) else if f3 = 1 then some (.lh rd rs1 i12)
    else if f3 = 2 then some (.lw rd rs1 i12) else if f3 = 3 then some (.ld rd rs1 i12)
    else if f3 = 4 then some (.lbu rd rs1 i12) else if f3 = 5 then some (.lhu rd rs1 i12)
    else if f3 = 6 then some (.lwu rd rs1 i12) else none
  else if op = 0x23#7 then
    if f3 = 0 then some (.sb rs1 rs2 sA sB) else if f3 = 1 then some (.sh rs1 rs2 sA sB)
    else if f3 = 2 then some (.sw rs1 rs2 sA sB) else if f3 = 3 then some (.sd rs1 rs2 sA sB)
    else none
  else if op = 0x0f#7 then (if f3 = 1 then some (.fence_i rd rs1 i12) else none)
  else if op = 0x07#7 then (if f3 = 3 then some (.fld rd rs1 i12) else none)
  else if op = 0x27#7 then (if f3 = 3 then some (.fsd rs1 rs2 sA sB) else none)
  else if op = 0x43#7 then
    (if f3 = 7 ∧ w.extractLsb' 25 2 = 1 then some (.fmadd_d rd rs1 rs2 (w.extractLsb' 27 5)) else none)
  else if op = 0x73#7 then
    if f3 = 2 ∧ i12 = 1 ∧ rs1 = 0 then some (.frflags rd)
    else if f3 = 1 ∧ i12 = 1 then some (.fsflags rd rs1)
    else none
  else if op = 0x53#7 then
    if f7 = 0x01 then (if f3 = 7 then some (.fadd_d rd rs1 rs2) else none)
    else if f7 = 0x05 then (if f3 = 7 then some (.fsub_d rd rs1 rs2) else none)
    else if f7 = 0x09 then (if f3 = 7 then some (.fmul_d rd rs1 rs2) else none)
    else if f7 = 0x0d then (if f3 = 7 then some (.fdiv_d rd rs1 rs2) else none)
    else if f7 = 0x69 then
      if rs2 = 2 ∧ f3 = 7 then some (.fcvt_d_l rd rs1)
      else if rs2 = 3 ∧ f3 = 7 then some (.fcvt_d_lu rd rs1)
      else if rs2 = 0 ∧ f3 = 0 then some (.fcvt_d_w rd rs1)
      else if rs2 = 1 ∧ f3 = 0 then some (.fcvt_d_wu rd rs1)
      else none
    else if f7 = 0x61 then
      if rs2 = 0 ∧ f3 = 1 then some (.fcvt_w_d rd rs1)
      else if rs2 = 1 ∧ f3 = 1 then some (.fcvt_wu_d rd rs1)
      else none
    else if f7 = 0x51 then
      if f3 = 2 then some (.feq_d rd rs1 rs2) else if f3 = 0 then some (.fle_d rd rs1 rs2)
      else if f3 = 1 then some (.flt_d rd rs1 rs2) else none
    else if f7 = 0x79 then (if rs2 = 0 ∧ f3 = 0 then some (.fmv_d_x rd rs1) else none)
    else if f7 = 0x71 then (if rs2 = 0 ∧ f3 = 0 then some (.fmv_x_d rd rs1) else none)
    else if f7 = 0x11 then
      if f3 = 0 then some (.fsgnj_d rd rs1 rs2) else if f3 = 1 then some (.fsgnjn_d rd rs1 rs2)
      else if f3 = 2 then some (.fsgnjx_d rd rs1 rs2) else none
    else if f7 = 0x2d then (if rs2 = 0 ∧ f3 = 7 then some (.fsqrt_d rd rs1) else none)
    else none
  else none

end JuicySteak.Proc
