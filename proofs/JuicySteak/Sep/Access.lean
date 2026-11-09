/-
The memory access of each instruction, for the generic instruction rules.
-/
import JuicySteak.Sep.Lang

namespace JuicySteak.Sep
open JuicySteak.Proc JuicySteak.Image

/-- What an instruction does to memory. -/
inductive Access where
  | none
  | load (a : Addr) (n : Nat)
  | store (a : Addr) (n : Nat) (w : BitVec (8 * n))

/-- The memory access of `i` with registers `r`. -/
def _root_.JuicySteak.Proc.Instr.access : Instr → ARegs → Access
  | .lb _ rs1 imm, r | .lbu _ rs1 imm, r => .load (r.x rs1.toNat + imm.signExtend 64) 1
  | .lh _ rs1 imm, r | .lhu _ rs1 imm, r => .load (r.x rs1.toNat + imm.signExtend 64) 2
  | .lw _ rs1 imm, r | .lwu _ rs1 imm, r => .load (r.x rs1.toNat + imm.signExtend 64) 4
  | .ld _ rs1 imm, r | .fld _ rs1 imm, r => .load (r.x rs1.toNat + imm.signExtend 64) 8
  | .sb rs1 rs2 a b, r =>
    .store (r.x rs1.toNat + (a ++ b).signExtend 64) 1 ((r.x rs2.toNat).extractLsb' 0 8)
  | .sh rs1 rs2 a b, r =>
    .store (r.x rs1.toNat + (a ++ b).signExtend 64) 2 ((r.x rs2.toNat).extractLsb' 0 16)
  | .sw rs1 rs2 a b, r =>
    .store (r.x rs1.toNat + (a ++ b).signExtend 64) 4 ((r.x rs2.toNat).extractLsb' 0 32)
  | .sd rs1 rs2 a b, r => .store (r.x rs1.toNat + (a ++ b).signExtend 64) 8 (r.x rs2.toNat)
  | .fsd rs1 rs2 a b, r => .store (r.x rs1.toNat + (a ++ b).signExtend 64) 8 (r.f rs2.toNat)
  | _, _ => .none

/-- The kind of memory access of `i`: 0 none, 1 load, 2 store (for tactics). -/
def _root_.JuicySteak.Proc.Instr.accessKind : Instr → Nat
  | .lb .. | .lbu .. | .lh .. | .lhu .. | .lw .. | .lwu .. | .ld .. | .fld .. => 1
  | .sb .. | .sh .. | .sw .. | .sd .. | .fsd .. => 2
  | _ => 0

/-- The base register, signed offset and width of a memory access (for tactics). -/
def _root_.JuicySteak.Proc.Instr.memArg? : Instr → Option (Nat × Int × Nat)
  | .lb _ rs1 imm | .lbu _ rs1 imm => some (rs1.toNat, imm.toInt, 1)
  | .lh _ rs1 imm | .lhu _ rs1 imm => some (rs1.toNat, imm.toInt, 2)
  | .lw _ rs1 imm | .lwu _ rs1 imm => some (rs1.toNat, imm.toInt, 4)
  | .ld _ rs1 imm | .fld _ rs1 imm => some (rs1.toNat, imm.toInt, 8)
  | .sb rs1 _ a b => some (rs1.toNat, (a ++ b).toInt, 1)
  | .sh rs1 _ a b => some (rs1.toNat, (a ++ b).toInt, 2)
  | .sw rs1 _ a b => some (rs1.toNat, (a ++ b).toInt, 4)
  | .sd rs1 _ a b | .fsd rs1 _ a b => some (rs1.toNat, (a ++ b).toInt, 8)
  | _ => none

/-- Whether `i` may transfer control (a branch or jump; for tactics). -/
def _root_.JuicySteak.Proc.Instr.isCtrl : Instr → Bool
  | .beq .. | .bne .. | .blt .. | .bge .. | .bltu .. | .bgeu .. | .jal .. | .jalr .. => true
  | _ => false

theorem _root_.JuicySteak.Proc.Instr.access_none {i : Instr} {r : ARegs} (h : i.access r = .none) (m : AMem) (fl : BitVec 5) :
    i.PreA (r.st m) ∧ (i.next (r.st m) fl).mem = m.mem ∧ (i.next (r.st m) fl).os = m.os := by
  cases i <;> first | exact ⟨trivial, rfl, rfl⟩ | cases h

theorem _root_.JuicySteak.Proc.Instr.access_load {i : Instr} {r : ARegs} {a : Addr} {n : Nat} (h : i.access r = .load a n)
    (m : AMem) (fl : BitVec 5) :
    (DataAddr a n → (∃ v, m.mem.load a n = some v) → m.mem.readable a n → i.PreA (r.st m)) ∧
    (i.next (r.st m) fl).mem = m.mem ∧ (i.next (r.st m) fl).os = m.os := by
  cases i <;> first | (cases h; exact ⟨fun h1 h2 h3 => ⟨h1, h2, h3⟩, rfl, rfl⟩) | (cases h; done)

theorem _root_.JuicySteak.Proc.Instr.access_store {i : Instr} {r : ARegs} {a : Addr} {n : Nat} {w : BitVec (8 * n)}
    (h : i.access r = .store a n w) (m : AMem) (fl : BitVec 5) :
    (DataAddr a n → m.mem.readable a n → m.mem.writable a n → i.PreA (r.st m)) ∧
    i.next (r.st m) fl = ⟨r.pc + 4, r.x, r.f, m.mem.store a n w, m.os⟩ := by
  cases i <;> first | (cases h; exact ⟨fun h1 h2 h3 => ⟨h1, h2, h3⟩, rfl⟩) | (cases h; done)

end JuicySteak.Sep
