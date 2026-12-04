import SafeJIT.X86.BridgeAluBase
import SafeJIT.X86.BridgeCcBase
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

/-! Group-1 ALU with an immediate on a byte register (`80 /n ib`), and the accumulator short forms (`3C`, `3D`, `05`). -/

set_option maxHeartbeats 0 in
/-- `80 /7 ib` with `mod = 11`: `cmp r/m8, imm8` (registers 0-3 only: without REX, 4-7 are `AH`..`BH`); only flags change. -/
theorem cycle_cmp_r8_imm8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 3 5 = 31#5) (hm : b.extractLsb' 2 1 = 0#1) (i : BitVec 8) :
    let m := (b.extractLsb' 0 3).toNat
    let a := gpr8 f m
    let c := i.signExtend 8
    let v := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧ f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x80#8, .read (.AK_ifetch ()) (pc + 1) 1 b, .read (.AK_ifetch ()) (pc + 2) 1 i]) orc
      [⟨1, 0x80#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a c v
  unfold TextPC at htx
  cases h
  have hcmp : (Functions.group1_op (b.extractLsb' 3 3).toNat == .ALU_CMP) = true := by rw [show b.extractLsb' 3 3 = 7#3 by bv_decide]; rfl
  twalk
  all_goals try (simp only [hcmp] at *; done)
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, gpr8, gprAt, m, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `REX 80 /7 ib` with `mod = 11`: `cmp r/m8, imm8` (`REX.W = 0`, any `REX.B`); only flags change. -/
theorem cycle_cmp_r8_imm8_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (hb : b.extractLsb' 3 5 = 31#5) (i : BitVec 8) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := gpr8 f m
    let c := i.signExtend 8
    let v := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧ f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x80#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 i]) orc
      [⟨1, x⟩, ⟨1, 0x80#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a c v
  unfold TextPC at htx
  cases h
  have hcmp : (Functions.group1_op (b.extractLsb' 3 3).toNat == .ALU_CMP) = true := by rw [show b.extractLsb' 3 3 = 7#3 by bv_decide]; rfl
  twalk
  all_goals try (simp only [hcmp] at *; done)
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, gpr8, gprAt, m, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `REX 80 /1 ib` with `mod = 11`: `or r/m8, imm8` (`REX.W = 0`, any `REX.B`). -/
theorem cycle_or_r8_imm8_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x b : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (hb : b.extractLsb' 3 5 = 25#5) (i : BitVec 8) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let a := gpr8 f m
    let c := i.signExtend 8
    let v := a ||| c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = (f .GPR).set! m ((gprAt f m &&& ~~~0xff#64) ||| v.setWidth 64) ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = 0 ∧ f' .OF = 0 ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x80#8, .read (.AK_ifetch ()) (pc + 2) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 i]) orc
      [⟨1, x⟩, ⟨1, 0x80#8⟩, ⟨1, b⟩, ⟨1, i⟩] f cycle := by
  intro m a c v
  unfold TextPC at htx
  cases h
  have hcmp : (Functions.group1_op (b.extractLsb' 3 3).toNat == .ALU_CMP) = false := by rw [show b.extractLsb' 3 3 = 1#3 by bv_decide]; rfl
  twalk
  all_goals try (simp only [hcmp] at *; done)
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, gpr8, gprAt, m, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `3C ib`: `cmp al, imm8`; only flags change. -/
theorem cycle_cmp_al_imm8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (i : BitVec 8) :
    let m : Nat := Functions.RAX
    let a := (f .GPR)[m]!.setWidth 8
    let c := i.signExtend 8
    let v := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧ f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x3c#8, .read (.AK_ifetch ()) (pc + 1) 1 i]) orc
      [⟨1, 0x3c#8⟩, ⟨1, i⟩] f cycle := by
  intro m a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, gpr8, gprAt, Functions.RAX, m, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `3D id`: `cmp eax, imm32`; only flags change. -/
theorem cycle_cmp_eax_imm32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (i : BitVec 32) :
    let m : Nat := Functions.RAX
    let a := gpr32 f m
    let c := i.signExtend 32
    let v := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 5 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧ f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x3d#8, .read (.AK_ifetch ()) (pc + 1) 4 i]) orc
      [⟨1, 0x3d#8⟩, ⟨4, i⟩] f cycle := by
  intro m a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, Functions.RAX, m, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `REX.W 3D id`: `cmp rax, imm32` (any `REX.B`); only flags change. -/
theorem cycle_cmp_rax_imm32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (i : BitVec 32) :
    let m : Nat := Functions.RAX
    let a := (f .GPR)[m]!
    let c := i.signExtend 64
    let v := a - c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 6 ∧
      f' .GPR = f .GPR ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.usubOverflow c) ∧ f' .OF = BitVec.ofBool (a.ssubOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x3d#8, .read (.AK_ifetch ()) (pc + 2) 4 i]) orc
      [⟨1, x⟩, ⟨1, 0x3d#8⟩, ⟨4, i⟩] f cycle := by
  intro m a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, Functions.RAX, m, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

set_option maxHeartbeats 0 in
/-- `REX.W 05 id`: `add rax, imm32` (any `REX.B`). -/
theorem cycle_add_rax_imm32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (i : BitVec 32) :
    let m : Nat := Functions.RAX
    let a := (f .GPR)[m]!
    let c := i.signExtend 64
    let v := a + c
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 6 ∧
      f' .GPR = (f .GPR).set! m v ∧
      f' .ZF = BitVec.ofBool (v == 0) ∧ f' .SF = BitVec.ofBool v.msb ∧
      f' .PF = Functions.compute_PF (v.setWidth 8) ∧
      f' .CF = BitVec.ofBool (a.uaddOverflow c) ∧ f' .OF = BitVec.ofBool (a.saddOverflow c) ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x05#8, .read (.AK_ifetch ()) (pc + 2) 4 i]) orc
      [⟨1, x⟩, ⟨1, 0x05#8⟩, ⟨4, i⟩] f cycle := by
  intro m a c v
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_rm_rex, access_mask, Nat.reduceLT, gpr32, Functions.RAX, m, a, c, v]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    all_goals first | rfl | (simp only [vectorUpdate]; congr 1; alu_close) | alu_close

end SafeJIT.X86
