import SafeJIT.X86.BridgeCcBase
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option linter.unusedSimpArgs false

/-! `SETcc` (`0F 90+cc /0`) and `CMOVcc` (`0F 40+cc /r`), register forms (mod = 11).

The model computes condition codes as `BitVec.access` into a 16-bit table built
from flag reads typed at `RegisterType ZF` etc., which `bv_decide` can't see
through; so the proofs never unfold the table but match it against `ccHolds`
by defeq (`exact`). -/

set_option maxHeartbeats 0 in
/-- `0F 90+cc /0` with `mod = 11`: `setcc r/m8` (registers 0-3 only: without REX, 4-7 are `AH`..`BH`). -/
theorem cycle_setcc_r8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (o : BitVec 8) (ho : o.extractLsb' 4 4 = 9#4) (b : BitVec 8)
    (hb : b.extractLsb' 6 2 = 3#2) (hm : b.extractLsb' 2 1 = 0#1) :
    let m := (b.extractLsb' 0 3).toNat
    let v : BitVec 64 := if ccHolds f (o.extractLsb' 0 4) then 1 else 0
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = (f .GPR).set! m ((gprAt f m &&& ~~~0xff#64) ||| v) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x0f#8, .read (.AK_ifetch ()) (pc + 1) 1 o, .read (.AK_ifetch ()) (pc + 2) 1 b]) orc
      [⟨1, 0x0f#8⟩, ⟨1, o⟩, ⟨1, b⟩] f cycle := by
  intro m v
  unfold TextPC at htx
  have hcc := cc_toNat o 144 ho (by decide) (by decide)
  push_cast at hcc
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr8, gpr32, gprAt, m, v, hcc]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · simp only [vectorUpdate]; congr 1
      simp only [Functions.zero_extend, Sail.BitVec.zeroExtend, Functions.sail_mask, Sail.BitVec.truncate,
        Sail.BitVec.length]
      (try twalk_fold)
      (try twalk_norm)
      (try twalk_fold)
      rw [hcc, extract1_shift, bit_ext]
      by_cases hc : ccHolds f (o.extractLsb' 0 4) <;> have hc' := hc <;> simp only [ccHolds, extract1_shift] at hc'
      · rw [if_pos hc, if_pos (by exact hc')]; all_goals bv_decide
      · rw [if_neg hc, if_neg (by exact hc')]; all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX 0F 90+cc /0` with `mod = 11`: `setcc r/m8`. -/
theorem cycle_setcc_r8_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (o : BitVec 8) (ho : o.extractLsb' 4 4 = 9#4) (b : BitVec 8)
    (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let v : BitVec 64 := if ccHolds f (o.extractLsb' 0 4) then 1 else 0
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = (f .GPR).set! m ((gprAt f m &&& ~~~0xff#64) ||| v) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 o, .read (.AK_ifetch ()) (pc + 3) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0x0f#8⟩, ⟨1, o⟩, ⟨1, b⟩] f cycle := by
  intro m v
  unfold TextPC at htx
  have hcc := cc_toNat o 144 ho (by decide) (by decide)
  push_cast at hcc
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr8, gpr32, gprAt, m, v, hcc]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · simp only [vectorUpdate]; congr 1
      simp only [Functions.zero_extend, Sail.BitVec.zeroExtend, Functions.sail_mask, Sail.BitVec.truncate,
        Sail.BitVec.length]
      (try twalk_fold)
      (try twalk_norm)
      (try twalk_fold)
      rw [hcc, extract1_shift, bit_ext]
      by_cases hc : ccHolds f (o.extractLsb' 0 4) <;> have hc' := hc <;> simp only [ccHolds, extract1_shift] at hc'
      · rw [if_pos hc, if_pos (by exact hc')]; all_goals bv_decide
      · rw [if_neg hc, if_neg (by exact hc')]; all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `0F 40+cc /r` with `mod = 11`: `cmovcc r32, r/m32` (writes the destination, zero-extended, even if the condition fails). -/
theorem cycle_cmov_r32 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (o : BitVec 8) (ho : o.extractLsb' 4 4 = 4#4) (b : BitVec 8)
    (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    let v : BitVec 32 := if ccHolds f (o.extractLsb' 0 4) then gpr32 f m else gpr32 f r
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 3 ∧
      f' .GPR = (f .GPR).set! r (v.setWidth 64) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 0x0f#8, .read (.AK_ifetch ()) (pc + 1) 1 o, .read (.AK_ifetch ()) (pc + 2) 1 b]) orc
      [⟨1, 0x0f#8⟩, ⟨1, o⟩, ⟨1, b⟩] f cycle := by
  intro m r v
  unfold TextPC at htx
  have hcc := cc_toNat o 64 ho (by decide) (by decide)
  push_cast at hcc
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr8, gpr32, gprAt, m, r, v, hcc]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend,
        Functions.sail_mask, Sail.BitVec.truncate, Sail.BitVec.length, Functions.blend, Sail.BitVec.extractLsb]
      (try twalk_fold)
      (try twalk_norm)
      (try twalk_fold)
      rw [hcc, extract1_shift, blend_ext]
      by_cases hc : ccHolds f (o.extractLsb' 0 4) <;> have hc' := hc <;> simp only [ccHolds, extract1_shift] at hc'
      · rw [if_pos hc, if_pos (by exact hc')]; all_goals bv_decide
      · rw [if_neg hc, if_neg (by exact hc')]; all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX 0F 40+cc /r` with `mod = 11`: `cmovcc r32, r/m32` (writes the destination, zero-extended, even if the condition fails). -/
theorem cycle_cmov_r32_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01000#5) (o : BitVec 8) (ho : o.extractLsb' 4 4 = 4#4) (b : BitVec 8)
    (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    let v : BitVec 32 := if ccHolds f (o.extractLsb' 0 4) then gpr32 f m else gpr32 f r
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = (f .GPR).set! r (v.setWidth 64) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 o, .read (.AK_ifetch ()) (pc + 3) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0x0f#8⟩, ⟨1, o⟩, ⟨1, b⟩] f cycle := by
  intro m r v
  unfold TextPC at htx
  have hcc := cc_toNat o 64 ho (by decide) (by decide)
  push_cast at hcc
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr8, gpr32, gprAt, m, r, v, hcc]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend,
        Functions.sail_mask, Sail.BitVec.truncate, Sail.BitVec.length, Functions.blend, Sail.BitVec.extractLsb]
      (try twalk_fold)
      (try twalk_norm)
      (try twalk_fold)
      rw [hcc, extract1_shift, blend_ext]
      by_cases hc : ccHolds f (o.extractLsb' 0 4) <;> have hc' := hc <;> simp only [ccHolds, extract1_shift] at hc'
      · rw [if_pos hc, if_pos (by exact hc')]; all_goals bv_decide
      · rw [if_neg hc, if_neg (by exact hc')]; all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

set_option maxHeartbeats 0 in
/-- `REX.W 0F 40+cc /r` with `mod = 11`: `cmovcc r64, r/m64`. -/
theorem cycle_cmov_r64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 3 5 = 0b01001#5) (o : BitVec 8) (ho : o.extractLsb' 4 4 = 4#4) (b : BitVec 8)
    (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (x.extractLsb' 0 1 ++ b.extractLsb' 0 3).toNat
    let r := (x.extractLsb' 2 1 ++ b.extractLsb' 3 3).toNat
    let v : BitVec 64 := if ccHolds f (o.extractLsb' 0 4) then (f .GPR)[m]! else (f .GPR)[r]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = (f .GPR).set! r v ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 o, .read (.AK_ifetch ()) (pc + 3) 1 b]) orc
      [⟨1, x⟩, ⟨1, 0x0f#8⟩, ⟨1, o⟩, ⟨1, b⟩] f cycle := by
  intro m r v
  unfold TextPC at htx
  have hcc := cc_toNat o 64 ho (by decide) (by decide)
  push_cast at hcc
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold) <;> (try simp only [idx_rm, idx_reg, idx_rm_rex, idx_reg_rex, access_mask, Nat.reduceLT, gpr8, gpr32, gprAt, m, r, v, hcc]) <;> (try simp only [toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
    · (try simp only [Functions.default_prefixes, toNat_zero_append3, toNat_zero_append, toNat_zero_append'])
      simp only [vectorUpdate]; congr 1
      simp only [Functions.zero_extend, Functions.sign_extend, Sail.BitVec.zeroExtend, Sail.BitVec.signExtend,
        Functions.sail_mask, Sail.BitVec.truncate, Sail.BitVec.length, Functions.blend, Sail.BitVec.extractLsb]
      (try twalk_fold)
      (try twalk_norm)
      (try twalk_fold)
      rw [hcc, extract1_shift, blend_ext]
      by_cases hc : ccHolds f (o.extractLsb' 0 4) <;> have hc' := hc <;> simp only [ccHolds, extract1_shift] at hc'
      · rw [if_pos hc, if_pos (by exact hc')]; all_goals bv_decide
      · rw [if_neg hc, if_neg (by exact hc')]; all_goals bv_decide
    · simp only [Functions.juicy_access_kind, BitVec.addInt, List.cons.injEq, MemEv.read.injEq]
      (try twalk_fold)
      and_intros <;> first | trivial | exact HEq.rfl | bv_decide

end SafeJIT.X86
