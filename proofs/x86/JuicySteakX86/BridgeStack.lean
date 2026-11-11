import JuicySteakX86.Bridge
namespace JuicySteak.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

/-- Close a leaf side goal: bit-vector arithmetic, or a register-index equation. -/
macro "idx_close" : tactic => `(tactic| first
  | done | bv_decide | (congr 1; erw [BitVec.toNat_append]; try simp) | (congr 1; try simp))

/-- The register in the low three bits of an opcode byte (`50+r`, `58+r`, `B8+r`). -/
theorem idx_op (rb : BitVec 1) (o : BitVec 8) (k : Nat) (hk : k % 8 = 0) (hk' : k < 256)
    (ho : o.extractLsb' 3 5 = BitVec.ofNat 5 (k / 8)) :
    (BitVec.toNatInt (@HAppend.hAppend (BitVec 1) (BitVec 3) (BitVec 4) _ rb
      (Functions.to_bits (l := 3) ((↑(BitVec.toNatInt (Functions.sail_mask 8 o)).toNat - (k : Int)).toNat)))).toNat =
      (rb ++ o.extractLsb' 0 3).toNat := by
  have := congrArg BitVec.toNat ho
  simp [BitVec.extractLsb'_toNat] at this
  simp [Functions.to_bits, Functions.sail_mask, Sail.BitVec.truncate, BitVec.toNatInt,
    Sail.get_slice_int, BitVec.toNat_append]
  congr 2; apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] at this ⊢; omega
set_option maxHeartbeats 0 in
/-- `50+r`: `push r64` (`RAX`…`RDI`). -/
theorem cycle_push_r64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (o : BitVec 8) (ho : o.extractLsb' 3 5 = 0b01010#5) :
    let r := (o.extractLsb' 0 3).toNat
    let sp := (f .GPR)[4]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 1 ∧
      f' .GPR = (f .GPR).set! 4 (sp - 8) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 o, .write (sp - 8) 8 (f .GPR)[r]!]) orc
      [⟨1, o⟩] f cycle := by
  intro r sp
  have hi := idx_op 0#1 o 80 (by decide) (by decide) (by simpa using ho)
  push_cast at hi
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold)
    all_goals (try simp only [hi, Functions.RSP])
    · simp [vectorUpdate, sp, BitVec.subInt]
    · simp only [Functions.juicy_access_kind, BitVec.subInt, List.cons.injEq, MemEv.read.injEq,
        MemEv.write.injEq, Functions.zero_extend, Sail.BitVec.zeroExtend, Functions.sail_mask, sp, r]
      simp [Sail.BitVec.truncate, Sail.BitVec.length, BitVec.toNat_append, Sail.BitVec.zeroExtend]
      all_goals idx_close
/-- The access kind of a plain data access. -/
abbrev akData : AK := .AK_explicit { variety := .AV_plain, strength := .AS_normal }

set_option maxHeartbeats 0 in
/-- `58+r`: `pop r64` (`RAX`…`RDI`). -/
theorem cycle_pop_r64 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (o : BitVec 8) (ho : o.extractLsb' 3 5 = 0b01011#5) (v : BitVec 64) :
    let r := (o.extractLsb' 0 3).toNat
    let sp := (f .GPR)[4]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 1 ∧
      f' .GPR = ((f .GPR).set! 4 (sp + 8)).set! r v ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 o, .read akData sp 8 v]) orc
      [⟨1, o⟩, ⟨8, v⟩] f cycle := by
  intro r sp
  have hi := idx_op 0#1 o 88 (by decide) (by decide) (by simpa using ho)
  push_cast at hi
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold)
    all_goals (try simp only [hi, Functions.RSP])
    · simp [vectorUpdate, sp, r, BitVec.addInt, Functions.sail_mask, Sail.BitVec.truncate, Sail.BitVec.length]
      all_goals idx_close
    · simp only [Functions.juicy_access_kind, List.cons.injEq, MemEv.read.injEq,
        Functions.zero_extend, Sail.BitVec.zeroExtend, sp]
      simp [Sail.BitVec.length, BitVec.addInt]
      all_goals idx_close
set_option maxHeartbeats 0 in
/-- `REX 50+r`: `push r64` (with REX (`REX.B` selects `R8`…`R15`)). -/
theorem cycle_push_r64_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 4 4 = 4#4) (o : BitVec 8) (ho : o.extractLsb' 3 5 = 0b01010#5) :
    let r := (x.extractLsb' 0 1 ++ o.extractLsb' 0 3).toNat
    let sp := (f .GPR)[4]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = (f .GPR).set! 4 (sp - 8) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 o, .write (sp - 8) 8 (f .GPR)[r]!]) orc
      [⟨1, x⟩, ⟨1, o⟩] f cycle := by
  intro r sp
  have hi := idx_op (x.extractLsb' 0 1) o 80 (by decide) (by decide) (by simpa using ho)
  push_cast at hi
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold)
    all_goals (try simp only [access_mask, Nat.reduceLT, hi, Functions.RSP])
    · simp [vectorUpdate, sp, BitVec.subInt]
    · simp only [Functions.juicy_access_kind, BitVec.subInt, List.cons.injEq, MemEv.read.injEq,
        MemEv.write.injEq, Functions.zero_extend, Sail.BitVec.zeroExtend, Functions.sail_mask, sp, r]
      simp [Sail.BitVec.truncate, Sail.BitVec.length, BitVec.toNat_append, Sail.BitVec.zeroExtend]
      all_goals idx_close
set_option maxHeartbeats 0 in
/-- `REX 58+r`: `pop r64` (with REX (`REX.B` selects `R8`…`R15`)). -/
theorem cycle_pop_r64_rex (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (x : BitVec 8) (hx : x.extractLsb' 4 4 = 4#4) (o : BitVec 8) (ho : o.extractLsb' 3 5 = 0b01011#5) (v : BitVec 64) :
    let r := (x.extractLsb' 0 1 ++ o.extractLsb' 0 3).toNat
    let sp := (f .GPR)[4]!
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = ((f .GPR).set! 4 (sp + 8)).set! r v ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 x, .read (.AK_ifetch ()) (pc + 1) 1 o, .read akData sp 8 v]) orc
      [⟨1, x⟩, ⟨1, o⟩, ⟨8, v⟩] f cycle := by
  intro r sp
  have hi := idx_op (x.extractLsb' 0 1) o 88 (by decide) (by decide) (by simpa using ho)
  push_cast at hi
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, *]
    · simp only [BitVec.addInt]; bv_decide
    all_goals (try twalk_fold)
    all_goals (try simp only [access_mask, Nat.reduceLT, hi, Functions.RSP])
    · simp [vectorUpdate, sp, r, BitVec.addInt, Functions.sail_mask, Sail.BitVec.truncate, Sail.BitVec.length]
      all_goals idx_close
    · simp only [Functions.juicy_access_kind, List.cons.injEq, MemEv.read.injEq,
        Functions.zero_extend, Sail.BitVec.zeroExtend, sp]
      simp [Sail.BitVec.length, BitVec.addInt]
      all_goals idx_close
end JuicySteak.X86
