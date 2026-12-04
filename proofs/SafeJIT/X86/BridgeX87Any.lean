import SafeJIT.X86.BridgeX87

/-! x87 bridge lemmas without assumptions on the register stack: whatever the tags and the
control word, the instructions do not fault (the model has no `#MF`), keep the integer and
vector registers and access only the memory they name.  For code that knows nothing about
the x87 state (it is not part of the calling convention's invariants). -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

set_option maxHeartbeats 0 in
theorem cycle_fprem_any (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 0xd9#8, .read (.AK_ifetch ()) (pc + 1) 1 0xf8#8]) orc
      [⟨1, 0xd9#8⟩, ⟨1, 0xf8#8⟩] f cycle := by
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    x87_norm
    first
    | contradiction
    | refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
      · simp only [BitVec.addInt]; bv_decide
      all_goals x87_close

set_option maxHeartbeats 0 in
theorem cycle_fstp_st1_any (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 0xdd#8, .read (.AK_ifetch ()) (pc + 1) 1 0xd9#8]) orc
      [⟨1, 0xdd#8⟩, ⟨1, 0xd9#8⟩] f cycle := by
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    x87_norm
    first
    | contradiction
    | refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
      · simp only [BitVec.addInt]; bv_decide
      all_goals x87_close

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cycle_fldl_sn8_any (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (d : BitVec 8) (v : BitVec 64)
    (hea : Canonical ((f .GPR)[4]! + d.signExtend 64)) :
    let ea := (f .GPR)[4]! + d.signExtend 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 0xdd#8, .read (.AK_ifetch ()) (pc + 1) 1 0x44#8,
        .read (.AK_ifetch ()) (pc + 2) 1 0x24#8, .read (.AK_ifetch ()) (pc + 3) 1 d,
        .read akData ea 8 v]) orc
      [⟨1, 0xdd#8⟩, ⟨1, 0x44#8⟩, ⟨1, 0x24#8⟩, ⟨1, d⟩, ⟨8, v⟩] f cycle := by
  intro ea
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  twalk
  all_goals
    x87_norm
    first
    | contradiction
    | refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
      · simp only [BitVec.addInt]; bv_decide
      all_goals (try simp only [ea]) <;> x87_close

/-- The value `fstpl` stores: `ST(0)`, or the indefinite NaN if it is empty. -/
def x87Out (f : Regs) : BitVec 64 :=
  Functions.__f80_to_f64 (if x87Tag f (x87Phys f 0) = 3#2 then Functions.x87_indefinite else x87St f 0)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `fstpl d(%rsp)` when it stores: `ST(0)` is not empty, or the invalid-operation exception
is masked. -/
theorem cycle_fstpl_sn8_w (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (d : BitVec 8)
    (hea : Canonical ((f .GPR)[4]! + d.signExtend 64))
    (hw : x87Tag f (x87Phys f 0) ≠ 3#2 ∨ (f .x87_cw).extractLsb' 0 1 = 1#1) :
    let ea := (f .GPR)[4]! + d.signExtend 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 0xdd#8, .read (.AK_ifetch ()) (pc + 1) 1 0x5c#8,
        .read (.AK_ifetch ()) (pc + 2) 1 0x24#8, .read (.AK_ifetch ()) (pc + 3) 1 d,
        .write ea 8 (x87Out f)]) orc
      [⟨1, 0xdd#8⟩, ⟨1, 0x5c#8⟩, ⟨1, 0x24#8⟩, ⟨1, d⟩] f cycle := by
  intro ea
  unfold TextPC at htx
  unfold Canonical at hea
  unfold x87Out
  cases h
  rcases hw with hw | hw
  · simp only [hw, if_false]
    twalk (disch := x87_disch)
    all_goals
      x87_norm
      first
      | contradiction
      | refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
        · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
        · simp only [BitVec.addInt]; bv_decide
        all_goals (try simp only [ea]) <;> x87_close
  · by_cases he : x87Tag f (x87Phys f 0) = 3#2
    · simp only [he, if_true]
      twalk (disch := x87_disch)
      all_goals
        x87_norm
        first
        | contradiction
        | (exfalso; simp only [x87_access] at *; bv_decide)
        | refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
          · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
          · simp only [BitVec.addInt]; bv_decide
          all_goals (try simp only [ea]) <;> x87_close
    · simp only [he, if_false]
      twalk (disch := x87_disch)
      all_goals
        x87_norm
        first
        | contradiction
        | refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
          · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
          · simp only [BitVec.addInt]; bv_decide
          all_goals (try simp only [ea]) <;> x87_close

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `fstpl d(%rsp)` when it does not store: `ST(0)` is empty and the invalid-operation
exception is unmasked (the model raises no `#MF`). -/
theorem cycle_fstpl_sn8_nw (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (d : BitVec 8)
    (hea : Canonical ((f .GPR)[4]! + d.signExtend 64))
    (hnw : x87Tag f (x87Phys f 0) = 3#2 ∧ (f .x87_cw).extractLsb' 0 1 = 0#1) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 0xdd#8, .read (.AK_ifetch ()) (pc + 1) 1 0x5c#8,
        .read (.AK_ifetch ()) (pc + 2) 1 0x24#8, .read (.AK_ifetch ()) (pc + 3) 1 d]) orc
      [⟨1, 0xdd#8⟩, ⟨1, 0x5c#8⟩, ⟨1, 0x24#8⟩, ⟨1, d⟩] f cycle := by
  unfold TextPC at htx
  unfold Canonical at hea
  obtain ⟨he, hc⟩ := hnw
  cases h
  twalk (disch := x87_disch)
  all_goals
    x87_norm
    first
    | contradiction
    | (exfalso; simp only [x87_access] at *; bv_decide)
    | refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *]
      · simp only [BitVec.addInt]; bv_decide
      all_goals x87_close

end SafeJIT.X86
