import SafeJIT.X86.BridgeX87Base

/-! x87 bridge lemmas: the encodings `safejit-x86_64` uses (`fmod` via
`fprem`, and its `fldl`/`fstpl`/`fnstsw` plumbing).  Stack slots are
`x87Phys f i` (physical index of `ST(i)`); the precondition `x87Tag … ≠ 3#2`
(slot not empty) or `= 3#2` (slot empty) rules out stack faults. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ArchSem Register TWalk

theorem setWidth_low16 (x : BitVec 64) (s : BitVec 16) :
    BitVec.setWidth 64 (BitVec.extractLsb' 16 48 x ++ s) = BitVec.extractLsb' 16 48 x ++ s := by
  bv_decide

set_option maxHeartbeats 0 in
theorem cycle_fnstsw_ax (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .GPR = (f .GPR).set! 0 ((gprAt f 0).extractLsb' 16 48 ++ f .x87_sw) ∧
      (f' .x87_sw).extractLsb' 11 3 = (f .x87_sw).extractLsb' 11 3 ∧
      f' .x87_ST = f .x87_ST ∧ f' .x87_tw = f .x87_tw ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      f' .ZMM = f .ZMM ∧ evs = [.read akFetch pc 1 0xdf#8, .read akFetch (pc + 1) 1 0xe0#8]) orc
      [⟨1, 0xdf#8⟩, ⟨1, 0xe0#8⟩] f cycle := by
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    simp (config := {decide := true}) only [Sail.BitVec.extractLsb, BitVec.extractLsb, reduceX87UndefinedCC, update_eq, updateSubrange_eq, updateSubrange'_eq, Functions.zeros]
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
    · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *] <;> (try dsimp only [RegisterType] at *) <;> bv_decide
    · simp only [BitVec.addInt]; bv_decide
    · simp only [vectorUpdate]
      exact congrArg (Vector.set! _ _) (setWidth_low16 _ _)
    · (try dsimp only [RegisterType] at *); bv_decide
    · simp only [List.cons.injEq, MemEv.read.injEq, and_true]
      and_intros <;> first | rfl | bv_decide | (simp only [BitVec.addInt]; bv_decide)

set_option maxHeartbeats 0 in
theorem cycle_fstp_st1 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (hv0 : x87Tag f (x87Phys f 0) ≠ 3#2) :
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .x87_ST = (f .x87_ST).set! (x87Phys f 1) (x87St f 0) ∧
      f' .x87_tw = (f .x87_tw &&& ~~~(3#16 <<< (2 * x87Phys f 1))) ||| 3#16 <<< (2 * x87Phys f 0) ∧
      x87Top f' = x87Top f + 1 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read akFetch pc 1 0xdd#8, .read akFetch (pc + 1) 1 0xd9#8]) orc
      [⟨1, 0xdd#8⟩, ⟨1, 0xd9#8⟩] f cycle := by
  unfold TextPC at htx
  cases h
  twalk
  all_goals
    x87_norm
    first
    | contradiction
    | refine ⟨?_, ?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *] <;> (try dsimp only [RegisterType] at *) <;> bv_decide
      · simp only [BitVec.addInt]; bv_decide
      all_goals x87_close

set_option maxHeartbeats 0 in
theorem cycle_fprem (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (hv0 : x87Tag f (x87Phys f 0) ≠ 3#2) (hv1 : x87Tag f (x87Phys f 1) ≠ 3#2) :
    let r := (Functions.__fpx_f80_prem (f .x87_cw) (x87St f 0) (x87St f 1)).r
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 2 ∧
      f' .x87_ST = (f .x87_ST).set! (x87Phys f 0) (r.extractLsb' 0 80) ∧
      f' .x87_tw = f .x87_tw &&& ~~~(3#16 <<< (2 * x87Phys f 0)) ∧
      x87Top f' = x87Top f ∧ (f' .x87_sw).extractLsb' 10 1 = r.extractLsb' 83 1 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read akFetch pc 1 0xd9#8, .read akFetch (pc + 1) 1 0xf8#8]) orc
      [⟨1, 0xd9#8⟩, ⟨1, 0xf8#8⟩] f cycle := by
  intro r
  simp only [r]
  unfold TextPC at htx
  cases h
  twalk (disch := x87_disch)
  all_goals
    x87_norm
    first
    | contradiction
    | refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *] <;> (try dsimp only [RegisterType] at *) <;> bv_decide
      · simp only [BitVec.addInt]; bv_decide
      all_goals first | x87_close | (first | rfl | assumption | bv_decide | (generalize (Functions.__fpx_f80_prem _ _ _).r = r' at *; bv_decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cycle_fldl_sn8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (d : BitVec 8) (v : BitVec 64)
    (hea : Canonical ((f .GPR)[4]! + d.signExtend 64)) (he7 : x87Tag f (x87Phys f 7) = 3#2) :
    let ea := (f .GPR)[4]! + d.signExtend 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .x87_ST = (f .x87_ST).set! (x87Phys f 7) (Functions.__fpx_f80_from_f64 (f .x87_cw) v).r ∧
      f' .x87_tw = f .x87_tw &&& ~~~(3#16 <<< (2 * x87Phys f 7)) ∧
      x87Top f' = x87Top f - 1 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read akFetch pc 1 0xdd#8, .read akFetch (pc + 1) 1 0x44#8,
        .read akFetch (pc + 2) 1 0x24#8, .read akFetch (pc + 3) 1 d,
        .read akData ea 8 v]) orc
      [⟨1, 0xdd#8⟩, ⟨1, 0x44#8⟩, ⟨1, 0x24#8⟩, ⟨1, d⟩, ⟨8, v⟩] f cycle := by
  intro ea
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  twalk (disch := x87_disch)
  all_goals
    x87_norm
    first
    | contradiction
    | refine ⟨?_, ?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *] <;> (try dsimp only [RegisterType] at *) <;> bv_decide
      · simp only [BitVec.addInt]; bv_decide
      all_goals (try simp only [ea]) <;> x87_close

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cycle_fstpl_sn8 (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (d : BitVec 8)
    (hea : Canonical ((f .GPR)[4]! + d.signExtend 64)) (hv0 : x87Tag f (x87Phys f 0) ≠ 3#2) :
    let ea := (f .GPR)[4]! + d.signExtend 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .x87_ST = f .x87_ST ∧
      f' .x87_tw = f .x87_tw ||| 3#16 <<< (2 * x87Phys f 0) ∧
      x87Top f' = x87Top f + 1 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read akFetch pc 1 0xdd#8, .read akFetch (pc + 1) 1 0x5c#8,
        .read akFetch (pc + 2) 1 0x24#8, .read akFetch (pc + 3) 1 d,
        .write ea 8 (Functions.__fpx_f80_to_f64 (f .x87_cw) (x87St f 0)).r]) orc
      [⟨1, 0xdd#8⟩, ⟨1, 0x5c#8⟩, ⟨1, 0x24#8⟩, ⟨1, d⟩] f cycle := by
  intro ea
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  twalk (disch := x87_disch)
  all_goals
    x87_norm
    first
    | contradiction
    | refine ⟨?_, ?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *] <;> (try dsimp only [RegisterType] at *) <;> bv_decide
      · simp only [BitVec.addInt]; bv_decide
      all_goals (try simp only [ea]) <;> x87_close

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cycle_fldl_rip (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (d : BitVec 32) (v : BitVec 64)
    (hea : Canonical (pc + 6 + d.signExtend 64)) (he7 : x87Tag f (x87Phys f 7) = 3#2) :
    let ea := pc + 6 + d.signExtend 64
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 6 ∧
      f' .x87_ST = (f .x87_ST).set! (x87Phys f 7) (Functions.__fpx_f80_from_f64 (f .x87_cw) v).r ∧
      f' .x87_tw = f .x87_tw &&& ~~~(3#16 <<< (2 * x87Phys f 7)) ∧
      x87Top f' = x87Top f - 1 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read akFetch pc 1 0xdd#8, .read akFetch (pc + 1) 1 0x05#8,
        .read akFetch (pc + 2) 4 d,
        .read akData ea 8 v]) orc
      [⟨1, 0xdd#8⟩, ⟨1, 0x05#8⟩, ⟨4, d⟩, ⟨8, v⟩] f cycle := by
  intro ea
  unfold TextPC at htx
  unfold Canonical at hea
  cases h
  twalk (disch := x87_disch)
  all_goals
    x87_norm
    first
    | contradiction
    | refine ⟨?_, ?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩
      · constructor <;> simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true, mxcsr_masks_or, *] <;> (try dsimp only [RegisterType] at *) <;> bv_decide
      · simp only [BitVec.addInt]; bv_decide
      all_goals (try simp only [ea]) <;> x87_close

end SafeJIT.X86
