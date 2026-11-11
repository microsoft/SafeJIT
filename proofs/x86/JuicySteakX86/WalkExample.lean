/-
A `twalk` regression check: one `cycle` at `_start` (`xor %ebp,%ebp`, bytes
`31 ed`) from the `execProg` register file with arbitrary GPRs.
-/
import JuicySteakX86.TWalkTac
import JuicySteakX86.InitRegs

namespace JuicySteak.X86.WalkExample

open LeanX86 Sail Sail.ConcurrencyInterfaceV1

def f0 : Regs :=
  match regRunD (execProg 0x40fe32 0x7fff0000) someRegs with
  | some (_, f) => f
  | none => someRegs

example (g : Vector (BitVec 64) 16) :
    TFin (fun _ f' _ _ => f' .RIP = 0x40fe34#64 ∧ (f' .GPR)[5] = 0#64) default
      [⟨1, 0x31#8⟩, ⟨1, 0xed#8⟩] (f0.set .GPR g) cycle := by
  twalk
  all_goals
    simp only [Regs.set_same, Regs.set_other, ne_eq, reduceCtorEq, not_false_eq_true]
    refine ⟨by decide +kernel, ?_⟩
    twalk_fold
    simp [vectorUpdate, Functions.zero_extend, Sail.BitVec.zeroExtend]

end JuicySteak.X86.WalkExample
