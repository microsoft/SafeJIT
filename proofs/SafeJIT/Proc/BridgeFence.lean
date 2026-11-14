import SafeJIT.Proc.Bridge

/-!
# ISA bridge: `fence.i`

The model executes `fence.i` as a silent `sail_barrier`, so it only advances
the PC. The binary contains one `fence.i`. I-cache coherence is instead enforced by the
process layer: `Proc.Mem` marks stored bytes dirty, fetching a dirty byte is stuck, and
only a successful `riscv_flush_icache` syscall cleans memory (`Mem.flushICache`).
-/

namespace SafeJIT.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_fence_i (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 1#3 ++ rd ++ 0x0f#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr f j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (imm ++ rs1 ++ 1#3 ++ rd ++ 0x0f#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    mem_leaf)

end SafeJIT.Proc
