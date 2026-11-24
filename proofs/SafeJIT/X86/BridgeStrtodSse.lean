import SafeJIT.X86.BridgeSseRR
import SafeJIT.X86.BridgeSseFp
import SafeJIT.X86.BridgeSseCmp

/-! Variants of SSE register-register bridge lemmas for `x86_step`, whose second
fetch of the ModRM byte is wrapped in `id`, so that the byte matcher (which
advances by one byte per fetch event) does not compare it with the next code byte. -/
namespace SafeJIT.X86
open LeanX86 Sail Sail.ConcurrencyInterfaceV1 Register TWalk

theorem cycle_pxor_rr_rr_sd (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = (f .ZMM).set! r (setXmm (f .ZMM)[r]! (((f .ZMM)[r]!.extractLsb' 0 128) ^^^ ((f .ZMM)[m]!.extractLsb' 0 128))) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 0x66#8, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 0xef#8, .read (.AK_ifetch ()) (pc + 3) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 (id b)]) orc
      [⟨1, 0x66#8⟩, ⟨1, 0x0f#8⟩, ⟨1, 0xef#8⟩, ⟨1, b⟩, ⟨1, b⟩] f cycle :=
  cycle_pxor_rr_rr f pc orc h hpc htx b hb

theorem cycle_ucomisd_rr_rr_sd (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = f .ZMM ∧
      f' .ZF = cmpZF (Functions.__f64_compare ((f .ZMM)[r]!.extractLsb' 0 64) ((f .ZMM)[m]!.extractLsb' 0 64)) ∧ f' .SF = 0#1 ∧ f' .PF = cmpPF (Functions.__f64_compare ((f .ZMM)[r]!.extractLsb' 0 64) ((f .ZMM)[m]!.extractLsb' 0 64)) ∧
      f' .CF = cmpCF (Functions.__f64_compare ((f .ZMM)[r]!.extractLsb' 0 64) ((f .ZMM)[m]!.extractLsb' 0 64)) ∧ f' .OF = 0#1 ∧
      evs = [.read (.AK_ifetch ()) pc 1 0x66#8, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 0x2e#8, .read (.AK_ifetch ()) (pc + 3) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 (id b)]) orc
      [⟨1, 0x66#8⟩, ⟨1, 0x0f#8⟩, ⟨1, 0x2e#8⟩, ⟨1, b⟩, ⟨1, b⟩] f cycle :=
  cycle_ucomisd_rr_rr f pc orc h hpc htx b hb

theorem cycle_movapd_rr_rr_sd (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = (f .ZMM).set! r (setXmm (f .ZMM)[r]! ((f .ZMM)[m]!.extractLsb' 0 128)) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 0x66#8, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 0x28#8, .read (.AK_ifetch ()) (pc + 3) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 (id b)]) orc
      [⟨1, 0x66#8⟩, ⟨1, 0x0f#8⟩, ⟨1, 0x28#8⟩, ⟨1, b⟩, ⟨1, b⟩] f cycle :=
  cycle_movapd_rr_rr f pc orc h hpc htx b hb

theorem cycle_subsd_rr_rr_sd (f : Regs) (pc : BitVec 64) (orc : Orc) (h : Cfg f) (hpc : f .RIP = pc)
    (htx : TextPC pc) (b : BitVec 8) (hb : b.extractLsb' 6 2 = 3#2) :
    let m := (b.extractLsb' 0 3).toNat
    let r := (b.extractLsb' 3 3).toNat
    TFin (fun _ f' _ evs => Cfg f' ∧ f' .RIP = pc + 4 ∧
      f' .GPR = f .GPR ∧ f' .ZMM = (f .ZMM).set! r (setXmm (f .ZMM)[r]! ((f .ZMM)[r]!.extractLsb' 64 64 ++ Functions.__f64_sub ((f .ZMM)[r]!.extractLsb' 0 64) ((f .ZMM)[m]!.extractLsb' 0 64))) ∧
      f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
      evs = [.read (.AK_ifetch ()) pc 1 0xf2#8, .read (.AK_ifetch ()) (pc + 1) 1 0x0f#8, .read (.AK_ifetch ()) (pc + 2) 1 0x5c#8, .read (.AK_ifetch ()) (pc + 3) 1 b, .read (.AK_ifetch ()) (pc + 3) 1 (id b)]) orc
      [⟨1, 0xf2#8⟩, ⟨1, 0x0f#8⟩, ⟨1, 0x5c#8⟩, ⟨1, b⟩, ⟨1, b⟩] f cycle :=
  cycle_subsd_rr_rr f pc orc h hpc htx b hb

end SafeJIT.X86