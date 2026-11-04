import JuicySteak.Proc.Bridge
namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_fsgnjx_d (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x11#7 ++ rs2 ++ rs1 ++ 2#3 ++ rd ++ 0x53#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr f j) ∧ ∀ j, fpr f' j = fpr (setFpr f rd.toNat (((fpr f rs1.toNat) ^^^ (fpr f rs2.toNat)) &&& 0x8000000000000000#64 ||| (fpr f rs1.toNat) &&& 0x7FFFFFFFFFFFFFFF#64)) j) orc
      [⟨4, (0x11#7 ++ rs2 ++ rs1 ++ 2#3 ++ rd ++ 0x53#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨fl, hfl⟩ := hfcsr
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    fp_leaf rd)

end JuicySteak.Proc
