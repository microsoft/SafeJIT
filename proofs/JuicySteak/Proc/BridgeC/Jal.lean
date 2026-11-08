import JuicySteak.Proc.Bridge
namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_jal (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd : BitVec 5)
    (a : BitVec 1) (b : BitVec 10) (c : BitVec 1) (d : BitVec 8) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (a ++ b ++ c ++ d ++ rd ++ 0x6f#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + (a ++ d ++ c ++ b ++ 0#1).signExtend 64 ∧ f' .nextPC = f' .PC ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (pc + 4)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (a ++ b ++ c ++ d ++ rd ++ 0x6f#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    ctl_leaf)

end JuicySteak.Proc
