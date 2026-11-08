import JuicySteak.Proc.Bridge
namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_bge (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rs1 rs2 : BitVec 5)
    (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (a ++ b ++ rs2 ++ rs1 ++ 5#3 ++ c ++ d ++ 0x63#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = (if !(gpr f rs1.toNat).slt (gpr f rs2.toNat) then pc + (a ++ d ++ b ++ c ++ 0#1).signExtend 64 else pc + 4) ∧ f' .nextPC = f' .PC ∧
        (∀ j, gpr f' j = gpr f j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (a ++ b ++ rs2 ++ rs1 ++ 5#3 ++ c ++ d ++ 0x63#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    ctl_leaf)

end JuicySteak.Proc
