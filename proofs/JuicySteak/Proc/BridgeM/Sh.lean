import JuicySteak.Proc.Bridge
namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_sh (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rs1 rs2 : BitVec 5) (a : BitVec 7) (b : BitVec 5)
    (hda : DataAddr (gpr f rs1.toNat + (a ++ b).signExtend 64) 2) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (a ++ rs2 ++ rs1 ++ 1#3 ++ b ++ 0x23#7 : BitVec 32), .write (gpr f rs1.toNat + (a ++ b).signExtend 64) 2 ((gpr f rs2.toNat).extractLsb' 0 16)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr f j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (a ++ rs2 ++ rs1 ++ 1#3 ++ b ++ 0x23#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    obtain ⟨hdal, ⟨hdlo, hdhi⟩ | ⟨hdlo, hdhi⟩⟩ := hda
    all_goals (twalk; mem_leaf))

end JuicySteak.Proc
