import JuicySteak.Proc.MulDiv
namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_divw (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (1#7 ++ rs2 ++ rs1 ++ 4#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat ((if (gpr f rs2.toNat).extractLsb' 0 32 = 0 then -1 else ((gpr f rs1.toNat).extractLsb' 0 32).sdiv ((gpr f rs2.toNat).extractLsb' 0 32)).signExtend 64)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (1#7 ++ rs2 ++ rs1 ++ 4#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    md_leaf rd)

end JuicySteak.Proc
