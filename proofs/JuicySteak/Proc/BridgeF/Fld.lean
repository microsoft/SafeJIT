import JuicySteak.Proc.Bridge
namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_fld (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12) (hda : DataAddr ((gpr f rs1.toNat) + imm.signExtend 64) 8) (v : BitVec (8 * 8)) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 3#3 ++ rd ++ 0x07#7 : BitVec 32), .read akData ((gpr f rs1.toNat) + imm.signExtend 64) 8 v] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr f j) ∧ ∀ j, fpr f' j = fpr (setFpr f rd.toNat (v)) j) orc
      [⟨4, (imm ++ rs1 ++ 3#3 ++ rd ++ 0x07#7 : BitVec 32)⟩, ⟨8, v⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨fl, hfl⟩ := hfcsr
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    obtain ⟨hdal, ⟨hdlo, hdhi⟩ | ⟨hdlo, hdhi⟩⟩ := hda
    all_goals (twalk; fp_leaf rd))

end JuicySteak.Proc
