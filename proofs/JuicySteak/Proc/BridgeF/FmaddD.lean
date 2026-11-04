import JuicySteak.Proc.Bridge
namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_fmadd_d (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 rs3 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (rs3 ++ 1#2 ++ rs2 ++ rs1 ++ 7#3 ++ rd ++ 0x43#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr f j) ∧ ∀ j, fpr f' j = fpr (setFpr f rd.toNat ((riscv_f64MulAdd 0#3 (fpr f rs1.toNat) (fpr f rs2.toNat) (fpr f rs3.toNat)).2)) j) orc
      [⟨4, (rs3 ++ 1#2 ++ rs2 ++ rs1 ++ 7#3 ++ rd ++ 0x43#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨fl, hfl⟩ := hfcsr
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    fp_leaf rd)

end JuicySteak.Proc
