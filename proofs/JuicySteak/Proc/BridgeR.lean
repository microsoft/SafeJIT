import JuicySteak.Proc.Bridge

/-!
# ISA bridge: register-register ALU instructions (OP and OP-32)

Each lemma runs one Sail `cycle` on the instruction word with symbolic register
indices and immediates, under `Cfg`, and gives the abstract effect on the register
file. Leaves are closed by `alu_leaf`.
-/

namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_sub (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x20#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat - gpr f rs2.toNat)) j) default
      [⟨4, (0x20#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_sll (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 1#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat <<< (gpr f rs2.toNat).extractLsb' 0 6)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 1#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_slt (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 2#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (if (gpr f rs1.toNat).slt (gpr f rs2.toNat) then 1 else 0)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 2#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_sltu (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 3#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (if gpr f rs1.toNat < gpr f rs2.toNat then 1 else 0)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 3#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_xor (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 4#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat ^^^ gpr f rs2.toNat)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 4#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_or (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 6#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat ||| gpr f rs2.toNat)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 6#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_and (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 7#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat &&& gpr f rs2.toNat)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 7#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_srl (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat >>> (gpr f rs2.toNat).extractLsb' 0 6)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_sra (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x20#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat ((gpr f rs1.toNat).sshiftRight ((gpr f rs2.toNat).extractLsb' 0 6).toNat)) j) default
      [⟨4, (0x20#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_addw (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat).extractLsb' 0 32 + (gpr f rs2.toNat).extractLsb' 0 32).signExtend 64)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_subw (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x20#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat).extractLsb' 0 32 - (gpr f rs2.toNat).extractLsb' 0 32).signExtend 64)) j) default
      [⟨4, (0x20#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_sllw (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 1#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat).extractLsb' 0 32 <<< (gpr f rs2.toNat).extractLsb' 0 5).signExtend 64)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 1#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_srlw (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat).extractLsb' 0 32 >>> (gpr f rs2.toNat).extractLsb' 0 5).signExtend 64)) j) default
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_sraw (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x20#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat ((((gpr f rs1.toNat).extractLsb' 0 32).sshiftRight ((gpr f rs2.toNat).extractLsb' 0 5).toNat).signExtend 64)) j) default
      [⟨4, (0x20#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

end JuicySteak.Proc
