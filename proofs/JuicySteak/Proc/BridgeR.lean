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
theorem cycle_sub (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x20#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat - gpr f rs2.toNat)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0x20#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_sll (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 1#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat <<< (gpr f rs2.toNat).extractLsb' 0 6)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 1#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_slt (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 2#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (if (gpr f rs1.toNat).slt (gpr f rs2.toNat) then 1 else 0)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 2#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_sltu (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 3#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (if gpr f rs1.toNat < gpr f rs2.toNat then 1 else 0)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 3#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_xor (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 4#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat ^^^ gpr f rs2.toNat)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 4#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_or (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 6#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat ||| gpr f rs2.toNat)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 6#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_and (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 7#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat &&& gpr f rs2.toNat)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 7#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_srl (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat >>> (gpr f rs2.toNat).extractLsb' 0 6)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_sra (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x20#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x33#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat ((gpr f rs1.toNat).sshiftRight ((gpr f rs2.toNat).extractLsb' 0 6).toNat)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0x20#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x33#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_addw (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat).extractLsb' 0 32 + (gpr f rs2.toNat).extractLsb' 0 32).signExtend 64)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_subw (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x20#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat).extractLsb' 0 32 - (gpr f rs2.toNat).extractLsb' 0 32).signExtend 64)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0x20#7 ++ rs2 ++ rs1 ++ 0#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_sllw (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 1#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat).extractLsb' 0 32 <<< (gpr f rs2.toNat).extractLsb' 0 5).signExtend 64)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 1#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_srlw (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat).extractLsb' 0 32 >>> (gpr f rs2.toNat).extractLsb' 0 5).signExtend 64)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

set_option maxHeartbeats 0 in
theorem cycle_sraw (orc : Orc) (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (htx : TextPC pc) (rd rs1 rs2 : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x20#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x3b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        (∀ j, gpr f' j = gpr (setGpr f rd.toNat ((((gpr f rs1.toNat).extractLsb' 0 32).sshiftRight ((gpr f rs2.toNat).extractLsb' 0 5).toNat).signExtend 64)) j) ∧
        ∀ j, fpr f' j = fpr f j) orc
      [⟨4, (0x20#7 ++ rs2 ++ rs1 ++ 5#3 ++ rd ++ 0x3b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hpcr⟩ := htx
  rcases hpcr with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> (
    twalk
    alu_leaf rd)

end JuicySteak.Proc
