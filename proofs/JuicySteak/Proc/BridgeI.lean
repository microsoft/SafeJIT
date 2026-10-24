import JuicySteak.Proc.Bridge

/-!
# ISA bridge: immediate ALU instructions (OP-IMM, OP-IMM-32, LUI, AUIPC)

Each lemma runs one Sail `cycle` on the instruction word with symbolic register
indices and immediates, under `Cfg`, and gives the abstract effect on the register
file. Leaves are closed by `alu_leaf`.
-/

namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_slti (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 2#3 ++ rd ++ 0x13#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (if (gpr f rs1.toNat).slt (imm.signExtend 64) then 1 else 0)) j) default
      [⟨4, (imm ++ rs1 ++ 2#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_sltiu (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 3#3 ++ rd ++ 0x13#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (if gpr f rs1.toNat < imm.signExtend 64 then 1 else 0)) j) default
      [⟨4, (imm ++ rs1 ++ 3#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_xori (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 4#3 ++ rd ++ 0x13#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat ^^^ imm.signExtend 64)) j) default
      [⟨4, (imm ++ rs1 ++ 4#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_ori (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12)
    -- `ori x0, rs1, imm` encodes the Zicbop prefetch hints, which compilers never emit
    (hrd : rd ≠ 0) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 6#3 ++ rd ++ 0x13#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat ||| imm.signExtend 64)) j) default
      [⟨4, (imm ++ rs1 ++ 6#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_andi (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 7#3 ++ rd ++ 0x13#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat &&& imm.signExtend 64)) j) default
      [⟨4, (imm ++ rs1 ++ 7#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_slli (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (shamt : BitVec 6) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#6 ++ shamt ++ rs1 ++ 1#3 ++ rd ++ 0x13#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat <<< shamt)) j) default
      [⟨4, (0#6 ++ shamt ++ rs1 ++ 1#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_srli (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (shamt : BitVec 6) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#6 ++ shamt ++ rs1 ++ 5#3 ++ rd ++ 0x13#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat >>> shamt)) j) default
      [⟨4, (0#6 ++ shamt ++ rs1 ++ 5#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_srai (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (shamt : BitVec 6) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x10#6 ++ shamt ++ rs1 ++ 5#3 ++ rd ++ 0x13#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat ((gpr f rs1.toNat).sshiftRight shamt.toNat)) j) default
      [⟨4, (0x10#6 ++ shamt ++ rs1 ++ 5#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_addiw (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 0#3 ++ rd ++ 0x1b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat + imm.signExtend 64).extractLsb' 0 32).signExtend 64)) j) default
      [⟨4, (imm ++ rs1 ++ 0#3 ++ rd ++ 0x1b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_slliw (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (shamt : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ shamt ++ rs1 ++ 1#3 ++ rd ++ 0x1b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat).extractLsb' 0 32 <<< shamt).signExtend 64)) j) default
      [⟨4, (0#7 ++ shamt ++ rs1 ++ 1#3 ++ rd ++ 0x1b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_srliw (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (shamt : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0#7 ++ shamt ++ rs1 ++ 5#3 ++ rd ++ 0x1b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (((gpr f rs1.toNat).extractLsb' 0 32 >>> shamt).signExtend 64)) j) default
      [⟨4, (0#7 ++ shamt ++ rs1 ++ 5#3 ++ rd ++ 0x1b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_sraiw (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (shamt : BitVec 5) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (0x20#7 ++ shamt ++ rs1 ++ 5#3 ++ rd ++ 0x1b#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat ((((gpr f rs1.toNat).extractLsb' 0 32).sshiftRight shamt.toNat).signExtend 64)) j) default
      [⟨4, (0x20#7 ++ shamt ++ rs1 ++ 5#3 ++ rd ++ 0x1b#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_lui (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd : BitVec 5) (imm : BitVec 20) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rd ++ 0x37#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat ((imm ++ 0#12).signExtend 64)) j) default
      [⟨4, (imm ++ rd ++ 0x37#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

set_option maxHeartbeats 0 in
theorem cycle_auipc (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd : BitVec 5) (imm : BitVec 20) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rd ++ 0x17#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + 4 ∧ f' .nextPC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (pc + (imm ++ 0#12).signExtend 64)) j) default
      [⟨4, (imm ++ rd ++ 0x17#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  alu_leaf rd

end JuicySteak.Proc
