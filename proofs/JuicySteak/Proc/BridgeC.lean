import JuicySteak.Proc.Bridge

/-!
# ISA bridge: control transfer (branches, JAL, JALR)

Immediates are given as the raw instruction fields, in the order the decoder
reassembles them. A branch's new `PC` is an `if` on the abstract condition. `jalr`
clears bit 0 of the target. Leaves are closed by `ctl_leaf`.
-/

namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem cycle_beq (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rs1 rs2 : BitVec 5)
    (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (a ++ b ++ rs2 ++ rs1 ++ 0#3 ++ c ++ d ++ 0x63#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = (if gpr f rs1.toNat = gpr f rs2.toNat then pc + (a ++ d ++ b ++ c ++ 0#1).signExtend 64 else pc + 4) ∧ f' .nextPC = f' .PC ∧
        ∀ j, gpr f' j = gpr f j) default
      [⟨4, (a ++ b ++ rs2 ++ rs1 ++ 0#3 ++ c ++ d ++ 0x63#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  ctl_leaf

set_option maxHeartbeats 0 in
theorem cycle_bne (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rs1 rs2 : BitVec 5)
    (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (a ++ b ++ rs2 ++ rs1 ++ 1#3 ++ c ++ d ++ 0x63#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = (if gpr f rs1.toNat ≠ gpr f rs2.toNat then pc + (a ++ d ++ b ++ c ++ 0#1).signExtend 64 else pc + 4) ∧ f' .nextPC = f' .PC ∧
        ∀ j, gpr f' j = gpr f j) default
      [⟨4, (a ++ b ++ rs2 ++ rs1 ++ 1#3 ++ c ++ d ++ 0x63#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  ctl_leaf

set_option maxHeartbeats 0 in
theorem cycle_blt (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rs1 rs2 : BitVec 5)
    (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (a ++ b ++ rs2 ++ rs1 ++ 4#3 ++ c ++ d ++ 0x63#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = (if (gpr f rs1.toNat).slt (gpr f rs2.toNat) then pc + (a ++ d ++ b ++ c ++ 0#1).signExtend 64 else pc + 4) ∧ f' .nextPC = f' .PC ∧
        ∀ j, gpr f' j = gpr f j) default
      [⟨4, (a ++ b ++ rs2 ++ rs1 ++ 4#3 ++ c ++ d ++ 0x63#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  ctl_leaf

set_option maxHeartbeats 0 in
theorem cycle_bge (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rs1 rs2 : BitVec 5)
    (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (a ++ b ++ rs2 ++ rs1 ++ 5#3 ++ c ++ d ++ 0x63#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = (if !(gpr f rs1.toNat).slt (gpr f rs2.toNat) then pc + (a ++ d ++ b ++ c ++ 0#1).signExtend 64 else pc + 4) ∧ f' .nextPC = f' .PC ∧
        ∀ j, gpr f' j = gpr f j) default
      [⟨4, (a ++ b ++ rs2 ++ rs1 ++ 5#3 ++ c ++ d ++ 0x63#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  ctl_leaf

set_option maxHeartbeats 0 in
theorem cycle_bltu (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rs1 rs2 : BitVec 5)
    (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (a ++ b ++ rs2 ++ rs1 ++ 6#3 ++ c ++ d ++ 0x63#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = (if gpr f rs1.toNat < gpr f rs2.toNat then pc + (a ++ d ++ b ++ c ++ 0#1).signExtend 64 else pc + 4) ∧ f' .nextPC = f' .PC ∧
        ∀ j, gpr f' j = gpr f j) default
      [⟨4, (a ++ b ++ rs2 ++ rs1 ++ 6#3 ++ c ++ d ++ 0x63#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  ctl_leaf

set_option maxHeartbeats 0 in
theorem cycle_bgeu (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rs1 rs2 : BitVec 5)
    (a : BitVec 1) (b : BitVec 6) (c : BitVec 4) (d : BitVec 1) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (a ++ b ++ rs2 ++ rs1 ++ 7#3 ++ c ++ d ++ 0x63#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = (if ¬ gpr f rs1.toNat < gpr f rs2.toNat then pc + (a ++ d ++ b ++ c ++ 0#1).signExtend 64 else pc + 4) ∧ f' .nextPC = f' .PC ∧
        ∀ j, gpr f' j = gpr f j) default
      [⟨4, (a ++ b ++ rs2 ++ rs1 ++ 7#3 ++ c ++ d ++ 0x63#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  ctl_leaf

set_option maxHeartbeats 0 in
theorem cycle_jal (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd : BitVec 5)
    (a : BitVec 1) (b : BitVec 10) (c : BitVec 1) (d : BitVec 8) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (a ++ b ++ c ++ d ++ rd ++ 0x6f#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = pc + (a ++ d ++ c ++ b ++ 0#1).signExtend 64 ∧ f' .nextPC = f' .PC ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (pc + 4)) j) default
      [⟨4, (a ++ b ++ c ++ d ++ rd ++ 0x6f#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  ctl_leaf

set_option maxHeartbeats 0 in
theorem cycle_jalr (f : BootRegs) (pc : BitVec 64) (hc : Cfg f) (hpc : f .PC = pc)
    (hnpc : f .nextPC = pc) (htx : TextPC pc) (rd rs1 : BitVec 5) (imm : BitVec 12) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 0#3 ++ rd ++ 0x67#7 : BitVec 32)] ∧
        Cfg f' ∧ f' .PC = (gpr f rs1.toNat + imm.signExtend 64) &&& ~~~1#64 ∧ f' .nextPC = f' .PC ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (pc + 4)) j) default
      [⟨4, (imm ++ rs1 ++ 0#3 ++ rd ++ 0x67#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hpmpc, hpmpa⟩ := id hc
  obtain ⟨hal, hlo, hhi⟩ := htx
  twalk
  ctl_leaf

end JuicySteak.Proc
