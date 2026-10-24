/-
ISA bridge: one Sail `cycle` on a single instruction, with symbolic register
indices and immediates, stated over the abstract register view `gpr`/`setGpr`.

Each lemma is proved by `twalk` through fetch, decode and execute of the
real Sail model.
-/
import JuicySteak.Proc.TWalkTac
import JuicySteak.Proc.WalkLemmas
import JuicySteak.Proc.InitRegs

namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

@[simp] theorem ridx_Regidx (i : BitVec 5) : ridx (.Regidx i) = i.toNat := rfl

set_option maxHeartbeats 0 in
/-- `addi rd, rs1, imm`, for all `rd`, `rs1`, `imm`. -/
theorem cycle_addi (f : BootRegs) (pc sp : BitVec 64) (h : ExecPost pc sp f)
    (hal : pc % 4 = 0) (hlo : 0x40000000#64 ≤ pc) (hhi : pc < 0x50000000#64)
    (rd rs1 : BitVec 5) (imm : BitVec 12) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 (imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7)] ∧
        f' .PC = pc + 4 ∧
        ∀ j, gpr f' j = gpr (setGpr f rd.toNat (gpr f rs1.toNat + imm.signExtend 64)) j) default
      [⟨4, (imm ++ rs1 ++ 0#3 ++ rd ++ 0x13#7 : BitVec 32)⟩] f cycle := by
  obtain ⟨hpc, hnpc, hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hsp, hpmpc, hpmpa⟩ := h
  twalk
  twalk_fold
  twalk_norm
  twalk_fold
  simp only [ridx_Regidx]
  refine ⟨by simp only [BitVec.add_zero], ?_, fun j => ?_⟩
  · simp only [BootRegs.set, reduceCtorEq, dite_false, dite_true]; rfl
  · rw [gpr_set_notGpr _ _ _ (by decide), gpr_set_notGpr _ _ _ (by decide),
      gpr_setGpr _ _ _ _ rd.isLt, gpr_setGpr _ _ _ _ rd.isLt,
      gpr_set_notGpr _ _ _ (by decide), gpr_set_notGpr _ _ _ (by decide)]
end JuicySteak.Proc
