import JuicySteak.Proc.Init
import MachCSL.BootInitModel
import MachCSL.WpPmpDefs

namespace JuicySteak.Proc

open Sail Sail.ConcurrencyInterfaceV1
open LeanRV64D LeanRV64D.Functions
open MachCSL

theorem bootFin_init_model_user (f : BootRegs) (hb : bootBoardOk 0#64 userPMA f) :
    BootFin (fun _ f' => bootPost 0#64 userPMA f') (init_model "") f := by
  obtain ⟨hmisa, hmstat, hmsec, hmenv, hhtif, hpma, hpcr, hmhid, hmie, hmdl, hsenv, hsse⟩ := hb
  boot_peel [bootFin_reset_pmp]
  refine bootFin_pure _ _ _
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals boot_lk
  all_goals first | rfl | assumption | decide +kernel

/-- The register file at process entry, as far as the proofs pin it: every
configuration register the model may branch on has a concrete value; the
GPRs other than `sp`, the FPRs and the remaining CSRs are arbitrary. -/
structure ExecPost (entry sp : BitVec 64) (f : BootRegs) : Prop where
  pc : f .PC = entry
  nextPC : f .nextPC = entry
  priv : f .cur_privilege = Privilege.User
  hart : f .hart_state = HartState.HART_ACTIVE ()
  mhartid : f .mhartid = 0#64
  mstatus : f .mstatus = 0xA00002000#64
  misa : f .misa = 0x800000000014112D#64
  mseccfg : f .mseccfg = 0#64
  menvcfg : f .menvcfg = 0#64
  senvcfg : f .senvcfg = 0#64
  htif : f .htif_tohost_base = none
  elp : f .elp = landing_pad_bits_backwards landing_pad_expectation.NO_LP_EXPECTED
  pma : f .pma_regions = userPMA
  mie : f .mie = 0#64
  mideleg : f .mideleg = 0#64
  mstateen0 : f .mstateen0 = 0#64
  sstateen0 : f .sstateen0 = 0#32
  satp : f .satp = 0#64
  fcsr : f .fcsr = 0#32
  sp : f .x2 = sp
  pmpcfg0 : (f .pmpcfg_n)[0]! = pmpTorRWX
  pmpcfgOff : ∀ j, j ≠ 0 → pmpEntryOff (f .pmpcfg_n)[j]!
  pmpaddr0 : (f .pmpaddr_n)[0]! = BitVec.ofNat 64 (2 ^ 54 - 1)

theorem bootFin_execWrites (entry sp : BitVec 64) (f : BootRegs) (h : bootPost 0#64 userPMA f) :
    BootFin (fun _ f' => ExecPost entry sp f') (execWrites entry sp) f := by
  obtain ⟨hpc, hnpc, hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hhtif, help, hpma, hmie,
    hmdl, hpmp, hsenv, hms0, hss0⟩ := h
  boot_peel []
  refine bootFin_pure _ _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals boot_lk
  all_goals first | rfl | assumption | skip
  · simp
  · intro j hj
    have : ∀ (v : Vector (BitVec 8) 64) (x : BitVec 8) (h : 0 < 64),
        (v.set 0 x h)[j]! = v[j]! := by
      intro v x h
      have h0 : (0 = j) = False := propext ⟨fun e => hj e.symm, False.elim⟩
      simp only [getElem!_def, Vector.getElem?_set, h0, if_false]
    rw [this]; exact hpmp j
  · simp

theorem bootFin_execProg (entry sp : BitVec 64) (f : BootRegs) :
    BootFin (fun _ f' => ExecPost entry sp f') (execProg entry sp) f :=
  bootFin_seq _ _ _ _ _ (bootFin_boardInit _ _ f) fun _ f₁ h₁ =>
    bootFin_seq _ _ _ _ _ (bootFin_init_model_user f₁ h₁) fun _ f₂ h₂ =>
      bootFin_execWrites entry sp f₂ h₂

/-- Some register file (the power-on contents are arbitrary). -/
def someRegs : BootRegs := fun r => by cases r <;> exact default

/-- `InitRegs` is satisfiable: exec always produces a register file. -/
theorem initRegs_nonempty (entry sp : BitVec 64) : ∃ f, InitRegs entry sp f := by
  obtain ⟨_, f', h, _⟩ := bootFin_execProg entry sp someRegs
  exact ⟨f', _, h⟩

theorem execPost_of_initRegs {entry sp : BitVec 64} {f : BootRegs} (h : InitRegs entry sp f) :
    ExecPost entry sp f := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨_, f', h', hq⟩ := bootFin_execProg entry sp g
  rw [hg] at h'; cases h'; exact hq

end JuicySteak.Proc
