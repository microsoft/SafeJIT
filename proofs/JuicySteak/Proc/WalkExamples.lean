/-
Regression examples for `twalk`: whole `cycle`s of the Sail model, from `ExecPost`,
walked symbolically (`TFin`).
* `t1`: `addi a0,a0,1` at a concrete pc;
* `t2`: the same at a symbolic, aligned pc in the text range;
* `tld`: `ld a0,8(sp)` at symbolic pc and sp: `a0` receives the memory answer;
* `tsd`: `sd a0,8(sp)`: the trace is the fetch followed by the store of `a0` at `sp+8`.
-/
import JuicySteak.Symbols
import JuicySteak.Proc.TWalkTac
import JuicySteak.Proc.WalkLemmas
import JuicySteak.Proc.InitRegs

namespace JuicySteak.Proc
open Sail LeanRV64D LeanRV64D.Functions MachCSL

set_option maxHeartbeats 0 in
theorem t1 (f : BootRegs) (sp : BitVec 64) (h : ExecPost &__ehdr_start#64 sp f) :
    TFin (fun _ f' _ _ => f' .x10 = f .x10 + 1) default [⟨4, 0x00150513#32⟩] f cycle := by
  obtain ⟨hpc, hnpc, hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hsp, hpmpc, hpmpa⟩ := h
  twalk
  simp only [BootRegs.set]
  rfl

set_option maxHeartbeats 0 in
theorem t2 (f : BootRegs) (pc sp : BitVec 64) (h : ExecPost pc sp f)
    (hal : pc % 4 = 0) (hlo : &__ehdr_start#64 ≤ pc) (hhi : pc < 0x50000000#64) :
    TFin (fun _ f' _ _ => f' .x10 = f .x10 + 1) default [⟨4, 0x00150513#32⟩] f cycle := by
  obtain ⟨hpc, hnpc, hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hsp, hpmpc, hpmpa⟩ := h
  twalk
  simp only [BootRegs.set]
  rfl

set_option maxHeartbeats 0 in
theorem tld (f : BootRegs) (pc sp : BitVec 64) (v : BitVec 64) (h : ExecPost pc sp f)
    (hal : pc % 4 = 0) (hlo : &__ehdr_start#64 ≤ pc) (hhi : pc < 0x50000000#64)
    (hsal : sp % 8 = 0) (hslo : &__ehdr_start#64 ≤ sp) (hshi : sp < 0x00F0000000000000#64) :
    TFin (fun _ f' _ _ => f' .x10 = v) default [⟨4, 0x00813503#32⟩, ⟨8, v⟩] f cycle := by
  obtain ⟨hpc, hnpc, hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hsp, hpmpc, hpmpa⟩ := h
  twalk
  simp only [BootRegs.set, reduceCtorEq, dite_false, dite_true, extend_value]
  twalk_fold
  twalk_norm
  twalk_fold
  bv_decide

set_option maxHeartbeats 0 in
theorem tsd (f : BootRegs) (pc sp : BitVec 64) (h : ExecPost pc sp f)
    (hal : pc % 4 = 0) (hlo : &__ehdr_start#64 ≤ pc) (hhi : pc < 0x50000000#64)
    (hsal : sp % 8 = 0) (hslo : &__ehdr_start#64 ≤ sp) (hshi : sp < 0x00F0000000000000#64) :
    TFin (fun _ f' _ evs => evs = [.read (.AK_ifetch ()) pc 4 0x00A13423#32, .write (sp + 8) 8 (f .x10)] ∧ f' .x10 = f .x10) default [⟨4, 0x00A13423#32⟩] f cycle := by
  obtain ⟨hpc, hnpc, hpriv, hhart, hmhid, hmstat, hmisa, hmsec, hmenv, hsenv, hhtif, help, hpma,
    hmie, hmip, hmeip, hseip, hmci, hmic, hmdl, hms0, hss0, hsatp, hfcsr, hsp, hpmpc, hpmpa⟩ := h
  twalk
  simp only [BootRegs.set, reduceCtorEq, dite_false]
  twalk_fold
  twalk_norm
  twalk_fold
  simp only [List.cons.injEq, MemEv.read.injEq, MemEv.write.injEq, heq_eq_eq, and_true, true_and]
  bv_decide
end JuicySteak.Proc
