/-
A single-threaded Linux user process as an Iris language.

The process is one RISC-V hart in User mode running the Sail model, one
event at a time, exactly as in MachCSL's `hartStep`, but over the process's
own address space (`Proc.Mem`) instead of the machine's TSO memory:

* a memory access is answered iff its whole footprint is mapped with the
  right protection (X for a fetch, R for a load, W -- and R -- for a store
  or an AMO); memory is sequentially consistent (one hart, no devices);
* a fetch also needs its footprint clean: not written since the last
  successful `riscv_flush_icache` (`Mem.fetchable`), since the instruction
  cache is not coherent with stores;
* at the cycle boundary, an `ecall` at the PC is executed atomically by the
  kernel according to the syscall contract (`Proc.sysStep`), instead of the
  model's trap;
* everything that would make Linux deliver a fatal signal has no step: any
  trap out of User mode (illegal instruction, misaligned or faulting access,
  `ebreak`, ...), a failed Sail assertion, an access to unmapped or
  protected memory, an unsupported syscall.

So `NotStuck` for every reachable configuration is the statement "the
process never crashes": it either runs forever or exits via `exit_group`.
-/
import SafeJIT.Proc.Syscall
import SafeJIT.RV.MachCSL.AccessKind
import SafeJIT.RV.MachCSL.BootRun
import Iris.ProgramLogic.Language
import LeanRV64D.Step

namespace SafeJIT.Proc

open Sail Sail.ArchSem
open LeanRV64D
open MachCSL (BootRegs akIfetch akExcl)

abbrev Regs := BootRegs

structure PState where
  regs : Regs
  mem : Mem
  os : OS

abbrev PState.setReg (σ : PState) (r : Register) (v : RegisterType r) : PState :=
  { σ with regs := σ.regs.set r v }

/-- One fetch/decode/execute cycle of the Sail model.  No clock tick: the
process runs with `mie = 0`, which User mode cannot change, so no interrupt
is ever taken. -/
noncomputable def cycle : SailM Unit := do
  let _ ← Functions.try_step 0 false
  pure ()

/-- The process: the rest of its current cycle, or its exit status. -/
inductive Expr where
  | run (m : SailM Unit)
  | exited (code : Byte)

abbrev Val := Byte

/-- The process at a cycle boundary. -/
def Loop : Expr := .run (pure ())

/-- The process emits no observations; its output is in `OS.out`. -/
abbrev Obs := Empty

/-- The effects of a Sail computation: an ISA event, a failure (a Sail
assertion, …), or a finite choice (Sail's undefined values). -/
abbrev Eff := (Except (Sail.Error exception) InstructionEffect) ⊕ FinChoice

/-- The physical address of a memory request. -/
abbrev _root_.Sail.ArchSem.MemRequest.pa (req : MemRequest) : Addr := req.address

/-- `isaStep o σ v σ'`: ISA event `o` is answered with `v`, moving to `σ'`. -/
abbrev isaStep (o : InstructionEffect) (σ : PState) : o.ret → PState → Prop :=
  match o with
  | .regRead r _ => fun v σ' => v = σ.regs r ∧ σ' = σ
  -- leaving User mode is a trap: the process would be killed
  | .regWrite .cur_privilege _ p => fun _ σ' => p = .User ∧ σ' = σ.setReg .cur_privilege p
  | .regWrite r _ v => fun _ σ' => σ' = σ.setReg r v
  | .memRead req => fun v σ' =>
      σ' = σ ∧ ∃ w, σ.mem.load req.pa req.size = some w ∧ v = .ok (w, 0) ∧
        (if akIfetch req.accessKind then σ.mem.fetchable req.pa req.size
         else if akExcl req.accessKind then
           σ.mem.readable req.pa req.size ∧ σ.mem.writable req.pa req.size
         else σ.mem.readable req.pa req.size)
  | .memWrite req w _ => fun v σ' =>
      σ.mem.readable req.pa req.size ∧ σ.mem.writable req.pa req.size ∧
        v = .ok () ∧ σ' = { σ with mem := σ.mem.store req.pa req.size w }
  | .memWriteAnnounce _ => fun _ σ' => σ' = σ
  | .barrier _ => fun _ σ' => σ' = σ
  | .cacheOp _ => fun _ σ' => σ' = σ
  | .tlbOp _ => fun _ σ' => σ' = σ
  | .clockCycle => fun _ σ' => σ' = σ
  | .getCycleCount => fun v σ' => v = (0 : Nat) ∧ σ' = σ
  | .translationStart _ => fun _ σ' => σ' = σ
  | .translationEnd _ => fun _ σ' => σ' = σ
  | .archException _ => fun _ σ' => σ' = σ
  | .returnException => fun _ σ' => σ' = σ
  | .printMessage _ => fun _ σ' => σ' = σ

/-- `evStep o σ v σ'`: effect `o` is answered with `v`, moving to `σ'`.  A
failure has no answer; a choice may be answered with any value. -/
abbrev evStep : (o : Eff) → PState → Effect.ret o → PState → Prop
  | .inl (.error _), _ => fun _ _ => False
  | .inl (.ok o), σ => isaStep o σ
  | .inr _, σ => fun _ σ' => σ' = σ

/-- The encoding of `ecall`. -/
def ecallInsn : BitVec 32 := 0x00000073

/-- The PC fetches an `ecall`. -/
def atEcall (σ : PState) : Prop :=
  σ.mem.fetchable (σ.regs .PC) 4 ∧ σ.mem.load (σ.regs .PC) 4 = some ecallInsn

/-- Syscall argument `i` (`a0 .. a5`). -/
def sysArg (f : Regs) : Nat → BitVec 64
  | 0 => f .x10 | 1 => f .x11 | 2 => f .x12 | 3 => f .x13 | 4 => f .x14 | 5 => f .x15
  | _ => 0

/-- The kernel's handling of the `ecall` at the PC. -/
def syscallStep (σ : PState) (e' : Expr) (σ' : PState) : Prop :=
  ∃ o, sysStep (σ.regs .x17) (sysArg σ.regs) σ.mem σ.os o ∧
    match o with
    | .exit c => e' = .exited c ∧ σ' = σ
    | .ret r μ os =>
        e' = Loop ∧
        σ' = { regs := (σ.regs.set .x10 r).set .PC (σ.regs .PC + 4), mem := μ, os := os }

/-- One step of the process. -/
def procStep : Expr → PState → Expr → PState → Prop
  | .exited _, _, _, _ => False
  | .run (.pure _), σ, e', σ' =>
      (atEcall σ ∧ syscallStep σ e' σ') ∨ (¬ atEcall σ ∧ e' = .run cycle ∧ σ' = σ)
  | .run (.impure o k), σ, e', σ' => ∃ v, e' = .run (k v) ∧ evStep o σ v σ'

def primStep : Expr × PState → List Obs → Expr × PState × List Expr → Prop
  | (e, σ), obs, (e', σ', efs) => obs = [] ∧ efs = [] ∧ procStep e σ e' σ'

open Iris.ProgramLogic

instance : PrimStep Expr PState (List Obs) := ⟨primStep⟩

instance : ToVal Expr Val where
  toVal | .exited c => some c | .run _ => none
  ofVal c := .exited c
  coe_of_toVal_eq_some {e v} h := by cases e <;> simp_all
  toVal_coe _ := rfl

instance : Language Expr PState Obs Val where
  val_stuck {e σ obs e' σ' efs} h := by
    cases e with
    | run m => rfl
    | exited c => exact absurd h.2.2 (by simp [procStep])

end SafeJIT.Proc
