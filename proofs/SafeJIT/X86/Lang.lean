/-
A single-threaded Linux user process on x86-64 as an Iris language.

The x86-64 counterpart of `SafeJIT.Proc.Lang`.  The process is one
sail-x86 processor in 64-bit mode at CPL 3 with paging off, running the
model's `step` one event at a time over the process's own address space
(`Proc.Mem`):

* a memory access is answered iff its whole footprint is mapped with the
  right protection: X for a fetch, R for a read, W and R for a write.
  the model issues every access (including the parts of a locked
  read-modify-write) as an ArchSem memory event, with `juicy_splice.sail`
  making linear addresses physical; memory is sequentially consistent (one
  processor, no devices);
* at the cycle boundary, a `syscall` (`0F 05`) at RIP is executed atomically
  by the kernel according to the syscall contract (`X86.sysStep`), instead
  of the model's SYSCALL, which would call the harness;
* everything that would make Linux deliver a fatal signal has no step: any
  exception (the user-mode model records it by setting `fault_pending`), a
  change of mode, CPL or run state, a failed Sail assertion (including the
  harness hooks the engine must not reach, `juicy_splice.sail`), an access
  to unmapped or protected memory, an unsupported syscall, and a `syscall`
  with TF set (Linux would then deliver SIGTRAP).

So `NotStuck` for every reachable configuration is the statement "the
process never crashes": it either runs forever or exits via `exit_group`.
-/
import SafeJIT.X86.Syscall
import Iris.ProgramLogic.Language
import LeanX86

namespace SafeJIT.X86

open Sail Sail.ArchSem
open LeanX86
open SafeJIT.Proc (Addr Byte Mem OS SysOutcome)

/-- The register file. -/
abbrev Regs := (r : Register) → RegisterType r

/-- Update one register. -/
def Regs.set (f : Regs) (r : Register) (v : RegisterType r) : Regs :=
  fun r' => if h : r' = r then h ▸ v else f r'

@[simp] theorem Regs.set_same (f : Regs) (r : Register) (v : RegisterType r) :
    f.set r v r = v := by
  simp [Regs.set]

theorem Regs.set_other (f : Regs) (r r' : Register) (v : RegisterType r) (h : r' ≠ r) :
    f.set r v r' = f r' := by
  simp [Regs.set, h]

/-- General-purpose register `i` (0 = RAX, 1 = RCX, 2 = RDX, 4 = RSP, ...). -/
def Regs.gpr (f : Regs) (i : Fin 16) : BitVec 64 := (f .GPR)[i]

structure PState where
  regs : Regs
  mem : Mem
  os : OS

abbrev PState.setReg (σ : PState) (r : Register) (v : RegisterType r) : PState :=
  { σ with regs := σ.regs.set r v }

/-- The model's access kinds. -/
abbrev AK := x86_mem_acc

/-- An instruction fetch. -/
def akIfetch (a : AK) : Bool := a.access_type matches .AT_ifetch

/-- The access kind of an instruction fetch. -/
abbrev akFetch : AK := { access_type := .AT_ifetch, locked := false }

/-- The access kind of a data access outside a locked instruction. -/
abbrev akData : AK := { access_type := .AT_data, locked := false }

/-- One instruction of the Sail model.  The process runs with
`system_mode = false`, so no interrupt or SMI is ever taken and an
exception is recorded in `fault_pending` instead of being delivered. -/
def cycle : SailM Unit := Functions.step ()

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
  -- an exception: Linux would deliver a fatal signal
  | .regWrite .fault_pending _ b => fun _ σ' => b = (false : RegisterType .fault_pending) ∧ σ' = σ.setReg .fault_pending b
  -- leaving 64-bit CPL 3 or stopping (HLT) cannot happen without an exception
  | .regWrite .cur_cpl _ c => fun _ σ' => c = (3 : RegisterType .cur_cpl) ∧ σ' = σ.setReg .cur_cpl c
  | .regWrite .cur_mode _ m => fun _ σ' => m = .LongMode ∧ σ' = σ.setReg .cur_mode m
  | .regWrite .system_state _ s => fun _ σ' => s = .SysRunning ∧ σ' = σ.setReg .system_state s
  | .regWrite r _ v => fun _ σ' => σ' = σ.setReg r v
  | .memRead req => fun v σ' =>
      σ' = σ ∧ ∃ w, σ.mem.load req.pa req.size = some w ∧ v = .ok (w, 0) ∧
        (if akIfetch req.accessKind then σ.mem.executable req.pa req.size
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

/-- The encoding of `syscall` (`0F 05`), little-endian. -/
def syscallInsn : BitVec 16 := 0x050F

/-- RIP fetches a `syscall`. -/
def atSyscall (σ : PState) : Prop :=
  σ.mem.executable (σ.regs .RIP) 2 ∧ σ.mem.load (σ.regs .RIP) 2 = some syscallInsn

/-- Syscall argument `i` (`rdi, rsi, rdx, r10, r8, r9`). -/
def sysArg (f : Regs) : Nat → BitVec 64
  | 0 => f.gpr 7 | 1 => f.gpr 6 | 2 => f.gpr 2 | 3 => f.gpr 10 | 4 => f.gpr 8 | 5 => f.gpr 9
  | _ => 0

/-- The GPRs after a syscall returning `r`: the result in RAX, and RCX and R11
clobbered (Linux leaves the return address and RFLAGS there; the contract
does not promise which).  All other registers, the flags included, are
preserved. -/
def sysRetGprs (f : Regs) (r rcx r11 : BitVec 64) : Vector (BitVec 64) 16 :=
  (((f .GPR).set 0 r).set 1 rcx).set 11 r11

/-- The kernel's handling of the `syscall` at RIP.  With TF set, Linux would
deliver SIGTRAP after it, killing the process. -/
def syscallStep (σ : PState) (e' : Expr) (σ' : PState) : Prop :=
  σ.regs .TF = 0 ∧
  ∃ o, sysStep (σ.regs.gpr 0) (sysArg σ.regs) σ.mem σ.os o ∧
    match o with
    | .exit c => e' = .exited c ∧ σ' = σ
    | .ret r μ os =>
        e' = Loop ∧ ∃ rcx r11,
        σ' = { regs := (σ.regs.set .GPR (sysRetGprs σ.regs r rcx r11)).set .RIP (σ.regs .RIP + 2),
               mem := μ, os := os }

/-- One step of the process. -/
def procStep : Expr → PState → Expr → PState → Prop
  | .exited _, _, _, _ => False
  | .run (.pure _), σ, e', σ' =>
      (atSyscall σ ∧ syscallStep σ e' σ') ∨ (¬ atSyscall σ ∧ e' = .run cycle ∧ σ' = σ)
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

end SafeJIT.X86
