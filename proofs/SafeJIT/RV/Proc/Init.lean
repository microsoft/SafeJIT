/-
The initial state of the process: what `execve` of a static ELF establishes.

REGISTERS.  Following xv6iris's `bootProg`, the register file is the result
of RUNNING a Sail program over an arbitrary ("garbage") register file:

1. xv6iris's board writes with our PMA table (`boardInit`), then the
   model's own `init_model` (configuration check + privileged-spec reset);
2. `execWrites`: the short, explicit list of what the kernel establishes
   before it first returns to the process.  This list is TRUSTED: each line
   is a claim about Linux's riscv64 `start_thread` / FP setup, or about how
   the process language abstracts the kernel's MMU (`satp`, PMP, PMA).

MEMORY.  The loadable segments of the ELF at their addresses with their
protections, and a read-write stack holding the System V initial frame
(`argc`, `argv[]`, `NULL`, ...).  Anything else may or may not be mapped
(e.g. the vDSO): the process must not rely on it.  Nothing is mapped at or
above 2^56 or in the model's CLINT (`Mem.Sane`).

KERNEL.  stdin/stdout/stderr on fds 0/1/2, nothing else open, nothing
written yet, and an arbitrary file system.
-/
import SafeJIT.RV.Proc.Lang
import SafeJIT.RV.MachCSL.ArchReset

namespace SafeJIT.Proc

open Sail Sail.ArchSem
open LeanRV64D LeanRV64D.Functions
open MachCSL (BootRegs bootRun boardInit)
open Register

/-- Attributes of ordinary memory, as in xv6iris's `bootPMA` RAM region.
Protection is enforced by the process language instead (see `Proc.Mem`). -/
def mainAttrs : PMA where
  mem_type := .MainMemory
  cacheable := true
  coherent := true
  executable := true
  readable := true
  writable := true
  read_idempotent := true
  write_idempotent := true
  misaligned_exceptions :=
    { load_store := none, vector := none, amo := .AccessFault, lrsc := .AccessFault }
  atomic_support := .AMOCASQ
  reservability := .RsrvEventual
  supports_cbo_zero := true
  supports_pte_read := true
  supports_pte_write := true
  misaligned_atomicity_granule_size_exp := 4
  vector_misaligned_atomicity_granule_size_exp := 4

/-- Attributes of the CLINT, as in xv6iris's `bootPMA`. -/
def clintAttrs : PMA where
  mem_type := .IOMemory
  cacheable := false
  coherent := true
  executable := false
  readable := true
  writable := true
  read_idempotent := false
  write_idempotent := false
  misaligned_exceptions :=
    { load_store := none, vector := none, amo := .AccessFault, lrsc := .AccessFault }
  atomic_support := .AMONone
  reservability := .RsrvNone
  supports_cbo_zero := false
  supports_pte_read := false
  supports_pte_write := false
  misaligned_atomicity_granule_size_exp := 0
  vector_misaligned_atomicity_granule_size_exp := 0

/-- Main memory everywhere below 2^56 except the CLINT, which the model's
configuration check requires to be an I/O region.  The process never maps
the CLINT or anything at or above 2^56 (`Mem.Sane`). -/
def userPMA : List PMA_Region :=
  [{ base := 0#64, size := BitVec.ofNat 64 Mem.clintBase, attributes := mainAttrs,
     include_in_device_tree := false },
   { base := BitVec.ofNat 64 Mem.clintBase, size := BitVec.ofNat 64 Mem.clintSize,
     attributes := clintAttrs, include_in_device_tree := false },
   { base := BitVec.ofNat 64 (Mem.clintBase + Mem.clintSize),
     size := BitVec.ofNat 64 (2 ^ 56 - (Mem.clintBase + Mem.clintSize)),
     attributes := mainAttrs, include_in_device_tree := false }]

/-- `mstatus.FS = Dirty` (and the summary bit `SD`): Linux enables the FPU for
every process.  Starting out Dirty makes the FPR writes' `dirty_fd_context`
a no-op, so `mstatus` stays constant; U-mode cannot observe the difference. -/
def mstatusFS : BitVec 64 := 0x8000000000006000#64

/-- `pmpcfg` entry: TOR, R, W, X. -/
def pmpTorRWX : BitVec 8 := 0x0F#8

/-- PMP addresses: entry 0 tops out at 2^56; the rest are unused. -/
def pmpaddrUser : Vector (BitVec 64) 64 :=
  (Vector.replicate 64 0#64).set 0 (BitVec.ofNat 64 (2 ^ 54 - 1))

/-- PMP configuration: entry 0 is TOR RWX; all others are off. -/
def pmpcfgUser : Vector (BitVec 8) 64 := (Vector.replicate 64 0#8).set 0 pmpTorRWX

/-- THE KERNEL'S EXEC WRITES (trusted).  The entry and initial stack pointer
come from the ELF header and the kernel's stack placement. -/
def execWrites (entry sp : BitVec 64) : SailM Unit := do
  -- FPU on, rounding mode RNE, no accrued flags
  let s ← readReg mstatus
  writeReg mstatus (s ||| mstatusFS)
  writeReg fcsr 0#32
  -- the MMU is abstracted by the process language: no translation, and one
  -- PMP entry letting User mode reach every address
  writeReg satp 0#64
  writeReg pmpaddr_n pmpaddrUser
  writeReg pmpcfg_n pmpcfgUser
  -- no interrupts reach the process (signals are out of scope): none enabled
  -- and none pending
  writeReg mie 0#64
  writeReg mip 0#64
  writeReg sig_meip 0#1
  writeReg sig_seip 0#1
  -- the model recomputes `mip` from the CLINT at every step: no software
  -- interrupt and a timer that never expires (the process runs with no clock
  -- tick, so `mtime` stays put)
  writeReg msip 0#32
  writeReg mtime 0#64
  writeReg mtimecmp (BitVec.allOnes 64)
  -- model-internal bookkeeping (not architectural state): no trigger CSR
  -- write is pending; the model asserts this at every step while Sdtrig is off
  writeReg written_trigger_index none
  -- machine-mode counter configuration (invisible to the process, which
  -- never reads the counters): nothing inhibited or filtered
  writeReg mcountinhibit 0#32
  writeReg minstretcfg 0#64
  -- enter User mode at the ELF entry point with the initial stack
  writeReg cur_privilege .User
  writeReg PC entry
  writeReg nextPC entry
  writeReg x2 sp

/-- The whole register-side exec program. -/
def execProg (entry sp : BitVec 64) : SailM Unit := do
  boardInit 0#64 userPMA
  init_model ""
  execWrites entry sp

/-- The register files exec can produce. -/
def InitRegs (entry sp : BitVec 64) (f : Regs) : Prop :=
  ∃ garbage : BootRegs, bootRun (execProg entry sp) garbage = some ((), f)

/-- A loadable ELF segment: `filesz` bytes of `data`, zero-filled to
`memsz`, at `vaddr` with protection `perm`. -/
structure Segment where
  vaddr : Addr
  memsz : Nat
  data : List Byte
  perm : Perm

/-- The segment is mapped as loaded. -/
def Segment.loaded (s : Segment) (μ : Mem) : Prop :=
  ∀ i < s.memsz, μ (s.vaddr + BitVec.ofNat 64 i) = some ⟨s.perm, s.data.getD i 0⟩

/-- The System V initial stack frame at `sp`: `argc`, the `argv` pointers to
C strings, and the terminating `NULL`, all inside the read-write stack
`[lo, hi)`.  Linux copies the strings onto the stack too, above the frame.
On riscv64 Linux places the stack just below
`STACK_TOP`, randomised by at most 1 GiB (`STACK_RND_MASK`).  `STACK_TOP` is
`DEFAULT_MAP_WINDOW` (`2^38` on Sv39, `2^47` on Sv48/Sv57) since Linux 6.6 and
`TASK_SIZE` (up to `2^56` on Sv57) before, so `[lo, hi)` lies in
`[2^37, 2^56)`, far above the image; the program checks that what it uses lies
below `Sys.userTop`.  Linux limits `argc` to `MAX_ARG_STRINGS < 2^31`. -/
def StackFrame (μ : Mem) (sp lo hi : Addr) (argv : List (List Byte)) : Prop :=
  2 ^ 37 ≤ lo.toNat ∧ hi.toNat ≤ Sys.taskTop ∧
  sp.toNat % 16 = 0 ∧ lo.toNat ≤ sp.toNat ∧ sp.toNat + 8 * (argv.length + 2) ≤ hi.toNat ∧
  (∀ x : Addr, lo.toNat ≤ x.toNat → x.toNat < hi.toNat →
      ∃ v, μ x = some ⟨⟨true, true, false⟩, v⟩) ∧
  μ.load sp 8 = some (BitVec.ofNat 64 argv.length) ∧
  (∀ i (h : i < argv.length), ∃ p : Addr,
      μ.load (sp + BitVec.ofNat 64 (8 * (i + 1))) 8 = some p ∧ μ.cstring p argv[i] ∧
      lo.toNat ≤ p.toNat ∧ p.toNat + argv[i].length + 1 ≤ hi.toNat) ∧
  μ.load (sp + BitVec.ofNat 64 (8 * (argv.length + 1))) 8 = some 0 ∧
  argv.length < 2 ^ 31

/-- The initial kernel state for file system `fs`. -/
def initOS (fs : List Byte → Option (List Byte)) : OS where
  fs := fs
  fds n := if n = 0 then some .input else if n = 1 then some (.out 1)
    else if n = 2 then some (.out 2) else none
  out := []

/-- The initial states of a process executing the static ELF with entry
point `entry` and segments `segs` on arguments `argv`. -/
def Init (entry : Addr) (segs : List Segment) (argv : List (List Byte))
    (fs : List Byte → Option (List Byte)) (σ : PState) : Prop :=
  ∃ sp lo hi, InitRegs entry sp σ.regs ∧
    (∀ s ∈ segs, s.loaded σ.mem) ∧
    StackFrame σ.mem sp lo hi argv ∧
    σ.mem.Sane ∧
    -- exec starts with a coherent instruction cache: nothing is stale
    (∀ a, σ.mem.dirty a = false) ∧
    (∀ a ∈ argv, 0 ∉ a) ∧
    σ.os = initOS fs

end SafeJIT.Proc
