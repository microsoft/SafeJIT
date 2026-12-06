/-
The initial state of the process on x86-64: what `execve` of a static ELF
establishes.  The counterpart of `SafeJIT.Proc.Init`.

REGISTERS.  The register file is the result of RUNNING a Sail program over an
arbitrary ("garbage") register file, with every `undefined` value arbitrary
(`RegRun`):

1. the model's own `initialize_registers` (every register without a declared
   initial value becomes undefined);
2. `resetWrites`: the declared initial values (`register r : t = v` in the
   Sail source), which the Lean backend drops;
3. `x87_init` (FNINIT) and `enable_features_v1` (the pinned CPU profile), as
   sail-x86's user-mode emulator does;
4. `execWrites`: the short, explicit list of what the kernel establishes
   before it first returns to the process.  This list is TRUSTED: each line is
   a claim about Linux's x86-64 `start_thread` and FPU initialisation, or
   about how the process language abstracts the kernel (paging off,
   user-mode exception reporting).

MEMORY.  The loadable segments of the ELF at their addresses with their
protections, and a read-write stack holding the System V initial frame
(`argc`, `argv[]`, `NULL`, ...).  Anything else may or may not be mapped (the
vDSO, `envp`, `auxv`): the process must not rely on it.  Nothing is mapped at
or above `Sys.userTop` (`X86.Sane`).

KERNEL.  stdin/stdout/stderr on fds 0/1/2, nothing else open, nothing written
yet, and an arbitrary file system.
-/
import SafeJIT.X86.Lang

namespace SafeJIT.X86

open Sail Sail.ArchSem
open LeanX86 LeanX86.Functions
open SafeJIT.Proc (Addr Byte Mem Perm OS Fd)
open Register

/-! ## Running a register-only Sail program -/

/-- `RegRun m f x f'`: running `m` from register file `f` may return `x` in
`f'`.  Register reads answer from the file, writes update it, a choice (an
`undefined` value) returns anything, messages are skipped; any other event
(memory, failure) has no run. -/
inductive RegRun {X : Type} : SailM X → Regs → X → Regs → Prop
  | pure (x : X) (f : Regs) : RegRun (FreeM.pure x) f x f
  | regRead (r : Register) (a : Option Unit) (k : RegisterType r → SailM X) (f : Regs) (x : X)
      (f' : Regs) :
      RegRun (k (f r)) f x f' → RegRun (FreeM.impure (.inl (.ok (.regRead r a))) k) f x f'
  | regWrite (r : Register) (a : Option Unit) (v : RegisterType r) (k : Unit → SailM X)
      (f : Regs) (x : X) (f' : Regs) :
      RegRun (k ()) (f.set r v) x f' →
        RegRun (FreeM.impure (.inl (.ok (.regWrite r a v))) k) f x f'
  | choose (m : Nat) (k : Fin (m + 1) → SailM X) (v : Fin (m + 1)) (f : Regs) (x : X)
      (f' : Regs) :
      RegRun (k v) f x f' → RegRun (FreeM.impure (.inr (m + 1)) k) f x f'
  | message (s : String) (k : Unit → SailM X) (f : Regs) (x : X) (f' : Regs) :
      RegRun (k ()) f x f' → RegRun (FreeM.impure (.inl (.ok (.printMessage s))) k) f x f'

/-! ## The exec program -/

/-- The declared initial values of the model's registers (`register r : t = v`
in the Sail source), which the Lean backend does not emit. -/
def resetWrites : SailM Unit := do
  writeReg sw_return_rip none
  writeReg MXCSR 0x00001F80#32
  writeReg locked_insn false
  writeReg ptc []
  writeReg ptc_speculating false
  writeReg ptc_always false
  writeReg pae_pdpte (Vector.replicate 4 0#64)
  writeReg next_rip none
  writeReg vendor .Vendor_Intel
  writeReg x87_mmx_last false
  writeReg LDTR_valid false
  writeReg TR_type 0xB#4
  writeReg insn_buf 0#120
  writeReg Final_result 0#128
  writeReg DR0 0#64
  writeReg DR1 0#64
  writeReg DR2 0#64
  writeReg DR3 0#64
  writeReg DR6 0x00000000FFFF0FF0#64
  writeReg DR7 0x0000000000000400#64
  writeReg event_delivered false
  writeReg next_event_type none
  writeReg next_event_injected false
  writeReg vectoring_info 0#32
  writeReg vmx_mtf_pending false
  writeReg vectoring_err 0#32
  writeReg vectoring_len 0#32
  writeReg pf_prev_cr2 0#64
  writeReg db_prev_dr6 0#64
  writeReg db_prev_dr7 0#64
  writeReg db_exit_qual 0#64
  writeReg ss_shadow 0
  writeReg sti_shadow 0
  writeReg pending_dbp 0#4
  writeReg open_dbp 0#4
  writeReg rep_trap_rf false
  writeReg maxphyaddr 39
  writeReg MXCSR_MASK 0x0000FFFF#32
  writeReg umonitor_armed false
  writeReg IA32_PASID 0#64
  writeReg tilecfg_palette 0#8
  writeReg tilecfg_start_row 0#8
  writeReg IA32_XFD 0#64
  writeReg IA32_XFD_ERR 0#64
  writeReg in_smm false
  writeReg smbase 0x00030000#32
  writeReg in_vmx_root false
  writeReg in_vmx_non_root false
  writeReg vmcs_ptr none
  writeReg vmxon_region_pa 0#64
  writeReg vmcs (default_vmcs ())
  writeReg vmcs_slot_pa (Vector.replicate 4 none)
  writeReg vmcs_slot_data (Vector.replicate 4 (default_vmcs ()))
  writeReg ia32_feature_control 0x0000000000000005#64
  writeReg ept_active false
  writeReg vmx_tpr_below_pending false
  writeReg a20_enabled false
  writeReg IA32_STAR 0#64
  writeReg IA32_LSTAR 0#64
  writeReg IA32_CSTAR 0#64
  writeReg IA32_FMASK 0#64
  writeReg IA32_SYSENTER_CS 0#64
  writeReg IA32_SYSENTER_ESP 0#64
  writeReg IA32_SYSENTER_EIP 0#64
  writeReg IA32_TSC_AUX 0#64
  writeReg IA32_UMWAIT_CONTROL 0#64
  writeReg IA32_PAT 0x0007040600070406#64
  writeReg IA32_DEBUGCTL 0#64
  writeReg VIF 0#1
  writeReg VIP 0#1

/-- The 64-bit user code segment (`__USER_CS = 0x33`): DPL 3, L = 1. -/
def userCS : SegDescCache where
  seg_base := 0#64
  seg_limit := 0xFFFFF#32
  seg_type := 0xB#4
  seg_s := 1#1
  seg_dpl := 3
  seg_present := 1#1
  seg_db := 0#1
  seg_l := 1#1
  seg_g := 1#1

/-- The user data/stack segment (`__USER_DS = 0x2b`): DPL 3, writable. -/
def userDS : SegDescCache where
  seg_base := 0#64
  seg_limit := 0xFFFFF#32
  seg_type := 0x3#4
  seg_s := 1#1
  seg_dpl := 3
  seg_present := 1#1
  seg_db := 1#1
  seg_l := 0#1
  seg_g := 1#1

/-- A null selector's segment: unusable, base 0 (FS and GS bases are 0). -/
def nullSeg : SegDescCache where
  seg_base := 0#64
  seg_limit := 0#32
  seg_type := 0#4
  seg_s := 0#1
  seg_dpl := 0
  seg_present := 0#1
  seg_db := 0#1
  seg_l := 0#1
  seg_g := 0#1

/-- CR0 = PE | MP | ET | NE | WP | AM, without PG: the process language
abstracts the kernel's paging (see `Proc.Mem`). -/
def cr0User : BitVec 64 := 0x0000000000050033#64

/-- CR4 = OSFXSR | OSXMMEXCPT | FSGSBASE, as sail-x86's user-mode emulator
sets it.  TSD and UMIP are clear: RDTSC reaches the (asserting) harness hook,
and SGDT/SIDT/SLDT/STR/SMSW return the (arbitrary) descriptor-table state. -/
def cr4User : BitVec 64 := 0x0000000000010600#64

/-- EFER = SCE | LME | LMA | NXE. -/
def eferUser : BitVec 64 := 0x0000000000000D01#64

/-- THE KERNEL'S EXEC WRITES (trusted).  The entry and initial stack pointer
come from the ELF header and the kernel's stack placement. -/
def execWrites (entry sp : BitVec 64) : SailM Unit := do
  -- user-mode emulation: an exception is recorded in `fault_pending`, which
  -- the process language treats as a fatal signal
  writeReg system_mode false
  writeReg system_state .SysRunning
  writeReg fault_pending false
  writeReg exception_depth 0
  -- 64-bit mode at CPL 3, paging abstracted by the process language
  writeReg CR0 cr0User
  writeReg CR4 cr4User
  writeReg EFER eferUser
  writeReg cur_mode .LongMode
  writeReg cur_cpl 3
  writeReg SegReg #v[0#16, 0x33#16, 0x2b#16, 0#16, 0#16, 0#16]
  writeReg SegCache #v[nullSeg, userCS, userDS, nullSeg, nullSeg, nullSeg]
  -- RFLAGS = IF (start_thread)
  writeReg CF 0#1
  writeReg PF 0#1
  writeReg AF 0#1
  writeReg ZF 0#1
  writeReg SF 0#1
  writeReg OF 0#1
  writeReg DF 0#1
  writeReg IF_flag 1#1
  writeReg TF 0#1
  writeReg IOPL 0#2
  writeReg NT 0#1
  writeReg RF 0#1
  writeReg AC_flag 0#1
  writeReg ID 0#1
  -- FPU in its init state: x87 as FNINIT leaves it (`x87_init`), MXCSR
  -- 0x1F80 (all exceptions masked, round to nearest), XMM registers zero
  writeReg MXCSR 0x00001F80#32
  writeReg ZMM (Vector.replicate 32 0#512)
  -- enter at the ELF entry point with the initial stack; other GPRs zero
  writeReg GPR ((Vector.replicate 16 0#64).set 4 sp)
  writeReg RIP entry

/-- The whole register-side exec program. -/
def execProg (entry sp : BitVec 64) : SailM Unit := do
  initialize_registers ()
  resetWrites
  x87_init ()
  enable_features_v1 ()
  execWrites entry sp

/-- The register files exec can produce. -/
def InitRegs (entry sp : BitVec 64) (f : Regs) : Prop :=
  ∃ garbage : Regs, RegRun (execProg entry sp) garbage () f

/-! ## Memory and kernel state -/

/-- A loadable ELF segment: `filesz` bytes of `data`, zero-filled to
`memsz`, at `vaddr` with protection `perm` (as `Proc.Segment`). -/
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
On x86-64 Linux places the stack just below `STACK_TOP = TASK_SIZE_MAX`,
randomised by at most 16 GiB, so `[lo, hi)` lies in `[2^46, userTop)`, far
above the image.  The x86-64 psABI requires `sp` 16-byte aligned. -/
def StackFrame (μ : Mem) (sp lo hi : Addr) (argv : List (List Byte)) : Prop :=
  2 ^ 46 ≤ lo.toNat ∧ hi.toNat ≤ Sys.userTop ∧
  sp.toNat % 16 = 0 ∧ lo.toNat ≤ sp.toNat ∧ sp.toNat + 8 * (argv.length + 2) ≤ hi.toNat ∧
  (∀ x : Addr, lo.toNat ≤ x.toNat → x.toNat < hi.toNat →
      ∃ v, μ x = some ⟨⟨true, true, false⟩, v⟩) ∧
  μ.load sp 8 = some (BitVec.ofNat 64 argv.length) ∧
  (∀ i (h : i < argv.length), ∃ p : Addr,
      μ.load (sp + BitVec.ofNat 64 (8 * (i + 1))) 8 = some p ∧ μ.cstring p argv[i] ∧
      lo.toNat ≤ p.toNat ∧ p.toNat + argv[i].length + 1 ≤ hi.toNat) ∧
  μ.load (sp + BitVec.ofNat 64 (8 * (argv.length + 1))) 8 = some 0 ∧
  argv.length < 2 ^ 31

/-- Minimum stack Linux guarantees below the initial frame (safejit's `_start`
switches to a static stack, so it needs only a little of it). -/
def minStack : Nat := 64 * 1024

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
    StackFrame σ.mem sp lo hi argv ∧ lo.toNat + minStack ≤ sp.toNat ∧
    Sane σ.mem ∧
    (∀ a ∈ argv, 0 ∉ a) ∧
    σ.os = initOS fs

end SafeJIT.X86
