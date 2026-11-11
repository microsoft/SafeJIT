# The x86-64 process language (work in progress)

The x86-64 counterpart of `JuicySteak.Proc`. It is a separate Lake workspace,
so the main `lake build` does not depend on the x86 model. That model must
first be generated with `tools/regen_model_x86.sh` (see `../model-x86/README.md`).
The workspace shares the main workspace's package clones and builds
(`packagesDir`).

    cd proofs/x86 && lake build          # the library
    lake build x86sim                    # the test harness (about 1 minute)

## `JuicySteakX86`

* `Syscall.lean`: x86-64 Linux syscall numbers, `Sys.userTop` (2^47 minus a
  page), and the syscall contract `sysStep`. It is the RISC-V one without the
  CLINT and `riscv_flush_icache`, over the same `Proc.Mem`/`Proc.OS`.
* `Lang.lean`: the process as an Iris `Language`. One sail-x86 processor
  runs in 64-bit mode at CPL 3 with paging off, one Sail event at a time
  (`evStep`). The rules:
  - a memory access needs the whole footprint mapped: X for a fetch, R for a
    read, R and W for a write;
  - a write of `fault_pending := true` (an exception, which the user-mode
    model records instead of delivering), any change of CPL, mode or run
    state, and a failed assertion have no step: Linux would kill the process;
  - a `syscall` (`0F 05`) at RIP at a cycle boundary is executed atomically
    by the kernel (`syscallStep`): RAX gets the result, RCX and R11 are
    clobbered, and RIP advances by 2.
* `Init.lean`: the initial state after `execve`. `execProg` runs the model's
  `initialize_registers`, the register initialisers (which the Lean backend
  drops), `x87_init` and `enable_features_v1`, then sets up the user-mode
  configuration: long mode, CPL 3, flat segments with selectors 0x33 and
  0x2b, flags with only IF set, MXCSR 0x1F80, zero GPRs except RSP and RIP.
  `RegRun` runs a register-only Sail program, answering every `undefined`
  with any value. `Init` adds the ELF segments and the System V stack frame.
* `InitRegs.lean`: `initRegs_nonempty`, which proves that `InitRegs` holds for
  some register file, so the initial-state hypothesis is not vacuous. The
  proof runs `execProg` by `rfl`.

## `x86sim`: running the model

`Sim.lean` is a test harness, not part of the trusted base. It runs a static
x86-64 ELF on the model and answers events exactly as `evStep` allows. It
implements each syscall with one of the outcomes `sysStep` permits, using
host files and stdio. Registers and memory are stored in fast concrete
structures, and the FP externs run their `HostFP` bodies.

    .lake/build/bin/x86sim [--trace] ../../juicy-x86_64 tests/cases/arith.js

`--trace` prints RIP before each instruction. It can be diffed against
`qemu-x86_64 -one-insn-per-tb -d nochain,cpu` after collapsing repeated
RIPs: qemu logs each iteration of a `rep` instruction, while the model runs
the whole instruction in one step. The simulator runs about 10k
instructions per second.

Every `tests/cases` run that has finished under it, 37 of the 80 runs
(9 of the 20 cases, in all four tiering modes: interpreter, baseline JIT and
deoptimisation), produces output identical to native. The other runs take
more than half an hour each at this speed. So the model executes juicy's C
code and its JIT-generated code without faults, assertion failures or
unexpected syscalls. The runs found one bug, in `HostFP` (NaN conversion,
now fixed), and none in the model.
