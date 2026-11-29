# Verifying the `safejit-riscv64` binary

Goal: prove in Lean 4 that the static riscv64 `safejit-riscv64` executable **never crashes on any
input**, including while running the machine code its JIT generates. As in
[xv6iris](https://github.com/mit-pdos/xv6iris), the object of verification is the binary
itself, executed instruction by instruction against the
[Sail RISC-V model](https://github.com/riscv/sail-riscv), using separation logic from
[iris-lean](https://github.com/leanprover-community/iris-lean). From xv6iris (MIT) we take
the Sail model configuration (`model/`), its free-monad fork of lean-sail
(`vendor/lean-sail`), and a few small pieces of its MachCSL framework
(`SafeJIT/RV/MachCSL/`: access kinds, the boot-register interpreter and its `boot_peel`
tactic, the board writes and the reset facts).

```sh
proofs/tools/setup.sh   # one-time: apt deps, elan, opam switch + patched sail, both models, lake build
lake build              # from the repository root: both models and both proofs (long)
lake build RV           # only the RISC-V proof (`SafeJIT.RV`; the first build compiles the model, ~45 CPU-minutes)
lake build X86          # only the x86-64 proof (`SafeJIT.X86`, see README-x86.md)
```

`tools/setup.sh` (Ubuntu/Debian) is idempotent; `SKIP_BUILD=1` stops before `lake build`.
The patched sail is built under `~/.cache/safejit-sail` (override with `SAIL_HOME`).

The Lake project is at the repository root (`lakefile.toml`, sources in `proofs/`), so run
`lake` and the tools in `proofs/tools/` from there. It has three libraries:

* `SafeJIT` (`proofs/SafeJIT/*.lean` outside `RV/` and `X86/`): the architecture-independent
  part, shared by both proofs: the separation-logic heap (`Sep/`, `Holds*.lean`), the
  process memory and syscall model (`Proc/Mem*.lean`, `Proc/Syscall.lean`), and the
  bytecode-level model of the engine (`Sep/Model/`).
* `RV` (`proofs/SafeJIT/RV/`, modules `SafeJIT.RV.*`): the RISC-V proof, described below.
  Paths below are relative to `proofs/SafeJIT/RV/` unless they name a shared module.
* `X86` (`proofs/SafeJIT/X86/`, modules `SafeJIT.X86.*`): the x86-64 proof, described in
  [`README-x86.md`](README-x86.md); also the `x86sim` executable.

## The theorem (`SafeJIT/RV/Proc/Theorem.lean`)

`Safe entry segs`: for every `argv` and every file system, every configuration reachable
from an initial state of the program is *not stuck*. The process language
(`Proc/Lang.lean`) is built so that being stuck is exactly a crash:

| reaching this | in Linux | in the model |
|---|---|---|
| a trap out of U-mode (illegal insn, misaligned/faulting access, `ebreak`, ...) | fatal signal | no step |
| a load/store/fetch outside mapped memory or against its protection | `SIGSEGV` | no step |
| executing JIT code not made executable | `SIGSEGV` | no step (fetch needs X) |
| a failed Sail assertion | — | no step |
| a syscall outside the contract (unknown number, bad pointer, bad flags) | `-EFAULT`/`-EINVAL`/... | no step |
| `exit_group(n)` | exit | value `n` |

### Functional correctness of the execution tiers

Beyond safety, the RISC-V proof threads a refinement of the bytecode semantics `Bc.Step`
(`SafeJIT/Sep/BcSem.lean`) through both execution tiers (the x86-64 proof shows safety only). `Bc.Step` is exact on the program counter,
the locals, the operand stack and the constants. The runtime, the heap and calls are oracles:
the results of heap accesses, calls and globals are left unconstrained. Arithmetic results are
unconstrained too, with these exceptions (`Bc.BinRes`, `Bc.UnRes`), which hold in every tier and
whatever strategy the JIT picks:
* the comparisons (`LT` … `SNE`) always yield a boolean;
* `NOT` yields exactly the boolean negating the truthiness of its operand (`Bc.NotRes`);
* on ints, the bitwise operators `&`, `|`, `^`, `<<`, `>>` yield exactly the int
  `Bc.mkInt (Bc.bitOp op (lo32 a) (lo32 b))`;
* on an int, `~` yields exactly `Bc.mkInt (~~~ lo32 a)`;
* on integer numbers (`Bc.NumOf`: ints, or doubles `Bc.dblOfInt x` with `|x| < 2^53`),
  `+`, `-` and `*` whose mathematical result `v` (`Bc.arith`) has magnitude below 2^53
  (`Bc.Exact53`; this only excludes large products) yield the number `v` (`Bc.NumIs`): the int
  `Bc.mkInt v` or the double `Bc.dblOfInt v` if `v` is an int32, and exactly the double
  `Bc.dblOfInt v` otherwise, so `6 + 7` yields 13, `2147483647 + 1` yields 2147483648.0 and
  `2147483648.0 + 1` yields 2147483649.0;
* on integer numbers, `/` whose quotient is exact (divisor nonzero, divisible, and not `0 / negative`,
  which is `-0`) yields that number (`Bc.NumIs`), so `91 / 7` yields 13 and
  `-2147483648 / -1` yields 2147483648.0;
* on ints, `>>>` yields the number `v` (`Bc.NumIs`), the low 32 bits of `a` shifted right as an
  unsigned number, so `26 >>> 1` yields 13 and `-1 >>> 0` yields 4294967295.0;
* on integer numbers `m`, `n` (`Bc.NumOf`), the comparisons yield exactly the boolean
  `Bc.boolV c` of `Bc.cmpZ op m n = some c` (`Bc.CmpRes`), and a comparison fused with the
  following conditional jump jumps exactly when that boolean says so (`Bc.CmpDir`), so `6 < 7`
  yields `true` and `2147483648.0 > 2147483647` yields `true`;
* on an int, unary `-`, `++` and `--` (and unary `+` on a canonical int, `a = Bc.mkInt (lo32 a)`)
  yield the number `v` (`Bc.unArith`, `Bc.NumIs`), so `-(-13)` yields 13 and
  `-(-2147483648)` yields 2147483648.0.

The last five are conditional on `Bc.FpExact`, the IEEE 754 facts (round to nearest even) about
the RISC-V `fcvt.d.w`, `fcvt.d.wu`, `fcvt.w.d`, `fadd.d`, `fsub.d`, `fmul.d`, `fdiv.d` and `flt/fle/feq.d` on doubles of
integers below 2^53, which the ISA model leaves opaque (the JIT's double strategy compares
converted ints with `flt.d`/`fle.d`/`feq.d`). Being a hypothesis of `Bc.BinRes` and
`Bc.CmpDir` only, it does not weaken the safety theorem.

The JIT's compile-time type state is also proven sound (`tyV` in `Jit/Intf/Inv.lean`): a stack
slot or local tagged `AT_BOOL` holds a boolean, one tagged `AT_INT` holds an int
(`Bc.IsInt`), and one tagged `AT_DOUBLE` does not hold an int. This also holds when an int guard marks a slot and the local it was loaded from.

Truthiness (`Bc.Truthy`, used by `NOT` and the conditional jumps) is exact for `true`, `false`,
`null`, `undefined` and ints (truthy iff the low 32 bits are not zero), in `rt_truthy` and in
the JIT's boolean and int strategies.

* **The JIT** (`JH` in `Sep/Interp.lean`): entering JIT code at `⟨pc, ls, st⟩` either returns
  `r` with `Bc.Returns ⟨pc, ls, st⟩ r`, or deoptimizes to a frame reachable by `Bc.Steps`.
* **The interpreter**: the interpreter's frame (`rsFr`, `Sep/Intf/InterpRun.lean`) carries
  `Bc.Steps` from the function's entry state `⟨0, entryLs fi vs, []⟩`. Every opcode, OSR entry
  and deoptimization extends this.
* **`vm_call`** (`VC`): its continuation receives `callSpec c vs r`. If the callee `c` is a
  bytecode function, then `r` is a `Bc.Returns` of its entry frame, whichever tiers ran it.

Limitations:

* `Truthy` leaves doubles, strings and other objects open.
* Constants may be reboxed integers.
* `callSpec` says nothing about native callees.
* None of this appears in the top-level `Safe` statement: it is an invariant of the proof.

### Output

The infrastructure for statements about what the binary prints is in place (RISC-V only), but no
output theorem about `safejit` is proven yet:
* `OutputOn P ok entry segs` (`RV/Proc/Theorem.lean`) states that in every reachable
  configuration, the bytes written to fd 1 so far (`stdoutOf`) satisfy `ok`.
* `Wp ok n s` and `SafeN ok n σ` check `ok` after every syscall. `binaryOut_of_main` reduces
  `BinarySafeOn P ∧ OutputOn P ok entry segs` to `Wp ok` at `main`.
* In the separation logic, `osB os P` owns the kernel state together with an output budget `P`.
  The state interpretation `osI` ties `P` to `ok`. `wp_sys_writeB` writes to stdout only within the
  budget, and consumes the written bytes. `sep_adequacyB` turns a WP from `osB os P` into a safe
  configuration whose output stays in `ok`.
* `osIs os = osB os (fun _ => True)`: the existing proofs (and `memory_safe`) use the trivial
  budget.

## The trusted base

* **The Sail RISC-V model** and the free-monad Sail library (`vendor/lean-sail`).
  `tools/regen_model.sh` generates the model into `model/Lean_RV64D/` from xv6iris's
  configuration, adding `FD_instructions`, which xv6iris leaves out (there every FP
  instruction decodes as illegal). It needs the patched Sail toolchain; see the comments
  in the script. The script also fixes a bug in Sail's Lean backend:
  `flen = flen_bytes * 8` is printed without parentheses, so it parses as `flen = 8` and
  every FP register is 8 bits wide.
* **The process abstraction** (`Proc/Lang.lean`, `Proc/Init.lean`): one U-mode hart with
  `satp = Bare` over a byte-addressed address space with per-page RWX protection;
  sequentially consistent memory; no signals; no interrupts.
  **Instruction cache.** Sail executes `fence.i` as a no-op (`sail_barrier`) and leaves
  I-cache coherence to the memory model. On SMP Linux, `fence.i` alone is not enough
  anyway, because the thread may migrate to another hart. So `Proc.Mem` tracks *dirty*
  bytes: every store marks the bytes it writes. An instruction fetch (`.AK_ifetch`, and
  the `ecall` the process layer decodes) of a dirty byte has no step, so the process is
  stuck. Only a `riscv_flush_icache` that returns 0 clears the dirty bits (`Mem.flushICache`).
  The initial image is clean.
  **Address-space size.** Linux on Sv57 can hand out addresses up to 2^56: `mmap` falls back
  above `DEFAULT_MAP_WINDOW = 2^47` once the low window is full, and before Linux 6.6 the
  stack sat just below `TASK_SIZE`. So the kernel may place the stack and `mmap` results
  anywhere below `Sys.taskTop = 2^56`. The program only relies on memory below
  `Sys.userTop = 2^47`, which fits the 48-bit pointer mask. The model's PMA table
  (`userPMA`) is main memory below 2^56, except for the model's CLINT at
  `[0x2000000, 0x20C0000)`. The model's configuration check requires that hole, so the
  process must never map anything there (`Mem.Sane`, the `mmap` contract). `safejit` is
  linked at 1 GiB, well clear of it.
* **The syscall contract** (`Proc/Syscall.lean`): `read`, `write`, `openat`, `close`,
  `lseek`, `mmap` (anonymous only), `mprotect`, `munmap`, `clock_gettime`,
  `riscv_flush_icache`, `exit_group`. Every call except `exit_group` may fail with any errno.
  A successful `mmap` returns fresh pages below 2^56. `munmap` of page-aligned memory may
  succeed even if some of the pages are not mapped, as on Linux.
  A failed `riscv_flush_icache` leaves the instruction cache stale, so code that ignores the
  result cannot be proved safe.
* **The exec writes** (`execWrites` in `Proc/Init.lean`): the register state Linux sets up.
  The initial stack (`StackFrame`) lies in `[2^37, 2^56)`. Linux places it below
  `STACK_TOP`, which is 2^38, 2^47, or (on Sv57 before Linux 6.6) up to 2^56, with at
  most 1 GiB of randomization.
* **The ELF loader** (`Proc/Elf.lean`): how an ELF64 executable's entry point and PT_LOAD
  segments are read from its bytes, and the well-formedness conditions `Elf.Wf` we require
  (a RISC-V executable without an interpreter, segments inside the file, `filesz ≤ memsz`, no
  address wrap-around, page-congruent offsets, and disjoint ascending segments).
* **The raw file dump** `SafeJIT/RV/ElfFile.lean` (`tools/elf2raw.py`), which stores the bytes
  of `safejit-riscv64` as 32-byte words.
  `lake env lean --run proofs/tools/CheckElfFile.lean safejit-riscv64`
  checks it byte-for-byte against the binary. The decoded image `Image.lean` and its
  generator `tools/elf2lean.py` are *not* trusted: `ElfCheck.lean` proves by
  `decide +kernel` that reading `ElfFile.file` with `Proc/Elf.lean` gives exactly
  `Image.entry` and `Image.segments`.

Floating point is *not* trusted. The model's softfloat operations are opaque functions,
and the engine's safety does not depend on their results: NaN-boxing canonicalizes every
double with an integer test (`mk_double` in `js.h`, `canon_nan` in `jit.c`). Any value
derived from a floating-point result, such as an index from `fcvt`, is bounds-checked
before it is used.

## Engine changes made for verifiability

* **Hardened against every crash found by review and fuzzing.** Deep nesting, cyclic
  arrays, lexer out-of-bounds reads, length overflows, unchecked `realloc`/`mprotect`.
  See the "Limits and errors" section of [`src/README.md`](../src/README.md). `make robustness` exercises
  them.
* **Checked instruction-cache flush (found by the proof).** Sail treats `fence.i` as a
  no-op, which left I-cache coherence unmodeled. When we added it to the process model
  (bytes written since the last successful `riscv_flush_icache` cannot be fetched), the
  `jit_compile` proof no longer went through: `jit.c` called `__builtin___clear_cache` and
  ignored whether the flush succeeded, so a failed flush could run stale instructions.
  `jit_compile` now calls `__riscv_flush_icache` and checks its result. If the flush fails,
  it unmaps the code and the compilation fails.
* **Addresses checked against 2^47 (found by the proof).** The model used to assume
  that all memory lies below 2^38, but Linux uses 2^47 on Sv48. On Sv57 it can also go
  above 2^47, both for the stack (before Linux 6.6) and for `mmap` once the low window is
  exhausted, which would break the 48-bit NaN-boxed pointers. The libc now checks this.
  `__libc_start` exits with status 127 if the initial stack or any `argv` string is at or
  above 2^47. The `mmap` wrapper unmaps a mapping that reaches above 2^47 and fails with
  `ENOMEM`, so `malloc` and `jit_compile` fail cleanly instead.
* **Bytecode metadata by construction.** The compiler records each instruction's stack depth
  and jump-target flag as it emits, instead of running a separate analysis. The proof splits
  into a bytecode well-formedness predicate, which the compiler is proved to establish
  (operands in range, stack depths consistent along every path, no underflow,
  `depth + pushes <= max_stack`), and safety of the interpreter and JIT for any well-formed
  bytecode.
* **RV64G, no compressed instructions** (`-march=rv64g`, no libgcc). The binary and the
  JIT's output are made only of 32-bit instruction words.
* **Freestanding libc** (`src/libc`): no glibc, raw syscalls, a static 64 MiB stack, a
  size-class allocator, and fixed-size bignums.

## Proof architecture (roadmap)

1. **Process language and theorem statement** — done (`Proc/*`).
   * `Proc/Exec.lean`: `wpS`, a weakest precondition for one Sail program over a
     `PState`. It holds when every answer to every effect is fine and some step exists.
     `pexec` is a computable executor parameterized by an oracle for `choose`, and
     `wpS_of_pexec` reduces `wpS` to running it.
   * `Proc/Adequacy.lean`: `safe_of_inv`. An invariant that holds initially and is
     preserved by every cycle (`StepOK`: either a syscall or a `wpS` of `try_step`)
     implies `Safe`.
   * `Proc/InitRegs.lean`: exec always succeeds (`initRegs_nonempty`, so the theorem is
     not vacuous). `ExecPost` pins every configuration register at entry: User mode,
     `satp = 0`, PMP entry 0 TOR RWX, `mstatus`, `misa`, the PMA table, `fcsr = 0`, and
     so on. `mstatus.FS` is Dirty (with `SD` set) from the start. Linux enables the FPU
     lazily, but every FP register write sets Dirty anyway, so with this choice `mstatus`
     is a constant. This reuses MachCSL's `boot_peel` (`SafeJIT/RV/MachCSL/BootPeel.lean`).
   * `Proc/Walk.lean`, `Proc/TFin.lean`, `Proc/TWalkTac.lean`: the symbolic walker.
     `texec` runs a Sail program over a register file, answering memory reads from a
     list and recording the memory trace. `TFin Q orc ans f m` says that run succeeds into
     `Q`. The `twalk` tactic proves `TFin` goals for a whole `cycle` at a symbolic pc and
     symbolic addresses. It does this one effect at a time: branch conditions are decided
     by a discharger (`twalk_disch`: `decide`, then `bv_decide`, then `bv_omega`), and
     closed subterms are folded by kernel `whnf`. Each condition first gets one cached
     `twalk_norm` simp pass. If that fails, the discharger runs with only the hypotheses
     that mention the condition's free variables, and falls back to the full context.
     The rewrite lemmas are the simp sets
     `twalk_simp` and `twalk_rw` (`Proc/WalkSimp.lean`, `Proc/WalkLemmas.lean`).
     The two main-memory PMA regions are merged into one rewrite
     (`matching_pma_region_userPMA_main`), so a bridge lemma walks its cycle once
     rather than once per region of the pc and data address.
     A cycle takes 5–25 s to walk. Trust: each `bv_decide` call adds an auxiliary axiom
     (`_native.bv_decide.ax…`) for the compiled run of its verified LRAT checker, as in
     xv6iris. No proof uses `native_decide`.
     Matches on symbolic bit-vector discriminants (the decoder) are normalised by
     simprocs that select instruction fields by width (`extractAppend`, `setWidthSame`,
     `updateSubrangeFull`). `set_option twalk.trace true` logs every step and condition
     to `$TWALK_LOG` (default `/tmp/twalk.log`). When a condition can't be decided,
     `twalk` case-splits on it (`twalk.split`, on by default). It substitutes equations
     `x = lit`, refutes infeasible branches, and returns one goal per remaining leaf.
     Small Bool predicates of a symbolic field are enumerated by `boolPredEnum`.
2. **Abstract ISA bridge** (done for every instruction form in the binary): one lemma per
   instruction form, proved once against Sail under the `Cfg` configuration, says
   that `cycle` performs exactly the abstract step (`Proc/ISA.lean`). FP results are
   the model's opaque softfloat functions. Everything below then reasons about the
   abstract ISA only.
   * `Proc/Gpr.lean`: the integer register view `gpr f i` / `setGpr f i v` (`x0` reads 0),
     and macro steps so `twalk` reads and writes `x[rs]` at a symbolic index in one step.
   * `Proc/Bridge.lean`: the `Cfg` invariant on configuration registers (machine mode,
     no translation, PMP/PMA, interrupts off, etc.). `TextPC` describes the text region.
     `cycle_addi` proves `addi rd, rs1, imm` for all `rd`, `rs1`, `imm` (487 steps,
     about 25 s). `cycle_add` proves `add rd, rs1, rs2` (800 steps, 5 leaves including the
     NTL hint encodings). Each lemma gives the fetch event, preservation of `Cfg`,
     `PC = nextPC = pc + 4` and the new register file `setGpr f rd v`. The `alu_leaf`
     tactic closes the leaves.
   * `Proc/BridgeR/*.lean`, `Proc/BridgeI/*.lean`: the remaining integer ALU forms of RV64I
     (OP, OP-32, OP-IMM, OP-IMM-32, LUI, AUIPC), 30 lemmas in total. `ori` requires
     `rd ≠ 0`, because `ori x0, …` encodes the Zicbop prefetch hints.
   * `Proc/BridgeC/*.lean`: the six conditional branches, `jal` and `jalr`, with the new
     `PC` (an `if` on the condition for branches) and the link register.
   * `Proc/BridgeM/*.lean`: the 11 loads and stores, for a naturally aligned main-memory
     address (`DataAddr`). The trace records the data access, and a load's value `v` is
     the oracle. Walking these needs `normFields` in `twalk`, which simp-normalizes
     decoder field expressions before each stop. Without it, address checks on
     unnormalized fields exceed the recursion depth.
   * `Proc/MulDiv.lean`, `Proc/BridgeMul/*.lean`: the 13 RV64M instructions. Sail computes
     these with `Int` arithmetic (`tdiv`/`tmod`, overflow clamp, `to_bits_truncate`).
     `MulDiv` proves that each result equals the `BitVec` operation (`*`, `sdiv`, `/`,
     `srem`, `%`, high half of the 128-bit product), which the lemmas then state.
   * `Proc/Fpr.lean`: the FP register view `fpr f i` / `setFpr f i v`, plus `twalk` macro
     steps for `rF_bits`/`wF_bits` at a symbolic index. `Cfg` allows any accrued flags:
     `fcsr = fcsrOf fl` (rounding mode RNE).
   * `Proc/BridgeF/*.lean`: the 24 F/D/Zicsr forms that occur in the binary or that the JIT
     emits: `fld`/`fsd`, `fmv.x.d`/`fmv.d.x`, `fadd`/`fsub`/`fmul`/`fdiv`/`fsqrt`/`fmadd.d`
     (dynamic rounding), `fsgnj{,n,x}.d`, `feq`/`flt`/`fle.d`, `fcvt.d.{w,wu}` (RNE),
     `fcvt.d.{l,lu}` (dynamic), `fcvt.{w,wu}.d` (RTZ), `frflags` and `fsflags`. Each one
     is in its own module so that they build in parallel (each takes about 5 minutes).
     Results are the model's opaque softfloat functions (`riscv_f64Add 0#3 a b`, …). The
     `fp_leaf` tactic closes the leaves.
   * `Proc/BridgeFence.lean`: `fence.i`, which the model executes as a silent barrier.
     The process layer does not rely on it for I-cache coherence (see the trusted base).
   * Every lemma holds for any oracle `orc`. None of them assumes anything about
     `nextPC`, because the model sets `nextPC := PC + 4` before it executes the
     instruction, so the lemmas also apply after a syscall, which only advances `PC`.
     Every post-state pins both register files: integer instructions also state
     `∀ j, fpr f' j = fpr f j`.
   * `Proc/Step.lean`: `wpS_cycle_of_tfin`. A `TFin` walk for every oracle, plus a memory
     that serves its trace (`Serves`), gives `wpS σ cycle`.
   * `Proc/ISA.lean`, generated by `tools/gen_isa.py` from the lemma statements:
     - `Instr` has one constructor per lemma (87), with the raw instruction fields.
     - `Instr.encode` is the instruction word.
     - `Instr.Pre` is the memory precondition: data accesses must be aligned, in
       `DataAddr`, and permitted.
     - `Instr.Sem` relates the old and new `PC`, `gpr`, `fpr` and memory. For loads, it
       says some `v` with `μ.load a n = some v` is read.
     - `step_instr` is the per-instruction rule: from `Cfg`, `TextPC`, `PC` fetching
       `i.encode` from executable memory, and `i.Pre`, every cycle ends in a `Cfg` state
       with the same OS state, related by `i.Sem`.
     - `stepOK_instr` packages this as `StepOK` (no `Instr` encodes `ecall`).
3. **ELF dump** (done): `proofs/tools/elf2lean.py safejit-riscv64` generates `SafeJIT/RV/Image.lean`.
   It contains the entry point, both PT_LOAD segments as `Segment`s (`segments`), and
   `.text` as a list of decoded `TWord`s (an `Instr` or `ecall`). The tool checks that every
   word decodes uniquely and re-encodes exactly (`tools/check_text.py` gives the coverage
   report). The working goal is `BinarySafe := Safe entry segments`. `ImageFacts.lean` proves:
   - `text_fetch`: if the text segment is loaded, then fetching at `textAddr k` returns
     `text[k].encode` and the bytes are executable;
   - `stepOK_text`: one cycle at a non-`ecall` text word is safe, and its effect is
     `Instr.Sem`;
   - `atEcall_text`.

   `proofs/tools/elf2raw.py safejit-riscv64` generates `SafeJIT/RV/ElfFile.lean`, the raw bytes of the file.
   `ElfCheck.lean` proves `Elf.Wf file`, `Elf.entry file = Image.entry` and
   `Elf.segments file = Image.segments` by `decide +kernel` (word-level comparisons, about
   80 s), hence `elfSafe_iff : ElfSafe ↔ BinarySafe`, where
   `ElfSafe := Elf.Wf file ∧ Safe (Elf.entry file) (Elf.segments file)` is the trusted goal.
   The build is reproducible (`-ffile-prefix-map` in the `Makefile`), so after `make clean`
   and `make safejit-riscv64` the three generated files match the committed ones. To regenerate
   them after changing the C code, run `elf2lean.py`, `elf2syms.py` and `elf2raw.py`.

   `proofs/tools/elf2syms.py safejit-riscv64` generates `SafeJIT/RV/Symbols.lean` from the ELF symbol
   table and the anonymous `.rodata` strings. Proofs write addresses symbolically:
   `&calloc#64`, `&fmod+0xdc`, `&"(null)"#64`, `&«end»#64` (keyword names use `«»`). The
   macro expands to the same numeral (`BitVec.ofNat w n` with `#w`) and rejects unknown
   names and offsets past the symbol's size. After a relink, regenerate this file and the
   names keep resolving, though function-internal offsets can still shift.
   `--rewrite FILE...` turns raw `0x4…` literals into this form. Anonymous jump tables stay
   section-relative (`&rodata+0x1b40`), and lemma names like `pA_be68` still mention addresses.
4. **Instruction-level program logic** (in progress): a step-indexed CPS logic, used in
   place of Iris.
   - `Proc/Logic.lean`: `SafeN n σ` (safe for `n` steps), with `safeN_step`, `safeN_later`
     and the adequacy theorem `safe_of_safeN` (`∀ n, SafeN n` from `Init` gives `Safe`).
   - `Proc/ISA.lean` (generated): a functional semantics `Instr.next` over an abstract
     state `AState` (pc, `x`, `f`, memory, OS), with `Instr.sem_next` connecting it to
     `Instr.Sem`.
   - `Prog/WP.lean`: `Wp n s` (every process state with architectural state `s` is
     `SafeN n`), the instruction rules `wp_insn`/`wp_insn_later` (the latter for back
     edges by Löb induction on `n`), and the syscall rule `wp_ecall`.
   - `Prog/Tactic.lean`: `wp_step` executes the text instruction at a literal pc. It
     looks the word up by `rfl` in the generated `textAt` search tree, simplifies the next
     state, and leaves data-access preconditions as goals.
   - `Prog/Spec.lean`: function specs, either as `Wp n post → Wp n pre` or in
     calling-convention form (the continuation receives the result registers and
     `Clobbers x x' rs`), for `memset`, `memcpy`, `strlen` and `_Exit`. The other libc
     specs are now separation-logic proofs (`Sep/*`, below).
   - `Prog/Start.lean`: `binarySafe_of_main` runs `_start` and the prologue of
     `__libc_start_main` symbolically, reducing `BinarySafe` to `Wp` at `main` from every
     `MainEntry` state.
   - `Proc/MemFacts.lean`: lemmas for memory ranges and stores.
4b. **Separation logic** (`SafeJIT/Sep/*`, in progress; the program proofs now live here).
   The process is an iris-lean language whose steps are whole instructions (`Sep/Lang.lean`),
   and specs are Iris weakest preconditions in calling-convention form: the continuation
   gets the new register file, `Clobbers x x' callerSaved` and the returned resources.
   - Proofs depend on specifications, not on other proofs (`SafeJIT/Holds.lean`), so the
     function proofs build in parallel. Each module `X` of `Sep/` and `Jit/` that proves
     specifications is split in two:
     - The interface `Intf/X` states each specification with
       `spec_theorem foo_spec … : ⊢ … -∗ WP …`, or as a proposition with
       `spec_theorem foo_spec := ∀ …`. It also holds the definitions and lemmas that other
       modules use.
     - The proof module `X` imports only the interfaces of its callees. It assumes each
       callee's statement as a section variable `[Holds bar_spec.Stmt]` and proves the
       specification with `spec_holds foo_spec := by …`, as if it were a theorem with the
       signature of `foo_spec`. Recursive proofs refer to themselves as `foo_spec_pf`.
       `spec_holds` registers the proof as an instance that is parametric in the
       callees' assumptions.

     `EngineGS` (tagged `@[spec_param]`) stays a parameter of the statement `foo_spec.Stmt`;
     every other section variable is quantified inside it. The top-level module
     `Sep/Safe.lean` imports every proof module and closes the specifications callees first
     with `spec_link` (`SafeJIT/HoldsLink.lean`), which keeps each instance search small.
     No axioms are involved: a missing proof leaves an instance that can't be resolved.
   - `Sep/Rules.lean`, `Sep/Tactic.lean`: one rule per instruction class. `instrAt pc w` is a
     persistent, read-only, executable word, so the same rules fetch from `.text` and from
     JIT code. `sl_step`, `sl_cases`, `sl_regs` and `sl_simp` execute straight-line code.
   - Stack layout is read off the code rather than typed into the proofs:
     - `sl_step Hc` (without `with H`) finds the points-to a load or store accesses by
       its address, splitting it out of a `slots` block if needed (explicit `with H`
       hints were stripped wherever this search finds the same hypothesis);
     - `sl_steps Hc` runs up to the next branch, jump or `ecall` (e.g. a whole
       prologue/epilogue, however the compiler scheduled it);
     - `sl_slots H : slots a k` gathers the words and blocks covering a frame back up;
     - `Sep/Frame.lean`: `frameSaves &fn` scans `fn`'s prologue for its spills, and
       `savedAt S x (frameSaves &fn)` owns them. `sl_saved`/`sl_unsave` build and split
       it. `spillsIn lo hi` collects the spills of a code range, for shrink-wrapped
       prologues (`vm_call`'s `vcSv`/`vcSaved`). Address matching uses local equations
       such as `h2 : y 2 = x 2 - 160`. Examples: `main_save`/`main_epi`
       (`Sep/MainSpec.lean`), `gjc_main`/`gjc_fin` (`Jit/GJcE`, `Jit/GJc`),
       `vc_ret`, `vcFr_close` and `vc_deopt` (`Sep/InterpCall`, `Sep/InterpVC`).
       `wordsAt S sv` owns the same slots with any contents (`vm_call`'s not-yet-filled
       `vcSu`, `fmt_e`'s late spills `eLateL`); `sl_words` builds it. `global_index`,
       `install_natives` and `fmt_e` take their saved registers from the code this way
       (`giSaved`, `inSaved`, `eSaved`).
   - `Sep/Points.lean`, `Sep/Bytes.lean`, `Sep/Slots.lean`: multi-byte points-to `ptsN`,
     byte strings and stack `slots`.
   - Architecture-neutral modules, shared with the x86 development (`../X86/`; they are in the `SafeJIT` library, `proofs/SafeJIT/`), import neither
     Sail model: `Sep/Ghost.lean` (the ghost state `EngineGS`, `↦ₘ`, `osIs`, `cleanAt`),
     `Sep/PtsN.lean` (`ptsN`, `cleanN`), `Sep/Bytes.lean`, `Sep/Slots.lean` and
     `Sep/BootMem.lean` (the initial cells, `memBytes`). Their RV64 counterparts are
     `Sep/Res.lean` (`MemOK`, the state interpretation and adequacy), `Sep/Points.lean`
     (`ptsN` against `MemOK`) and `Sep/BootCells.lean`.
   - Shared models of runtime data structures live in `Sep/Model/`:
     `Sep/Model/Malloc.lean` (size classes, `allocInv`, `mblock`) and `Sep/Model/Heap.lean`
     (shapes, objects, the collector's state and `heapL`/`heapInv`, with their ghost-state
     lemmas) and `Sep/Model/Errno.lean` (`errno`). The kernel-facing byte lemmas
     (`bytes_alloc`, `bytes_free`, `pageUp`, `osIs_agree`, …) are in `Sep/Bytes.lean`. They refer to globals only through the class `Sep/Layout.lean` (`malloc`'s,
     the shapes', the collector's, the natives' and `errno`'s addresses), and to JIT code only through
     the class `JitModel` (`Sep/Model/Heap.lean`). Each target provides instances:
     `Sep/LayoutRV.lean` and `rvJit` (`Sep/Intf/Heap.lean`, from `Jit.compile`) here.
     `LayoutRV` tags `Layout.cur = &cur#64` and friends `@[simp, bitvec_to_nat]`, so
     `simp` and `bv_omega` see numerals; reducible `rfl` (as in `rw` and `sl_simp`) does
     not, and needs an explicit `rfl`. Proofs about JIT code rewrite with `jitCode_rv`.
   - libc and the runtime: `malloc` and friends, string functions, `strtod`, the
     `printf` family, stdio, `to_string`, the bignum formatter, `js_error` and the binary and
     unary operators (`Sep/Malloc.lean` through `Sep/UnOp.lean`).
   - `Sep/Malloc.lean`: `malloc_spec` for the size-class allocator. `allocInv` owns `cur`,
     `end`, the zero-filled arena `[cur, end)` and the 95 free lists in `bins`. `malloc(n)`
     returns `0` or an `mblock`: 16-aligned and zeroed, behind a header holding `n`, and
     owning its padding up to the class capacity (`mpad`). It pops the class's free list or
     carves from the arena (`mmap`ing a new one when needed).
   - `Sep/Alloc.lean`: `calloc_spec`, `free_spec` (give an `mblock` back to its free list),
     `free_any` (also `free(NULL)`, via `freeable`) and `realloc_spec`. `realloc` returns
     `0`, the old block in place (when its class is large enough), or a fresh `mblock`
     whose first bytes copy the old contents; the old block is then freed. Callers that
     free (the JIT compiler's scratch buffers, loop patch lists, `to_string` buffers) keep
     the `mblock` instead of forgetting it.
   - `Sep/Heap.lean`: the heap invariant `rtWorld`. Every live object has a persistent
     `objAt p k` (kind, immutable fields) and a body owned by the heap map. A value is valid
     (`valOk`) if it is a number, a special, or a tagged pointer to a live object.
   - `Sep/Epoch.lean`: GC epochs. `objAt`, `valOk` and the heap invariant are parametric in
     a `HeapGS` instance, the current epoch. `epT HG HG' rs` says that the roots `rs` valid
     in `HG` are still valid in `HG'` (lemmas `epT_refl`, `epT_trans`, `epT_valOk`, ...).
     `heap_epoch`/`vm_epoch` (`Sep/Interp.lean`) perform the epoch switch at `vm_call`
     (currently a no-op GC). The caller's continuation `vcKR` carries its root stack
     (`vstk Bl rs`) across the call, and `vcK` and the JIT's `jKont` quantify over the epoch
     they resume in. `vc_cnt` (`Sep/InterpVC.lean`) is the switch point.
   - The collector (`Sep/Gc*.lean`, `Sep/VmCall.lean`). `vm_call` is a wrapper that runs the
     mark-sweep collector `gc` (`src/gc.c`) once enough objects were allocated, then
     `vm_call_body`. `gc_spec` (`Sep/GcSpec.lean`) proves that `gc`, given the callee, the
     VM stack and the globals as roots, ends the heap epoch with every root still valid
     (`epT`). The proof is split by phase: the marking invariant `markSt`/`mEnt`
     (`Sep/GcInv.lean`), `gc_mark` (`Sep/GcMark.lean`), the root loops (`Sep/GcRoots.lean`),
     draining the mark stack (`Sep/GcDrain.lean`), the sweep, which frees the unmarked
     strings and arrays (`Sep/GcSweep.lean`), and the new epoch, whose ghost map keeps only
     the marked objects (`gc_epoch`, `Sep/GcEpoch.lean`).
   - `Sep/Natives.lean`: every native meets `NatSpec`. `Sep/Globals.lean` covers globals,
     `install_natives` and `vm_init`. `Sep/Bytecode.lean` defines bytecode
     well-formedness (`CodeWF`).
   - The interpreter (`Sep/Interp*.lean`). `VC` (`Sep/Interp.lean`) specifies
     `vm_call(callee, args, argc)` for any valid callee and arguments: it returns a valid
     value or exits through a JS error, within a native stack budget that depends on
     `call_depth`. `vm_call_spec : ⊢ □ JH -∗ VC` (`Sep/InterpVM.lean`) proves it by Löb
     induction from `JH`, the specifications of the JIT entry points `jit_compile`,
     `jit_has_entry` and `jit_enter`. This covers every opcode handler, the dispatch loop,
     argument setup, tier-up, OSR entry, deopt resume and the native tail call. JIT code
     may call back into `vm_call` one level deeper, so `jit_enter` assumes `▷ VC`.
     `JH` is discharged by `jh_holds` (`Jit/JcSpec.lean`; see step 6).
5. **Specs of the C code**, function by function on the binary:
   * libc: allocation, string comparison, integer parsing (done), formatting, `strtod`, I/O;
   * heap invariant: objects, arrays (`len ≤ cap`, `cap` elements), strings;
   * value invariant: NaN-boxing tags and pointer validity;
   * frame invariant: `slots[0, nlocals + depth(pc))` within `vm_stack`, as established
     by bytecode well-formedness;
   * the compiler: every emitted function is well-formed bytecode;
   * interpreter dispatch for every opcode.
6. **The JIT**. A Lean functional model `Jit.compile` of `jit_compile`
   (`SafeJIT/RV/Jit/Model.lean`, a function-by-function transcription in a state monad over
   `struct J`), from bytecode and feedback to instructions. It is differentially tested
   against the C JIT by `tests/jitmodel/run.sh`, which dumps every compilation of the tests
   and benchmarks from an instrumented build and checks that the model produces identical
   code words, pc maps and failure flags. Both proofs are done: the binary's `jit_compile`
   writes exactly the model's code and pc map (`Jit/Jc*.lean`, `jit_compile_spec`), and,
   **for every well-formed function and every feedback**, the emitted
   code preserves the frame and value invariants (`Jit/Inv.lean` and the per-opcode files). That theorem is built from per-opcode
   template lemmas, soundness of the abstract slot/local types used for guard elimination,
   and correctness of the deopt/OSR exits, which store pc and depth consistently with the
   interpreter. `mprotect` to R+X and a *successful* `riscv_flush_icache` make the code
   fetchable. In the separation logic, a persistent `cleanAt a` token (`Sep/Ghost.lean`)
   records that byte `a` is read-only and clean. `instrAt` requires it, and only the flush
   rule (`wp_sys_flush_icache`) or boot hands it out. `jit_compile` unmaps the code and
   fails if the flush fails.
   `jh_holds` (`Jit/JcSpec.lean`) packages this as the `JH` clause the interpreter assumes.
7. **Adequacy**: `safe_of_safeN` and its instantiation `binarySafe_of_wp` (done);
   `binarySafe_of_main` reduces `BinarySafe` to the safety of `main`.
8. **The main theorem**: `memory_safe : BinarySafe` (`Sep/Safe.lean`), for all command-line
   arguments including the debugging options `--trace-jit`, `--dump-jit` and `--dump-bytecode`, is proven,
   with no `sorry`. It combines `memory_safe_of_cp` (`Sep/Boot.lean`) with the specification of the
   bytecode compiler, `cp_spec : ⊢ CP` (`Sep/CompProg.lean`), once `spec_link` has closed
   every specification. `memory_safe_elf : ElfSafe` restates it over the raw ELF file.
