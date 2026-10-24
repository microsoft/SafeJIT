# Verifying the juicy binary

Goal: prove in Lean 4 that the static riscv64 `juicy` executable **never crashes on any
input**, including while running the machine code its JIT generates. As in
[xv6iris](https://github.com/mit-pdos/xv6iris), the object of verification is the binary
itself, executed instruction by instruction against the
[Sail RISC-V model](https://github.com/riscv/sail-riscv), using separation logic from
[iris-lean](https://github.com/leanprover-community/iris-lean). We build on xv6iris's
MachCSL (a pinned lake dependency) for the Sail model, the free-monad Sail interface and
its RISC-V lemmas.

```sh
cd proofs && lake build     # first build compiles MachCSL + the model (~45 CPU-minutes)
```

## The theorem (`JuicySteak/Proc/Theorem.lean`)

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

## The trusted base

* **The Sail RISC-V model** (as generated in xv6iris) and the free-monad Sail library.
* **The process abstraction** (`Proc/Lang.lean`, `Proc/Init.lean`): one U-mode hart with
  `satp = Bare` over a byte-addressed address space with per-page RWX protection;
  sequentially consistent memory; no signals; no interrupts.
* **The syscall contract** (`Proc/Syscall.lean`): `read`, `write`, `openat`, `close`,
  `lseek`, `mmap` (anonymous only), `mprotect`, `munmap`, `clock_gettime`,
  `riscv_flush_icache`, `exit_group`. Every call except `exit_group` may fail with any errno.
* **The exec writes** (`execWrites` in `Proc/Init.lean`): the register state Linux sets up.
* **The ELF dump** of the binary into Lean (to come).

Floating point is *not* trusted. The model's softfloat operations are opaque functions,
and the engine's safety does not depend on their results: NaN-boxing canonicalizes every
double with an integer test (`mk_double` in `js.h`, `canon_nan` in `jit.c`). Any value
derived from a floating-point result, such as an index from `fcvt`, is bounds-checked
before it is used.

## Engine changes made for verifiability

* **Hardened against every crash found by review and fuzzing.** Deep nesting, cyclic
  arrays, lexer out-of-bounds reads, length overflows, unchecked `realloc`/`mprotect`.
  See the "Limits and errors" section of the top-level README. `make robustness` exercises
  them.
* **Bytecode metadata by construction.** The compiler records each instruction's stack depth
  and jump-target flag as it emits, instead of running a separate analysis. The proof splits
  into a bytecode well-formedness predicate, which the compiler is proved to establish
  (operands in range, stack depths consistent along every path, no underflow,
  `depth + pushes <= max_stack`), and safety of the interpreter and JIT for any well-formed
  bytecode.
* **Freestanding libc** (`src/libc`): no glibc, raw syscalls, a static 64 MiB stack, bump
  allocation, and fixed-size bignums.

## Proof architecture (roadmap)

1. **Process language and theorem statement** — done (`Proc/*`).
2. **ELF dump**: the `juicy` ELF's segments and symbols as Lean data, plus decoding lemmas.
3. **Instruction-level program logic** over `Proc`: weakest preconditions per instruction,
   points-to for registers and memory with protections, and the syscall rules.
4. **Specs of the C code**, function by function on the binary:
   * libc: allocation (fresh, disjoint, zeroed), formatting, `strtod`, I/O;
   * heap invariant: objects, arrays (`len ≤ cap`, `cap` elements), strings;
   * value invariant: NaN-boxing tags and pointer validity;
   * frame invariant: `slots[0, nlocals + depth(pc))` within `vm_stack`, as established
     by bytecode well-formedness;
   * the compiler: every emitted function is well-formed bytecode;
   * interpreter dispatch for every opcode.
5. **The JIT**. A Lean functional model `jitModel` of `jit_compile`, from well-formed bytecode
   and feedback to instructions; a proof that the binary's `jit_compile` refines it; and a
   generic theorem that **for every well-formed function and every feedback**, the emitted
   code preserves the frame and value invariants. That theorem is built from per-opcode
   template lemmas, soundness of the abstract slot/local types used for guard elimination,
   and correctness of the deopt/OSR exits, which store pc and depth consistently with the
   interpreter. `mprotect` to R+X and `riscv_flush_icache` make the code fetchable.
6. **Adequacy**: from the Iris invariant to `Safe`.
