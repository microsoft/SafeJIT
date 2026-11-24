# The SafeJIT engine

This is the technical description of the engine. See the [top-level README](../README.md) for the
project's goals and the [proofs README](../proofs/README.md) for the verification. Paths and
`make` targets below are relative to the repository root.

A small JavaScript engine written in C (~3k lines, plus a ~1.3k-line freestanding libc). It has:

* a single-pass **compiler** from a JS subset to stack bytecode,
* an **interpreter** that records **type feedback** per instruction,
* a **baseline JIT for RV64IMD** that **speculates** on the observed types,
  guards its assumptions, and **deoptimizes** back to the interpreter when a guard fails,
* **on-stack replacement (OSR)** at loop headers, and
* a small RV64 disassembler, so you can read the code the JIT generates, and
* a second, **x86-64 backend** (`src/x86_64/jit.c`) for running natively on x86 hosts, also
  proved safe (`proofs/SafeJIT/X86/`).

```
 source ──► compiler.c ──► bytecode ──► interp.c ──(hot + feedback)──► jit.c ──► RV64 code
                                          ▲                                        │
                                          └──────────── deopt (guard failed) ◄─────┘
```

## Building and running

`make` builds two static binaries from the same engine and libc: `./safejit-riscv64` (the
RISC-V JIT, `src/jit.c`) and `./safejit-x86_64` (the x86-64 JIT backend). On an x86 host the
RISC-V one is cross-compiled and run under qemu-user:

```sh
sudo apt install gcc-riscv64-linux-gnu libc6-dev-riscv64-cross qemu-user
make                 # builds ./safejit-riscv64 and ./safejit-x86_64
make test            # runs tests/cases/*.js in 4 tiering modes on both binaries, compared with Node
make bench           # interpreter vs. JIT timings
make safejit-host    # host-native build against glibc (interpreter only)
make libc-test       # differential tests of src/libc against the host glibc
make robustness      # ~200 hostile inputs x 4 modes: must exit cleanly, never crash

qemu-riscv64 ./safejit-riscv64 bench/mandel.js
./safejit-x86_64 bench/mandel.js
```

On a real RISC-V machine, run `./safejit-riscv64` directly. `test`, `robustness` and `bench`
also exist per binary (`make test-riscv64`, `make bench-x86_64`, ...), and `ARCH=riscv64` or
`ARCH=x86_64` restricts every target to one binary (e.g. `make ARCH=x86_64 test`). The x86-64
binary runs natively on an x86-64 host (set `X86_CROSS=x86_64-linux-gnu-` and
`X86_RUN=qemu-x86_64` elsewhere; `RV_CROSS` and `RV_RUN` likewise for RISC-V).

The x86-64 build is verified too (`proofs/SafeJIT/X86/`, against the Sail x86-64 model; the
debugging flags are excluded). `src/x86_64/jit.c` is a port of `src/jit.c` with the same frame
layout, strategies, guards, deopt protocol, loop facts, register locals and virtual operand
stack. Its bytecode-level logic (`strategy()`, abstract types) is a copy, because refactoring
`src/jit.c` would change the verified binary. Keep the two in sync. Register use on x86-64:
`rbx` = slots, `rbp` = frame, `r12`–`r15` = locals 0–3 (`NLREG = 4`), `rsi`, `rdi`, `r8`, `r9`
= virtual-stack pool (`NPOOL = 4`), `rax`/`rcx`/`rdx` and `r10`/`r11` = scratch. The helper
table and globals are addressed by absolute 32-bit displacement (the binary is not PIE), and the
int tag and `false` are loaded with `movabs` when needed. The RISC-V build is unaffected by
the x86-64 one: its sources, flags and link order are unchanged.

Neither binary uses glibc: both link against `src/libc`, a small freestanding
C library written to be easy to verify (straight-line code, bounded loops, fixed-size
buffers, no heap in the number conversions). `_start` switches to a static 64 MiB stack,
`malloc` is a size-class allocator over 64 MiB mmap'ed chunks (`free` pushes the block
onto its class's free list, which `malloc` reuses), and
`printf("%e")`/`strtod` are exact (correctly rounded) using a fixed 4096-bit bignum.
`strtod` deliberately accepts only decimal numbers, hexadecimal *integers* and `Infinity`
(no `inf`/`nan` words or hex floats), matching what JavaScript needs.

Flags:

| flag | meaning |
|---|---|
| `--no-jit` | interpreter only |
| `--jit-threshold=N` | calls/loop iterations before compiling (default 200) |
| `--max-deopts=N` | after N deopts a function stays interpreted (default 8) |
| `--trace-jit` | log compiles, OSR entries and deopts |
| `--dump-jit` | disassemble generated code, annotated with bytecode and chosen strategy |
| `--dump-bytecode` | print the bytecode |

## Supported language

`let`/`const`/`var`, numbers, strings, booleans, `null`, `undefined`, arrays (`[..]`, `a[i]`, `.length`),
top-level `function` declarations with recursion, `if`/`else`, `while`, `for`, `break`, `continue`, `return`,
all the arithmetic, bitwise, comparison and logical operators, `?:`, compound assignment, `++`/`--`.
Builtins: `print`, `sqrt`, `floor`, `Array(n)`, `push(a, v)`, `clock()`.

Not supported: objects, closures and exceptions. A mark-sweep collector (`gc.c`) frees
unreachable strings and arrays at calls. Functions are immortal, and JIT code that a deopt
throws away is not freed; each function is recompiled at most `--max-deopts` times, so this
leak is bounded by the program size.

### Limits and errors

The engine is meant to never crash, whatever the input (see `proofs/`). Every resource limit
is an explicit, clean error (exit status 1) instead of undefined behaviour:

| limit | value | error |
|---|---|---|
| syntactic nesting (expressions + statements) | 1000 | `SyntaxError: nesting too deep` |
| bytecode / constants / locals per function | 65535 each | `SyntaxError` |
| operand stack depth per function | 30000 | `SyntaxError: expression too complex` |
| call depth | 20000 | `RangeError: Maximum call stack size exceeded` |
| string length | 2^30 - 25 | `RangeError: Invalid string length` |
| nested array-to-string conversions | 1000 | `RangeError: Maximum call stack size exceeded` |
| source file size | 1 GiB | error reading the file |

Converting a cyclic array to a string prints the cycle as `""`, as in Node. Running out of
memory is a clean `out of memory` exit. A backslash-newline inside a string literal is a
`SyntaxError` (real JS treats it as a line continuation).

### Bytecode invariants

The compiler records, while it emits each instruction, the operand stack depth before it and
whether a jump targets it (the JIT turns stack slots into fixed frame offsets and starts basic
blocks at jump targets). Nothing re-checks the bytecode at run time: that every operand is in
range, that every path reaches an instruction with the same stack depth, and that the stack
never underflows are properties of the compiler, to be proved (see `proofs/`).

## How it works

### Values: NaN-boxing (`js.h`)

Every value is 64 bits. A double is stored as-is. Other types are hidden in the NaN space:

| top 16 bits | meaning |
|---|---|
| `< 0xFFF9` | double (NaNs are canonicalized to `0x7FF8…`) |
| `0xFFF9` | int32 in the low 32 bits |
| `0xFFFA` | special: false=0, true=1, null=2, undefined=3 |
| `0xFFFC` | pointer to a heap object (strings, arrays, functions) |

A type check is a shift and a compare, which keeps JIT guards cheap.

A double whose bits would read back as another type is unsafe, so every double result is
canonicalized with an *integer* test (`bits >= 0xFFF9 << 48` becomes `0x7FF8…`), in
`mk_double` and after every floating-point instruction the JIT emits. RISC-V already
produces canonical NaNs, but the integer test means memory safety does not depend on
floating-point semantics at all.

### The shared frame: why OSR and deopt are easy

The interpreter and the JIT use the **same frame layout**: `slots[0..nlocals)` holds the locals and the
operand stack follows them. Between bytecode boundaries the JIT keeps the first few locals in
callee-saved registers and lets operand-stack values stay *pending* (in a scratch register, or
as a not-yet-loaded local or constant). Pending values are flushed to `slots` at jump targets
and before calls, and register locals are written back to `slots` before every runtime call and
deopt. So whenever control leaves compiled code, the frame is exactly what the interpreter expects:

* **Deopt** = materialize the pending stack slots the stub records, write back the register
  locals, store `pc` and the stack depth into the frame and return. The interpreter resumes at that pc.
* **OSR** = load the register locals from `slots` and jump into the compiled code at the native
  address of the loop header's pc.

This is the simplest form of the deopt metadata real JITs (V8, SpiderMonkey, JSC) use to rebuild
the interpreter frame from registers.

### Type feedback (`interp.c`)

The arithmetic, comparison, conditional-jump and element-access instructions OR a bit into `fn->feedback[pc]`:
`int`, `double` (also set when int inputs overflow int32), `bool`, `array`, `other`.

### Speculation (`jit.c: strategy()`)

From the feedback, each instruction gets a strategy:

| feedback | strategy | code |
|---|---|---|
| only `int` | **int** | guard tags, 32-bit ALU op, overflow / `-0` checks |
| `int`/`double` | **double** | guard numbers, convert, FPU op |
| only `bool` | **bool** | branch on the raw bits |
| only `array` | **array** | guard tag, object type, bounds; direct load/store |
| (none) | **deopt** | the interpreter never ran this code: deopt unconditionally ("soft deopt") |
| anything else | **generic** | call a C helper in `runtime.c` |

If a guard fails, we jump to a small stub that records the pc and deopts. The interpreter then
updates the feedback (e.g. adds `double` after an overflow), the old code is thrown away, and
after enough executions the function is compiled again with the wider types. The
soft deopt matters: without it, code in a branch that hadn't run yet when the function was compiled
would stay generic forever. On `sieve`, adding soft deopts took the speedup from 1.3× to ~20×.

### Guard elimination

Inside a basic block the JIT tracks an abstract type for each stack slot and each local. After
`i < n` is checked as int, a later `i + 1` doesn't check `i` again. Results of int operations are
known to be int, `a.length` is int, and so on. Everything is forgotten at jump targets. (Carrying it across
loop back-edges needs a fixpoint; see the exercises.) Compare + conditional jump pairs are fused into a
single RISC-V branch.

## Reading `--dump-jit`

```
  ;   18  GET_LENGTH      feedback={arr} -> array
      d4:  ld      a0, 32(s1)          # load operand from slots
      d8:  srli    t0, a0, 48          # tag
      dc:  addi    t1, s4, 3           # s4 = 0xFFF9, +3 = pointer tag
      e0:  bne     t0, t1, 110         # guard: is it an object?
      e4:  slli    a0, a0, 16          # unbox pointer
      e8:  srli    a0, a0, 16
      ec:  lwu     t0, 0(a0)           # object type
      f0:  li      t1, 1
      f4:  bne     t0, t1, 110         # guard: is it an array?
      f8:  lwu     a3, 4(a0)           # length
      fc..104:                          # box as int32
     108:  sd      a3, 32(s1)
     10c:  j       11c
     110:  li t0, 18 ; li t1, 2 ; j 58 # deopt stub: pc=18, stack depth=2
  ;   19  LT              feedback={int} -> int
     11c:  ld      a0, 24(s1)
     120:  ld      a1, 32(s1)
     124:  srli    t0, a0, 48
     128:  bne     t0, s4, 140         # guard only `i`: length is already known int
     12c:  sext.w  a0, a0
     130:  sext.w  a1, a1
     134:  blt     a0, a1, 13c         # fused with the following JMP_IF_FALSE
```

Pinned registers: `s1` = slots, `s2` = int tag, `s3` = `false`, `s4` = `0xFFF9`, `s5` = frame,
`s6` = helper table, `s7` = globals.

## Source map

| file | contents |
|---|---|
| `src/js.h` | value representation, objects, frame, opcode list, feedback bits |
| `src/compiler.c` | lexer, Pratt parser, bytecode emitter, stack-depth analysis, bytecode disassembler |
| `src/interp.c` | interpreter, feedback recording, tier-up, OSR, deopt handling, calls |
| `src/jit.c` | RV64 encoders, strategies, guards, code generation |
| `src/runtime.c` | generic JS semantics (conversions, `+`, comparisons, number printing), builtins |
| `src/rvdisasm.c` | RV64IMD disassembler |
| `src/x86_64/jit.c` | x86-64 JIT backend (port of `src/jit.c`) |
| `src/libc/` | freestanding C library; `sysnr.h`, `syscall.c` and `start.S` (`x86_64/start.S`) are per-architecture |
| `proofs/` | Lean 4 proof that the binary never crashes (see `proofs/README.md`) |

## Benchmarks (qemu-riscv64 on x86-64)

| bench | interp | jit | speedup |
|---|---|---|---|
| fib | 0.29s | 0.14s | 2.1× |
| loop | 8.77s | 3.19s | 2.7× |
| mandel | 5.11s | 0.28s | 18.2× |
| sieve | 4.27s | 0.22s | 19.6× |

`fib` is limited by calls, which go through the C runtime. `loop` is limited by memory traffic through `slots`.

## Possible extensions

Each of these would also have to be verified. See "What's missing" in the
[top-level README](../README.md) for how each fits the proof.

1. **Wider register allocation**: keep pending stack values in registers across merge points
   (joining the register maps), and allocate more locals.
2. **Fast calls**: guard on the callee and call its JIT code directly, without going through `rt_call`.
3. **Int-ification of doubles**: results of double ops that are whole numbers could be stored as int32.
4. **Reclaiming JIT code**: free the code a deopt throws away once no activation is running it.
