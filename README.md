# SafeJIT: a JIT engine verified down to the machine code

SafeJIT is a small JavaScript engine with a **speculating JIT compiler**, together with a
machine-checked proof, in Lean 4, that **its compiled RISC-V binary never crashes on any input,
including while it runs the machine code that its JIT generates at run time**.

It is a demonstrator. The engine is small, but the theorem has the shape we would want for a
production JIT engine, and it covers the part of a JIT that is hardest to get right:
type speculation, guards, deoptimization and on-stack replacement. We think it shows that
end-to-end, binary-level verification of complete JIT engines for real languages is now feasible.

```
 source ──► compiler ──► bytecode ──► interpreter ──(hot + type feedback)──► JIT ──► RV64 code
                                          ▲                                             │
                                          └────────── deopt (guard failed) ◄────────────┘
            └──────────────────── all of it, plus runtime and libc, as one ELF binary ───────┘
                                   proved safe against the Sail RISC-V ISA model
```

* [`src/README.md`](src/README.md) describes the engine: language subset, value representation,
  feedback, speculation, deopt/OSR, building and benchmarks.
* [`proofs/README.md`](proofs/README.md) describes the proof: theorem, trusted base and
  proof architecture.

## Why verify JIT compilers?

JIT compilers exist to run **untrusted code as fast as possible**: JavaScript and WebAssembly
from any web page, and eBPF programs loaded into the Linux kernel. Their input is chosen by the
attacker and their output runs at full native privilege, outside any type system. A logic bug in
the optimizer, such as a guard that was wrongly removed or a type assumption that is not
invalidated, turns directly into memory corruption. That makes them one of the most valuable
attack surfaces in practice:

* **They are the entry point of most browser exploits.** All Chrome exploits caught in the wild
  in 2021–2023 started with renderer memory corruption, and 60% of those were V8 bugs.
  Historically "roughly half" of the V8 bugs found and exploited were in one of its compilers
  ([V8 team, 2024](https://v8.dev/blog/sandbox)). Microsoft found that ~45% of V8 CVEs were
  JIT-related and that more than half of in-the-wild Chrome exploits abused a JIT bug
  ([Edge security team, 2021](https://microsoftedge.github.io/edgevr/posts/Super-Duper-Secure-Mode/)).
* **They are exploited as zero-days.** Google tracked 97 zero-days exploited in the wild in 2023.
  19 were browser zero-days, and 9 of those were in JavaScript engines; historically about 60% of
  browser RCE bugs are in the JS engine
  ([Google TAG & Mandiant, 2024](https://storage.googleapis.com/gweb-uniblog-publish-prod/documents/Year_in_Review_of_ZeroDays.pdf)).
  In 2021, 6 of the 14 Chrome zero-days were in V8, including a TurboFan type confusion
  caused by a missing deoptimization (CVE-2021-30632), and 4 of the 7 WebKit zero-days were in
  JavaScriptCore ([Project Zero](https://projectzero.google/2022/04/the-more-you-know-more-you-know-you.html)).
* **They are worth millions.** In 2024 the exploit broker Crowdfense offered up to $3M for a
  Chrome exploit chain, $3.5M for Safari, $3–5M for zero-click WhatsApp/iMessage exploits and
  $5–7M for iPhone zero-click chains
  ([TechCrunch](https://techcrunch.com/2024/04/06/price-of-zero-day-exploits-rises-as-companies-harden-products-against-hackers/)).
  Zero-click chains against messengers often still have a JavaScript stage. Operation
  Triangulation, for example, ran its kernel exploit from JavaScript inside iMessage
  ([Kaspersky](https://securelist.com/operation-triangulation-the-last-hardware-mystery/111669/)).
* **The standard mitigation is to turn the JIT off.** Apple's Lockdown Mode for at-risk users
  disables JIT compilation ([Apple](https://support.apple.com/en-am/guide/personal-safety/ipsd5baf79d0/web)),
  and so does Edge's Enhanced Security Mode
  ([Microsoft](https://learn.microsoft.com/en-us/deployedge/microsoft-edge-security-browse-safer)).
  That costs 1.5–10× or more in performance on compute-heavy code (V8 team, above).
* **Memory-safe languages do not help.** "Memory safety cannot be guaranteed by the compiler if
  a compiler is directly part of the attack surface" ([V8 team](https://v8.dev/blog/sandbox)).
  Rust code can still emit wrong machine code.
* **eBPF has the same problem in the kernel.** Bugs in the verifier's range analysis
  (CVE-2021-3490, CVE-2023-2163, CVE-2024-53125, …) give local privilege escalation and
  container escape, and many distributions now disable unprivileged BPF by default
  ([Google Bug Hunters](https://bughunters.google.com/blog/a-deep-dive-into-cve-2023-2163-how-we-found-and-fixed-an-ebpf-linux-kernel-vulnerability)).

Fuzzing (e.g. [Fuzzilli](https://github.com/googleprojectzero/fuzzilli),
[JIT-Picking](https://dl.acm.org/doi/10.1145/3548606.3560624)) and sandboxing (the V8 sandbox)
reduce the damage. A proof can remove the bug class.

## What is proved

```lean
theorem memory_safe : BinarySafe  -- proofs/SafeJIT/Sep/Safe.lean
```

For **every** command line (including the debugging flags `--trace-jit`, `--dump-jit` and
`--dump-bytecode`) and **every** file system, the statically linked RV64 ELF binary `safejit`,
executed instruction by instruction on the official
[Sail RISC-V model](https://github.com/riscv/sail-riscv), never gets stuck. It never executes an
illegal instruction or traps, never touches memory that is unmapped or has the wrong
protection (including fetching from JIT code that has not been made executable), and makes only
well-formed system calls. This holds for any JavaScript program the user supplies and any type
feedback it produces. The proof has no `sorry`.

The theorem is about the **binary**. It covers everything in it:

* the lexer, parser and bytecode compiler (proved to emit well-formed bytecode);
* the interpreter, its type-feedback recording, tier-up, OSR entry and deopt resume;
* the **JIT compiler** `jit_compile`, and the code it generates for every well-formed function
  and every feedback: speculative int/double/bool/array fast paths, type guards, guard
  elimination from abstract types, fused compare-and-branch, deopt stubs and OSR entry points;
* re-entrancy between JIT code and the interpreter (JIT code calls back into `vm_call`);
* the runtime (NaN-boxed values, strings, arrays, conversions, number printing) and builtins;
* a freestanding libc (`malloc`, exact `strtod` and `printf("%e")`, stdio, syscall wrappers),
  `_start` and the program's startup.

The **trusted base** is the Sail RISC-V model (with the F/D extensions), a model of a Linux
user process (one hart, page protections, a contract for 11 system calls), the Lean kernel, and
`bv_decide`. The C compiler, assembler and linker are **not** trusted. Floating point is not trusted
either: no safety argument depends on the result of a floating-point instruction.

The JIT is verified in two layers:

1. `Jit.compile` is a Lean model of the JIT. Its key theorem: for every well-formed bytecode
   function and every type-feedback vector, the emitted code maintains the interpreter's frame
   and value invariants, and every guard failure or deopt leaves an interpreter state from
   which execution can resume.
2. A binary-level proof that the machine code of `jit_compile` in `safejit` writes exactly
   `Jit.compile`'s instructions and pc map into memory before it `mprotect`s them executable.

The theorem is **safety, not functional correctness**. We do not prove that `safejit` computes
what JavaScript specifies. For a JIT, safety is the security property: attackers need the
engine to crash (corrupt memory, execute attacker-controlled bytes, misuse system calls), so a
proof that it cannot crash rules out the exploit class above.

## Why this is a demonstrator, and what it demonstrates

1. **It is the right end-to-end theorem.** The statement is about the binary that is shipped,
   for every input, against an authoritative ISA model, with no trusted compiler. It covers code
   that does not exist until run time. A production engine would need the same statement for
   a larger binary.
2. **It implements, and verifies, the tricky part.** Speculation is where JIT security bugs
   live: a fast path chosen from observed types, guards that check those types, guards removed
   because an analysis says they are redundant, and deoptimization and OSR moving between
   compiled code and the interpreter. CVE-2021-30632 (missing deopt after a map change) and
   CVE-2019-8518 (a bounds check hoisted incorrectly) are bugs in exactly these mechanisms.
   SafeJIT has all of them, in their simplest form.

The engine supports a real JavaScript subset: numbers (int32 and double), strings, booleans,
arrays, objects (with hidden classes and inline caches), recursive functions and all the usual
operators and control flow. It runs the benchmarks 2–20× faster with the JIT than without. It
is also small: no closures or exceptions, a simple non-moving mark-sweep garbage collector for
strings, arrays and objects (JIT code is never freed), and only a baseline JIT with no register
allocation.

## Related work

| work | what is verified | level | theorem | speculation / deopt |
|---|---|---|---|---|
| Myreen, [POPL 2010](https://doi.org/10.1145/1706299.1706313) | JIT for a small bytecode language | x86 machine code | functional correctness | no |
| Jitk, [OSDI 2014](https://www.usenix.org/conference/osdi14/technical-sessions/presentation/wang_xi) | classic BPF JIT | Coq + CompCert, extracted | functional correctness | no |
| Jitterbug, [OSDI 2020](https://www.usenix.org/conference/osdi20/presentation/nelson) | Linux eBPF JITs, per instruction | Rosette model of the C | functional correctness | no |
| CertrBPF, [CAV 2022](https://doi.org/10.1007/978-3-031-13188-2_15); Agni, [CAV 2023](https://doi.org/10.1007/978-3-031-37709-9_12) | eBPF VM for RIOT; Linux eBPF verifier range analysis | Coq/C; SMT | correctness, isolation; soundness | no |
| Flückiger et al., [POPL 2018](https://doi.org/10.1145/3158137) | speculative optimizations in an IR (sourir) | IR | semantic preservation | yes |
| CoreJIT, [POPL 2021](https://doi.org/10.1145/3434327); Barrière et al., [POPL 2023](https://doi.org/10.1145/3571202) | JIT with speculation and deopt, native back end via CompCert | Coq model | semantic preservation | yes |
| VeRA, [PLDI 2020](https://doi.org/10.1145/3385412.3385968) | Firefox JIT range analysis | C++ pass, SMT | soundness of one analysis | – |
| VeriWasm, [NDSS 2021](https://www.ndss-symposium.org/ndss-paper/%d0%b4%d0%be%d0%b2%d0%b5%d1%80%d1%8f%d0%b9-%d0%bd%d0%be-%d0%bf%d1%80%d0%be%d0%b2%d0%b5%d1%80%d1%8f%d0%b9-sfi-safety-for-native-compiled-wasm/); vWasm, [USENIX Sec 2022](https://www.usenix.org/conference/usenixsecurity22/presentation/bosamiya); Crocus, [ASPLOS 2024](https://doi.org/10.1145/3617232.3624862) | Wasm AOT output; Wasm compiler; Cranelift lowering rules | x86 binary check; F*; SMT | sandbox safety; safety; rule correctness | no |
| CakeML, [POPL 2014](https://doi.org/10.1145/2535838.2535841) / [JFP 2019](https://doi.org/10.1017/S0956796818000229) | ML compiler and runtime | machine code | functional correctness | no (AOT) |
| Islaris, [PLDI 2022](https://doi.org/10.1145/3519939.3523434) | machine-code fragments | Sail Arm/RISC-V | functional correctness | – |
| xv6iris, [arXiv 2026](https://arxiv.org/abs/2609.04043) | the xv6 kernel and user programs | RISC-V binary, Sail | functional correctness | – |
| **SafeJIT** | **whole engine: compiler, interpreter, speculating JIT and its output, runtime, libc** | **RISC-V binary, Sail** | **safety for all inputs** | **yes, plus OSR** |

There are two lines of prior work. Work on **speculation and deopt** (sourir, CoreJIT) proves the
key compiler ideas correct on models and IRs, but stops before the interpreter, runtime and
machine code of a real engine. Work on **real JITs** (Jitk, Jitterbug, the Wasm and eBPF work)
covers machine code and production compilers, but only for small, statically typed languages
without speculation. To our knowledge, SafeJIT is the first proof at the machine-code level
that covers a whole engine for a dynamic language: interpreter, speculating JIT, the code it
generates, runtime and libc together. The proof technique comes from
[xv6iris/MachCSL](https://github.com/mit-pdos/xv6iris), which SafeJIT builds on: separation
logic ([iris-lean](https://github.com/leanprover-community/iris-lean)) over the Sail model,
as in Islaris.

## Binary verification does not make compilers obsolete

Kaashoek and Zeldovich verified xv6 at the binary level and argue that grounding proofs in
machine code "allows MachCSL to factor out the compiler, linker, assembler, and other parts of
the build process from the trusted computing base"
([§4.1](https://arxiv.org/abs/2609.04043)). Their proofs absorb GCC's optimizations for
free. We agree, and SafeJIT relies on the same idea: `gcc` is untrusted here as well.

A JIT shows where this argument stops. The machine code a JIT runs **does not exist when the
proof is done**. It is generated later, from programs and type feedback chosen by the attacker. The
binary can be verified, but one function in it is a compiler, and its specification has to
quantify over every program it could be given and every code it could emit. "For every
well-formed function and every feedback vector, the emitted code preserves the invariants" is a
compiler-verification theorem, and most of the work in the SafeJIT proof is spent there:
template lemmas for each opcode, soundness of the type analysis that removes guards, and
consistency of deopt and OSR exits with the interpreter. Binary-level verification removes
*gcc* from the trusted base. It does not remove the need to verify the compilers that are part of
the system. JIT engines are such systems, and they are some of the most attacked software that
exists. Verified-compiler research is still needed, now inside binary-level proofs.

## Development effort

SafeJIT was built in **about ten working days** (23 Oct – 9 Nov 2026, with interruptions)
by **one AI agent guided by one researcher**. The engine, the libc, the tests, the Lean model of
the JIT, the binary-level proofs and the proof tooling were all produced in that time.

| | lines |
|---|---|
| C (engine + libc) | ~4,400 |
| Lean (proofs and tactics) | ~194,000 |
| of which: bytecode compiler | ~32,000 |
| of which: JIT (model, generated code, binary refinement) | ~36,000 |

For scale: xv6iris took 102 days including building the framework, and seL4's proof took
about 20 person-years
([Klein et al., SOSP 2009](https://doi.org/10.1145/1629575.1629596)). The proof is about 45×
the size of the C code. That would be prohibitive for humans, but it is cheap for agents, and it
is largely mechanical. Proofs refer to code addresses symbolically (`&fmod+0xdc`), so most of
them survive a relink. We think this makes it plausible that
production JIT engines can be verified in a realistic timeframe with more resources.

## What's missing, and why we expect it to fit

The bet is that the remaining parts of a real engine are *more of the same* and fit the
current framework, while the hard part, speculation over attacker-controlled feedback, is
already done. Our assessment of the current proof:

* **Builtins and library**: the easiest part. Each native function is proved separately against
  a fixed interface (`NatSpec` in `Sep/Natives.lean`). Adding one is linear work and does not
  touch the JIT proof.
* **Objects, closures, exceptions**: these fit. Each new heap kind extends the heap
  invariant (`Kind`, `objBody` in `Sep/Heap.lean`) and the interpreter's opcode proofs. JIT
  fast paths for them have the same shape as the existing array path: tag guard, kind guard,
  bounds or shape check, then a direct access.
* **More optimizations**: these depend on the optimization.
  * Carrying type facts across loop back-edges (a CFG fixpoint) only changes which abstract
    types the JIT uses. Safety already goes through the soundness of those types (`tyOk`), so
    this is cheap.
  * **Register allocation** breaks the current simplifying invariant that the interpreter frame
    is complete at every bytecode boundary (`Jit/Inv.lean`). Deopt then needs metadata that maps
    registers to frame slots. This is the main step from a baseline JIT toward V8-style deopt,
    and it is a real change to the JIT invariant. We expect it to be manageable, because deopt
    and OSR are already proved against an explicit description of the frame.
  * An optimizing tier (SSA, inlining, bounds-check elimination, LICM) is where most production
    JIT bugs are. It is verified-compiler work at scale. The structure (a Lean model that is
    proved safe, and a binary proved to refine it) carries over. The binary refinement is
    mechanical (~12k lines for the current JIT).
* **Garbage collection**: the biggest risk to the bet. The proof treats a live object, and
  JIT code, as a *persistent* fact (`objAt`, `valOk`, `codeAt`) within a GC *epoch*
  (`HeapGS`): `malloc` is a verified size-class allocator with a real `free`, and heap
  validity is indexed by the epoch. `vm_call` is the safepoint where the epoch
  may change. Its callers hand over their roots (`vcKR`) and get them back valid in the new
  epoch (`epT`), and JIT continuations are generic in the epoch. A verified non-moving
  mark-sweep collector (`gc_spec`) now frees unreachable strings and arrays at that
  safepoint. Roots are precise and easy to find (all values are in `slots` at every
  safepoint, and NaN-boxing tags pointers), and the engine is single-threaded.
  Functions and their JIT code are not reclaimed. Functions are immortal anyway (there are no
  closures or `eval`), and a function is recompiled at most `max_deopts` times, so the code
  leaked by deopts is bounded by a constant multiple of the program size. Reclaiming it
  becomes necessary once functions can die. It is a cross-cutting change: `codeAt` is
  persistent, so a running activation would need non-persistent evidence that its code is
  live at every instruction fetch. The plan is a per-epoch invariant holding the live code,
  which the collector opens and never closes, so that the WP mask carries that evidence;
  this makes every specification mask-generic. `jit_enter` would count the activations of
  each piece of code, and the collector would unmap retired code that nobody is running.
* **Concurrency** (background compilation, concurrent GC): MachCSL already handles
  multi-core xv6, so the logic supports it. The engine would need the most changes.

### Suggested next targets, in order of value

1. ~~**Objects with hidden classes and inline caches.**~~ Done. Objects have immortal
   shapes (`shapesInv`), and property access goes through data-driven inline caches, so JIT
   code stays immutable. The JIT fast path (`Jit/PropRt.lean`) checks the cached shape and
   loads or stores the slot directly. On a miss it calls `rt_get_prop`/`rt_set_prop`, which
   updates the cache. The shape transitions on a store are proven in `Sep/PropSet.lean`.
2. ~~**Register allocation with deopt metadata.**~~ Done. The first five locals live in
   callee-saved registers (`s0`, `s8`–`s11`). The prologue loads them, and helper calls and
   the deopt exit spill them back to the frame (`spillCode`/`fillCode` in
   `Jit/Prologue.lean`), so the frame is still complete whenever anyone else can observe it.
   The operand stack is virtual as well: the top stack slots may stay *pending* in a register,
   a local or a constant (`jResP` in `Jit/Ops.lean`) and are flushed to the frame before
   merge points, helper calls and exits; each op's deopt stub materializes the slots that
   were pending at its start. This is proven end to end.
3. ~~**Type facts across loop back-edges.**~~ Done. A merge point may start with checks of
   assumed types `lf[pc]` of the first 16 locals (`check_facts` in `jit.c`), deoptimizing if
   they fail; the code after the checks (the loop head) knows those types. A backward jump
   whose type state implies the facts skips the checks and jumps straight to the head, so a
   loop no longer re-checks its locals' types on every iteration. `jit_compile` runs
   `compile_pass` twice: the first pass records the facts all jumps to each pc agree on
   (`note_jump`), and the second compiles with them (falling back to no facts if it fails).
   The facts are only hints: the proof (`checkFacts` in the model, `Jit/GNote.lean`,
   `Jit/JcLoop.lean`, `Jit/JcSpec.lean`) shows that *any* `lf` is safe, because the checks
   establish the facts at a head and a jump to the head is only emitted when its state
   implies them. This covers the class of bugs behind CVE-2019-8518.
4. **Bounds-check elimination.** Array accesses always emit a bounds check (`jit.c`,
   `gen_get_elem`). Eliminating it when an index is known to be in range (for example a loop
   counter compared against `length`) needs range facts on top of item 3 and an invariant
   that the array's length does not shrink in the meantime.
5. **Wider register allocation.** Only `NLREG = 5` locals are register-allocated, and pending
   stack slots (at most `NPOOL = 8`) are flushed at every merge point. Keeping pending state
   across merge points (with a join of the register maps) would remove most of the remaining
   frame traffic in loops.
6. **JIT-code reclamation** (see above), together with collectable functions (closures).
7. Optionally, an **eBPF verifier and JIT** in the same framework, as a second demonstrator
   of immediate practical relevance to the Linux kernel.

## Repository layout

| path | contents |
|---|---|
| `src/` | the engine (C) and its freestanding libc; see [`src/README.md`](src/README.md) |
| `tests/` | differential tests against Node, libc tests, robustness inputs, JIT-model differential test |
| `bench/` | benchmarks |
| `proofs/` | the Lean 4 proof; see [`proofs/README.md`](proofs/README.md) |

Quick start (cross-compiling on x86-64; see `src/README.md`):

```sh
sudo apt install gcc-riscv64-linux-gnu libc6-dev-riscv64-cross qemu-user
make && make test
qemu-riscv64 ./safejit bench/mandel.js
proofs/tools/setup.sh && (cd proofs && lake build)   # check the proof (long)
make ARCH=x86_64 test                                # unverified native x86-64 build
```

## Contributing

This project welcomes contributions and suggestions.  Most contributions require you to agree to a
Contributor License Agreement (CLA) declaring that you have the right to, and actually do, grant us
the rights to use your contribution. For details, visit [Contributor License Agreements](https://cla.opensource.microsoft.com).

When you submit a pull request, a CLA bot will automatically determine whether you need to provide
a CLA and decorate the PR appropriately (e.g., status check, comment). Simply follow the instructions
provided by the bot. You will only need to do this once across all repos using our CLA.

This project has adopted the [Microsoft Open Source Code of Conduct](https://opensource.microsoft.com/codeofconduct/).
For more information see the [Code of Conduct FAQ](https://opensource.microsoft.com/codeofconduct/faq/) or
contact [opencode@microsoft.com](mailto:opencode@microsoft.com) with any additional questions or comments.

## Trademarks

This project may contain trademarks or logos for projects, products, or services. Authorized use of Microsoft
trademarks or logos is subject to and must follow
[Microsoft's Trademark & Brand Guidelines](https://www.microsoft.com/legal/intellectualproperty/trademarks/usage/general).
Use of Microsoft trademarks or logos in modified versions of this project must not cause confusion or imply Microsoft sponsorship.
Any use of third-party trademarks or logos are subject to those third-party's policies.
