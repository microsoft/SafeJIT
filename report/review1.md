# Technical report review

The report clearly separates the two obligations of the JIT proof: the model
emits safe code, and the binary emits the model's code. The most important
revision is to make the same distinction between what the top-level theorem
states and what the internal invariants establish.

1. **State the scope of `NotStuck`.** In `sections/intro.tex:119-125`, the
   report says progress rules out memory corruption, attacker-controlled
   execution, and syscall misuse. A write to the wrong object on a writable
   page, or a well-formed `write` of the wrong data, need not get stuck.
   Attribute stronger claims to the particular invariants that establish them.
   Qualify "never crash" in `main.tex:42` with "in the modeled process."

2. **Distinguish the two ELF guarantees.** `main.tex:42-45` and
   `sections/x86.tex:9-12` present both results as theorems about the shipped
   binaries. RISC-V has `memory_safe_elf` over raw file bytes. On x86,
   `memory_safe_final` proves `BinarySafe` for `Image.entry` and
   `Image.segments`, which `elf2lean_x86.py` extracts. Make that extraction
   step explicit so readers know where the machine-checked link ends.

3. **Narrow the non-vacuity claim.** In `sections/theorem.tex:89-96`,
   `initRegs_nonempty` witnesses a register file, not a complete `Init` state
   with loaded segments, a valid stack, and admissible arguments. For example,
   `Init` excludes arguments containing NUL. Say "for every state after a
   successful modeled exec"; to claim non-vacuity of the full initial-state
   predicate, cite a witness for `Init` on the actual image.

4. **Distinguish shared address checks from model coverage.** In
   `sections/findings.tex:42-48` and `sections/x86.tex:41-43`, the libc checks
   are shared, but x86's `Sys.userTop` is `2^47 - pageSize`. Its `mmap`
   contract and initial-stack predicate already impose that ceiling. Unlike
   the RISC-V proof, the x86 proof does not have to handle a successful
   high-address allocation or a high initial stack.

5. **Correct the NaN-boxing explanation.** In `sections/engine.tex:94-101`
   and `sections/x86.tex:75-78`, the default x86 `0xFFF8...` NaN is below
   the `0xFFF9...` integer-tag threshold. The x86 JIT's `canon_nan` therefore
   leaves it alone, and it is safely classified as a double. The integer check
   excludes tag collisions; it does not normalize every NaN. The C helper
   `mk_double` separately tests `d != d`.

6. **Parameterize the code-retention bound.** `sections/engine.tex:296-298`
   and `sections/discussion.tex:61-64` assume each function is compiled at most
   eight times. Eight is the default deopt limit: `handle_deopt` compares
   against `opt.max_deopts`, and the report's own tests use 1,000. State the
   bound in terms of the configured limit.

7. **Correct the Node.js comparison.** In `sections/eval.tex:54-59`,
   subtracting the stated 0.090 s startup gives a `mandel` speedup of
   `0.039 / (0.119 - 0.090) = 1.34x`, not 3-4x. For `loop` the same
   calculation gives `0.148 / (0.141 - 0.090) = 2.90x`. Report the ratios
   separately. For runs this short, use the measured end-to-end times or
   measure the kernels in-process rather than inferring tier performance by
   subtracting an approximate startup cost.

## Reference check

All 35 bibliography entries are cited. There are no missing or duplicate
citation keys, unresolved internal references, or duplicate labels. All 21
DOIs resolve to the intended works. The main issues are what the prose
attributes to those works:

1. **WebAssembly speculation (`sections/related.tex:64-70`).** Static typing
   does not mean there is "nothing to speculate on." V8 documents
   [speculative indirect-call inlining and deoptimization in shipping Wasm](https://v8.dev/blog/wasm-speculative-optimizations).
   Limit the claim to the verified systems in the table: their cited results
   do not verify speculative execution with deoptimization.

2. **CoreJIT's verification boundary (`sections/related.tex:41-49`).** The
   [FM-JIT paper](https://arxiv.org/abs/2212.03129) reasons about transitions
   between interpreted and generated code, including CompCert x86 assembly
   semantics. What it trusts is the step from assembly syntax to installed
   machine bytes, along with implementations of runtime primitives. Contrast
   those boundaries rather than implying the interpreter and generated-code
   interactions are absent from the theorem.

3. **ISA model provenance (`main.tex:42-45`, `refs.bib:sail-x86`).** The
   [RISC-V reference model](https://github.com/riscv/sail-riscv) and the
   [independent x86 model](https://github.com/shina-lab/sail-x86/tree/1829cb6ecc5f924b0fd920582953a2402357a12a)
   do not have the same official status. The latter is based on Intel's
   manual and hardware behavior; it is not presented as an Intel or AMD
   publication. Drop the collective "official." The x86 entry has no title
   or year: cite Rui Ueyama, *sail-x86*, 2026, and the linked revision pinned
   by `proofs/tools/regen_model_x86.sh`.

4. **Browser statistics and mitigations (`sections/intro.tex:13-25`).** The
   [V8 post](https://v8.dev/blog/sandbox) supports the 60% figure, the
   historical "roughly half," and the quotation, but gives the compute-heavy
   slowdown as 1.5-10x **or more**, not as an upper bound. Microsoft's
   [45% figure](https://microsoftedge.github.io/edgevr/posts/Super-Duper-Secure-Mode/)
   concerns V8 CVEs **after 2019**, as assessed in August 2021. Use the
   [Edge product documentation](https://support.microsoft.com/en-us/edge/enhance-your-security-on-the-web-with-microsoft-edge)
   for the shipped feature: Balanced mode does not turn off JIT for every site.
   The [Apple guide](https://support.apple.com/guide/personal-safety/harden-your-devices-with-lockdown-mode-ipsd5baf79d0/web)
   likewise notes site exceptions; its title is *Harden your devices with Lockdown Mode*.
   The [2023 Google report](https://storage.googleapis.com/gweb-uniblog-publish-prod/documents/Year_in_Review_of_ZeroDays.pdf)
   supports 97 overall, 19 browser zero-days, and nine JavaScript-engine
   zero-days. The [2021 review](https://projectzero.google/2022/04/the-more-you-know-more-you-know-you.html)
   supports the count of six V8 bugs and the missing-deoptimization description
   for CVE-2021-30632. It is not a source for the separate WebKit example
   CVE-2019-8518: cite that example directly and distinguish hoisting the
   array access ahead of its check from hoisting the check itself.

5. **Effort comparisons (`sections/agents.tex:143-145`).** Pin
   [xv6iris v3](https://arxiv.org/abs/2609.04043v3) for 11 bugs and 102 days;
   [v1](https://arxiv.org/abs/2609.04043v1) reports nine and 77. The
   [seL4 authors' breakdown](https://backend.sel4.systems/Research/pdfs/seL4-formal-verification-operating-system-kernel.pdf)
   assigns about 11 of the 20 person-years to the seL4-specific proof and
   about nine to frameworks and tools. Keep the scope and units explicit:
   person-years of effort are not elapsed calendar time.

For bibliography cleanup, use a journal entry for
[sourir](https://doi.org/10.1145/3158137) (PACMPL volume 2, POPL issue),
add the available DOIs for [Fuzzilli](https://doi.org/10.14722/ndss.2023.24290)
and [VeriWasm](https://doi.org/10.14722/ndss.2021.24078), and add the
[USENIX record](https://www.usenix.org/conference/usenixsecurity22/presentation/bosamiya)
and pages 1975-1992 for vWasm.

## Literature search: missing related work

The two most important additions to the comparison table are **Jitawa** and
**Icarus**. They challenge different parts of the "two complementary halves"
framing in `sections/intro.tex:29-39`. Neither appears to establish SafeJIT's
particular combination of whole-engine machine-code safety, feedback-directed
type speculation, deoptimization, and OSR.

| Work to add | What it establishes | Consequence for the report |
|---|---|---|
| Myreen and Davis, [*A Verified Runtime for a Verified Theorem Prover*](https://doi.org/10.1007/978-3-642-22863-6_20) (ITP 2011) | Jitawa is a Lisp runtime whose parser, printer, copying GC, and JIT compiler were verified in HOL4 down to concrete x86-64 code. Its machine-code correctness theorem has initial-memory and source-execution premises. | This is not the already-cited POPL 2010 bytecode JIT. It is a direct precedent for a **dynamic-language runtime and its JIT together** at machine-code level. Contrast its compile-before-execution design with SafeJIT's feedback, deopt, and OSR, and distinguish the theorem premises. |
| Smith et al., [*Icarus: Trustworthy Just-In-Time Compilers with Symbolic Meta-Execution*](https://doi.org/10.1145/3694715.3695949) (SOSP 2024) | Icarus checks safety properties of the possible inline-cache stubs emitted by modeled generators. Its evaluation reimplements parts of SpiderMonkey's CacheIR pipeline, models macro-assembler operations, and integrates generated C++ back into Firefox. | A real JavaScript engine's **type-specialized fast paths and guards** have been verified. Compare the unit of verification: selected stub generators and modeled operations versus SafeJIT's engine image, emitted instruction bytes, and transitions between tiers. An IC miss is not the same as whole-frame deoptimization. |
| Sewell et al., [*Cakes That Bake Cakes: Dynamic Computation in CakeML*](https://doi.org/10.1145/3591266) (PLDI 2023) | Verified `Eval` compiles and installs code at runtime. New and existing code can exchange higher-order values and call each other recursively. Even the [already-cited 2014 CakeML paper](https://cakeml.org/popl14.pdf) verifies an interactive x86-64 REPL. | Change the CakeML row from "no (AOT)" to "no feedback-directed speculation." Runtime compilation is not the distinction. |

Four shorter additions would sharpen individual comparisons without enlarging
the table:

- **Trace speculation:** Guo and Palsberg, [*The Essence of Compiling with Traces*](https://doi.org/10.1145/1926385.1926450)
  (POPL 2011), formalize hot-path recording, trace optimization, and side exits,
  with a bisimulation criterion. This predates sourir. At `sections/related.tex:37-40`,
  credit sourir specifically for its treatment of explicit assumptions and
  deoptimization across program versions, not the first formal account of
  speculative optimization in general.
- **OSR correctness:** D'Elia and Demetrescu, [*On-Stack Replacement, Distilled*](https://doi.org/10.1145/3192366.3192396)
  (PLDI 2018), give a correctness argument and an LLVM implementation for
  reconstructing state across related program versions. This makes the
  difference in guarantees concrete: preserving a program's live values
  across a transition is stronger than establishing that the destination
  frame is safe to resume, but it is not a whole-engine binary theorem.
- **Production JIT validation:** Kwon et al., [*Translation Validation for JIT Compiler in the V8 JavaScript Engine*](https://doi.org/10.1145/3597503.3639189)
  (ICSE 2024), use SMT to check individual TurboFan IR transformations.
  Mention TurboTV alongside VeRA or the testing paragraph: a check of one
  translation is neither differential testing nor a proof about all emitted
  programs.
- **Reasoning about generated code as memory:** Cai, Shao, and Vaynberg,
  [*Certified Self-Modifying Code*](https://doi.org/10.1145/1250734.1250743)
  (PLDI 2007), give a Coq-checked framework for local reasoning about code
  stored and generated in writable memory. Cite it in the machine-code
  paragraph; the distinction here is SafeJIT's use of those ideas with
  concrete engine code, page permissions, and the RISC-V cache-flush contract.

**Suggested positioning:** "Prior work verifies dynamic-language JIT runtimes
down to machine code (Jitawa), speculative JavaScript stub generators
(Icarus), and semantic preservation across speculative tiers (CoreJIT).
SafeJIT brings these concerns together in a whole-engine machine-code safety
proof that includes feedback-directed specialization, deoptimization, and
on-stack replacement." This is stronger than a broad priority claim because
the reader can see exactly what each comparison leaves open. This was a
targeted literature search, not an exhaustive demonstration of priority.
