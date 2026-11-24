# Review of Technical Report (`report/`)

## Summary

The technical report is exceptionally clear, well-structured, and compelling. Particularly strong aspects include:
- The central conceptual framing that binary-level verification removes the AOT toolchain from the TCB *without* removing compiler verification when the binary itself contains a JIT (`sections/intro.tex`, `sections/discussion.tex`).
- The clean separation of the two-layer JIT proof (`Jit.compile` model safety + binary refinement) and executable differential testing of the model (`sections/jit.tex`, `sections/eval.tex`).
- Transparent accounting of what `BinarySafe` does and does not guarantee (safety vs. functional correctness, liveness, memory reclamation, and side channels), as well as how optimistic TCB assumptions initially hid two real bugs (`sections/theorem.tex`, `sections/findings.tex`).

Cross-checking the paper against the C sources (`src/`), Lean proofs (`proofs/`), and bibliography (`report/refs.bib`) surfaced several concrete technical/numerical discrepancies and minor presentation issues, listed below.

---

## Major / Technical & Numerical Issues

### 1. x86-64 default NaN (`0xFFF8...`) vs. `canon_nan` (`v >= 0xFFF9 << 48`)
- **Where:**
  - `report/sections/engine.tex` (Table 1, line 82; §3.2, lines 89–96; §3.7, lines 318–319)
  - `report/sections/x86.tex` (§7.2, lines 78–80)
  - (Also in a code comment at `src/x86_64/jit.c:20–21`.)
- **Issue:**
  Three places in the paper claim that x86-64's default quiet NaN ("real indefinite", `0xFFF8000000000000`) is not a valid NaN-box or is rewritten to `0x7FF8000000000000` by the integer canonicalization check `v >= 0xFFF9 << 48`:
  - `engine.tex:90–95`: *"Every double result is therefore canonicalized by an integer test: bits at or above `0xFFF9 << 48` become the canonical NaN. ... and on x86-64 the default NaN is `0xFFF8...`, which the check also handles."*
  - `engine.tex:318–319`: *"The default NaN is `0xFFF8...`, so canonicalization after every FP operation is required, not just defensive."*
  - `x86.tex:78–80`: *"The default NaN on x86 is `0xFFF8...`, which is not a canonical NaN-box, so the JIT canonicalizes after every floating-point operation."*
  - `engine.tex:82` (Table 1): *"`< 0xFFF9` | double (NaNs canonicalized to `0x7FF8...`)"*
- **Actual behavior in the code:**
  Because `TAG_INT = 0xFFF9` (`INT_BOX = 0xFFF9000000000000`), `0xFFF8000000000000 < 0xFFF9000000000000` (unsigned). Thus:
  1. In both JITs (`src/x86_64/jit.c:357–362` using `CC_B`, and `src/jit.c:502–507` using `BLTU`), `canon_nan` leaves `0xFFF8000000000000` **unchanged**—it does *not* rewrite it to `0x7FF8000000000000`. (Only C's `mk_double` in `src/js.h:55` rewrites `0xFFF8...` to `0x7FF8...`, because it tests `d != d || v >= INT_BOX`.)
  2. `0xFFF8000000000000` is *already* a valid NaN-boxed double (`tag = 0xFFF8 < 0xFFF9`), because tag values were chosen starting at `0xFFF9` specifically above `0xFFF8`.
  3. What `canon_nan` actually guards against is:
     - **On real x86-64 hardware:** SSE2 arithmetic propagates NaN payloads from input operands (and quiets signaling NaNs by setting bit 51), so negative NaNs with non-zero bits in positions 48–50 (`0xFFF9...` through `0xFFFF...`) could otherwise collide with non-double tags (whereas RISC-V arithmetic instructions always produce the canonical `0x7FF8000000000000`, except sign-bit manipulation like `fsgnjn.d`).
     - **In the proof:** Floating-point operations are opaque functions returning arbitrary 64-bit values, so the integer test `v >= 0xFFF9 << 48` alone establishes `IsNum` (`tag < 0xFFF9`) without trusting FP semantics on either ISA.
- **Suggested fix:**
  Clarify in Table 1 that any pattern with top 16 bits `< 0xFFF9` is a valid double (and only patterns `>= 0xFFF9 << 48` collide with tags and are rewritten to `0x7FF8...` in the JIT), and update `engine.tex` (§3.2, §3.7) and `x86.tex` (§7.2) to attribute `canon_nan` on x86-64 to NaN payload propagation (`0xFFF9..0xFFFF`) and opaque FP externs rather than `0xFFF8000000000000`.

### 2. Table 5 line-count breakdown and description of "57k generated" lines
- **Where:** `report/sections/eval.tex` (§9.3, lines 80–117, Table 5)
- **Issues:**
  1. **Double-counted sub-rows in `Lean, RISC-V`:**
     `SafeJIT/Sep/` is `103,540` lines total, which *already includes* `compiler` (`38,457`), `interpreter` (`7,870`), and `GC` (`4,145`). In Table 5, `compiler`, `interpreter`, and `GC` are listed as peer rows below `Sep` and `Jit` without indentation or parentheses (unlike `RISC-V jit.c (1,376)` on the left, which uses parentheses to signal inclusion in `engine (src) 3,868`), while `Image.lean` (`52,230` lines) and other top-level files are omitted from the breakdown. By coincidence, `103,540 + 51,095 + 38,457 + 7,870 + 7,748 + 4,145 = 212,855`, which looks close to `total 220,821` and will mislead readers trying to sum the column.
     *(Actual directory sum for `220,821`: `Sep` 103,540 + `Jit` 51,095 + `Image.lean` 52,230 + `Proc` 7,748 + `ElfFile.lean` 2,829 + `Prog` 991 + `MachCSL` 957 + `Symbols.lean` 724 + `Holds*.lean` 279 + `ElfCheck.lean` 263 + `ImageFacts.lean` 165 = `220,821`; or currently `220,913` including `model/Sail.lean` 92.)*
  2. **Misdescription of the 57,488 generated lines:**
     Line 81–82 states: *"The RISC-V proof is about 221k lines of Lean, of which 57k are generated: the Sail model and the bridge lemmas produced by scripts."*
     In fact, the generated Sail RISC-V model (`proofs/model/Lean_RV64D/`) is gitignored and **not** part of the `220,821` lines, and the RISC-V bridge lemmas (`RV/Proc/Bridge*.lean`) are ~2k lines. Instead, the `57,488` generated lines in `SafeJIT/` are the ELF/symbol dumps and generated ISA inductive:
     - `SafeJIT/RV/Image.lean`: 52,230 lines
     - `SafeJIT/RV/ElfFile.lean`: 2,829 lines
     - `SafeJIT/RV/Proc/ISA.lean`: ~1,705 lines
     - `SafeJIT/RV/Symbols.lean`: 724 lines
  3. **Generated code on x86-64 and the 63:1 ratio:**
     `(484,636 - 57,488) / 6,476 = 66.0`, whereas excluding x86-64's generated `Image.lean`/`Symbols.lean`/script-generated bridges (~23k lines) gives ~`62.5:1` (`63:1`). Adding a `(generated)` line under the x86-64 half of Table 5 (analogous to RISC-V) will make the `63:1` calculation transparent.

### 3. Node.js benchmark comparison arithmetic
- **Where:** `report/sections/eval.tex` (§9.1, lines 48–53, Table 4)
- **Issue:**
  Lines 48–51 state: *"Node's times include about 0.09 s of startup. Subtracting it, V8's optimizing tiers are 3–4$\times$ faster than SafeJIT's x86-64 JIT on `loop` and `mandel` and roughly on par on `fib` and `sieve`."*
  Using the numbers in Table 4 and subtracting `0.09 s`:
  - `loop`: Node `0.141 - 0.09 = 0.051 s` vs. SafeJIT `0.148 s` $\rightarrow$ **2.9$\times$** faster (close to 3$\times$).
  - `mandel`: Node `0.119 - 0.09 = 0.029 s` vs. SafeJIT `0.039 s` $\rightarrow$ **1.3$\times$** faster (not 3–4$\times$).
  - `fib`: Node `0.117 - 0.09 = 0.027 s` vs. SafeJIT `0.014 s` $\rightarrow$ SafeJIT is **~1.9$\times$ faster** than Node minus 0.09 s.
  - `sieve`: Node `0.149 - 0.09 = 0.059 s` vs. SafeJIT `0.057 s` $\rightarrow$ on par (~1.0$\times$).
  *(Note: if Node's actual startup + prelude overhead on that host was ~0.108–0.110 s rather than 0.09 s, then `mandel` is ~0.010 s [~3.9$\times$] and `fib` is ~0.008 s; either adjust the startup figure if 0.09 s was an underestimate, or adjust the prose ratios to match `0.09 s`.)*

### 4. x86-64 TCB differences vs. RISC-V (`2^47` checks and `ElfSafe`)
- **Where:**
  - `report/sections/findings.tex` (§8, lines 41–42)
  - `report/sections/x86.tex` (§7, lines 12–15, §7.1)
  - `report/sections/intro.tex` (lines 46–52)
- **Issues:**
  1. **`2^47` checks in the x86-64 proof (`findings.tex:41–42`):**
     `findings.tex` says: *"The checks are in the shared libc, so the x86-64 build has them too, and its proof uses them in the same way."*
     However, in `proofs/SafeJIT/X86/Syscall.lean` (`def userTop : Nat := 2 ^ 47 - pageSize`) and `proofs/SafeJIT/X86/Init.lean` (`hi.toNat ≤ Sys.userTop`, `Sane σ.mem`), the x86-64 trusted model *already* restricts `mmap` and the initial stack to `< 2^47 - 4096` (modeling 4-level paging / Linux's default 47-bit map window), unlike RISC-V's `taskTop = 2^56`. Thus the x86-64 proof steps through the libc checks, but does not rely on them to reject high kernel addresses `[2^47, 2^56)`.
  2. **ELF loader cross-check (`ElfSafe` vs. `BinarySafe`):**
     On RISC-V, `RV/ElfCheck.lean` proves `memory_safe_elf : ElfSafe` over raw ELF bytes, removing `proofs/tools/elf2lean.py` from the TCB. On x86-64, there is no `ElfCheck.lean` / `ElfSafe`; `memory_safe_final : BinarySafe` is stated over `Image.entry` and `Image.segments` generated by `proofs/tools/elf2lean_x86.py`. Mentioning this explicitly in `sections/x86.tex` keeps the x86-64 TCB comparison airtight.
  3. **`munmap` precondition difference:**
     `SafeJIT/Proc/Syscall.lean` allows `munmap` on unmapped page-aligned ranges (matching Linux), whereas `SafeJIT/X86/Syscall.lean` requires `μ.mapped (a 0) (a 1).toNat` for both `mprotect` and `munmap` (stronger obligation on the program, so strictly stronger safety on x86-64, worth a brief note only if comparing syscall contracts).

### 5. "Official" / "Authoritative" characterization of `sail-x86`
- **Where:** `report/main.tex` (abstract, line 59), `report/sections/intro.tex` (lines 63, 91)
- **Issue:**
  The abstract and introduction state that both binaries are verified on *"the official Sail ISA models"* / *"authoritative ISA models"*. While `sail-riscv` is RISC-V International's official golden model, `sail-x86` (`github.com/shina-lab/sail-x86`, by Rui Ueyama) is an independent third-party Sail specification, not an official Intel/AMD model (`sections/background.tex:32–34` already makes this distinction accurately).
- **Suggested fix:**
  Say *"Sail ISA models (including the official RISC-V model)"* in the abstract and §1.

---

## Bibliography & LaTeX Issues

1. **Incomplete BibTeX entries in `report/refs.bib`:**
   - `@misc{sail-x86}` (lines 253–256) has only `author` and `howpublished`—it is missing `title` and `year`. `ACM-Reference-Format.bst` emits BibTeX warnings (`empty title`, `empty year`) and renders a malformed reference entry.
   - `@misc{iris-lean}` (lines 222–226) is missing `year`.
2. **Unicode characters in LaTeX (`main.tex`, `macros.tex`, `sections/*.tex`):**
   - `sections/proof.tex` (lines 146, 288), `sections/jit.tex` (lines 145, 148, 149), and `sections/related.tex` (line 37) use raw UTF-8 `ö` (`Löb`) and `ü` (`Flückiger`), while `sections/background.tex` (line 53) and `refs.bib` use `\"o` / `\"u`. This works under modern LaTeX's default UTF-8 `inputenc` with T1 font encoding, but standardizing on either UTF-8 or `\"o`/`\"u` avoids encoding surprises.
   - In `macros.tex`, `lstdefinestyle{lean}` maps `{σ₀}{{$\sigma_0$}}2` as a two-character literate sequence (`intro.tex:48–49`, `theorem.tex:67–68`), without standalone `{σ}` or `{₀}` entries in `literate` (whereas `\newunicodechar` defines `σ` and `₀` globally). Double-check in the compiled PDF that `σ₀` inside `lstlisting` renders cleanly as $\sigma_0$ under `pdflatex`.

---

## Minor Accuracy, Clarity & Style Points

1. **Syscall count in TCB (`sections/theorem.tex`, §4.3, lines 110–115):**
   The text says *"eleven system calls: `read`, `write`, `openat`, `close`, `lseek`, `mmap` (anonymous only), `mprotect`, `munmap`, `clock_gettime`, `riscv_flush_icache` and `exit_group`. Every call except `exit_group` may fail..."*
   In `SafeJIT/Proc/Syscall.lean:51–62,92`, there are **twelve** syscall numbers: `nr_exit` (93) is also accepted alongside `nr_exit_group` (94) and likewise exits without failing (eleven on x86-64, which omits `riscv_flush_icache`).

2. **CVE-2019-8518 in §1 vs. §11.3 (`sections/intro.tex:84` vs. `sections/discussion.tex:95`):**
   `intro.tex:83–85` lists SafeJIT's implemented features and immediately says *"CVE-2021-30632 (a missing deopt after a map change) and CVE-2019-8518 (a bounds check hoisted incorrectly) are bugs in exactly these mechanisms"*, whereas `discussion.tex:91–95` notes that SafeJIT always checks array bounds and lists bounds-check elimination (citing CVE-2019-8518) as **future work**. Consider citing a type-guard / deopt / inline-cache CVE in §1 (or rephrasing slightly so §1 does not imply SafeJIT already performs bounds-check elimination), and adding a citation for CVE-2019-8518 if kept.

3. **"Compiled at most eight times" (`sections/engine.tex:125,294`, `sections/discussion.tex:66`):**
   Since `--max-deopts=N` is a command-line option (`opt.max_deopts`, tested at `1000` in `eval.tex:68`), qualify *"each function is compiled at most eight times"* with *"by default"*.

4. **Table 7 column sums (`sections/agents.tex`, Table 7, lines 97–115):**
   In Table 7 (`RISC-V`, `x86-64`, `all`), `56 + 69 = 125` vs. `all = 182` prompts, `2 + 22 = 24` vs. `33` sub-agents, `33.6k + 41.5k = 75.1k` vs. `79.5k` requests, and `91h + 94h = 185h` vs. `196h`. Add a brief note in the caption that `all` also includes the initial engine, adversarial review, and tooling sessions so readers do not read the row totals as arithmetic mistakes. Also check `1,418` non-merge commits (`agents.tex:8`) against current `git log --no-merges` (`1,412` on `HEAD`).

5. **Preempting "trivial JIT" skepticism (`sections/theorem.tex`, §4.2):**
   A common PL/security reviewer question for pure safety theorems of JITs is: *"Could `jit_compile` always fail (`return NULL`) or emit an unconditional deopt and still satisfy `BinarySafe`?"* Adding two sentences in §4.2 noting that (a) `jit_compile_spec` proves exact refinement against the executable `Jit.compile` model and (b) differential tests + 2–25$\times$ benchmark speedups (§9) confirm non-trivial native execution will preempt this objection early.

6. **Explicit mention of W$\oplus$X (`sections/jit.tex`, §6.2):**
   In §6.2 ("Installing code"), naming the RW $\to$ RX transition explicitly as **W$\oplus$X** (write-xor-execute, with no transition back to writable and no code patching) nicely highlights *why* `instrAt` / `codeAt` can be persistent (`□`) in Iris without self-modifying-code reasoning.

7. **Repository paths (`sections/intro.tex:127`):**
   *"Paths in this paper refer to that repository."* C paths are relative to the repo root (`src/jit.c`), whereas Lean paths omit `proofs/SafeJIT/` (e.g., `RV/Proc/Lang.lean`, `RV/Sep/Safe.lean`, `Holds.lean`). Clarify that Lean module paths are relative to `proofs/SafeJIT/` (RISC-V in `RV/`, x86-64 in `X86/`).

8. **Consistent typography & spelling:**
   - Thousands separators: `sections/proof.tex` (`38,457`, `30001`, `20000`), `sections/jit.tex` (`51,095`, `101,323`), and `sections/x86.tex` (`1,063`) use plain commas or no commas, whereas `main.tex`, `engine.tex`, `eval.tex`, and `agents.tex` use `{,}` (`3{,}900`, `20{,}000`, `38{,}457`).
   - Spelling: `sections/engine.tex:62` uses British `behaviour`, while the rest of the paper uses American English (`canonicalizes`, `optimizations`, `unmodeled`, `honest`).
