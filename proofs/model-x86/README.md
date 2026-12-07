# The Sail x86-64 model

`tools/regen_model_x86.sh` compiles our fork [gebner/sail-x86](https://github.com/gebner/sail-x86)
of [sail-x86](https://github.com/shina-lab/sail-x86) (pinned at 380d599) to Lean in `Lean_X86/` (not committed). Regeneration takes
about 9 minutes (15 with a cold SMT cache); `cd Lean_X86 && lake build` then takes about 1.5 minutes
(72 jobs). `SAIL_ONLY=check` stops after Sail's type check (about a minute).
sail-x86 is MIT-licensed; its license is reproduced in `LICENSE`.

Inputs:

* `sail-x86.patch`: changes to the model (below);
* `juicy_splice.sail`: the harness hooks for a single-threaded Linux process at
  CPL 3 with paging off. Memory accesses become the model's own
  `mem_read_event`/`mem_write_event` (`mem_interface.sail`), i.e. events of
  lean-sail's ArchSem interface, which the process language answers as for
  RISC-V. Hooks the engine never reaches fail an assertion;
* `X86Extras.lean`: the remaining pure externs (164 floating-point
  operations) as opaque constants, written by `tools/gen_x86_extras.py`;
* `HostFP.lean`: executable bodies for 33 of them (f64/f32 arithmetic,
  comparison and conversions, and the x87 `FLD`/`FSTP m64fp` and `FPREM`
  conversions), ported from the emulator harness. The generator inlines this file and
  writes `opaque f : T := HostFP.f`. An opaque constant's body is visible
  only to compiled code, not to the logic, so the proofs still know nothing
  about these functions; only the `x86sim` test harness runs them (see
  `../README-x86.md`).

`tools/fix_lean_x86.py` then repairs the Lean output.

## Trusted assumptions

* **CPU profile.** The processor is pinned to x86-64-v1 (SSE2, no extensions),
  which is what gcc's default `-march=x86-64` and the JIT (`src/x86_64/jit.c`)
  emit. The `has_*` CPUID feature flags in `regs.sail` are constants (all
  false, except the x87-pointer flags at their defaults), not registers, so
  feature checks in the decoder evaluate away. The v2, v3, v4 and all profiles
  are removed. CPUID therefore reports a v1 CPU, not the host. That is
  harmless because the engine never executes CPUID. The rest of the configuration (CR0, CR4, XCR0, MXCSR_MASK and
  the XSAVE layout) comes from `enable_features_v1()` in the initial state.
* **Floating point.** The FP externs (`__fpe_*` for SSE, `__fpx_*` for x87) are
  opaque: each is an unknown but fixed function of its operands and of MXCSR
  (resp. the x87 control word), returning the result and the exception flags
  it raises. The model ORs these flags into MXCSR's (resp. the status word's)
  sticky bits and faults on unmasked ones, so the proofs know neither results
  nor flags. The bridges assume all MXCSR exceptions masked (`Cfg.MXCSR_masks`),
  which holds because the engine never executes LDMXCSR, FXRSTOR or XRSTOR.
  `HostFP`'s bodies assume the default MXCSR and control word and report no
  flags; they are only run by `x86sim`.
* **Loops.** Sail `while` loops become Lean `for _ in Lean.Loop.mk`, i.e. core's
  `whileM`, which on the free monad `SailM` is unspecified (a finite tree has
  no fixed point for a diverging loop) and does not reduce. `FuelLoop.lean`
  (inlined into `X86Extras.lean`) gives `SailM` and `SailME` higher-priority
  `ForIn _ Lean.Loop Unit` instances that run at most 2^64 iterations, then fail
  with an assertion error. Loops finishing within that bound behave as intended,
  and both the kernel and `twalk` step through them.
* **Exception nesting.** `deliver_exception` takes fuel: nesting deeper than 64
  is an assertion failure (the C emulator would overflow its stack). This only
  matters in system mode.

## Changes to the model

The fork carries the model changes the Lean backend needs (see the bugs below):
`deliver_exception` with fuel, `step`'s try/catch blocks and some loops moved
into functions of their own, `packed_elem_op` split, `lean:` bindings in
`prelude.sail`, and no Lean keywords as identifiers. `sail-x86.patch` adds the
SafeJIT-specific ones:

| File | Change | Reason |
|---|---|---|
| `regs.sail` | CPU feature flags become v1 constants | see above |
| `simd_fp_exceptions.sail` | `simd_fp_end` sets MXCSR to `mxcsr \| f` directly when no raised exception is unmasked (same result, also for `f` = 0) | otherwise every instruction's proof splits on the unknown flags `f` |
| `mem_interface.sail` | match `sail_mem_write`'s result as `Ok(_)` instead of `Ok()` | lean-sail types it `Result (Option Bool) abort`, Sail's `read_write_v2` `result(unit, abort)` |

## Upstream bugs

Found with Sail 0.20.2's Lean backend; the model is now built with Sail master
(e9e7eb31, see `tools/setup.sh`), and the `fix_lean_x86.py` workarounds below are
still applied where noted:

1. An internal check fails while rewriting a `var` updated under an `if` in a
   function with early returns.
2. A `return` inside a try/catch handler is emitted where Lean cannot lift it
   ("cannot lift nested action").
3. In a function with early returns (`SailME`), try/catch is emitted as
   `sailTryCatch` instead of `sailTryCatchE` (type mismatch).
4. `field := ← if …` in a record update did not parse (fixed in Sail master).
5. `implicit('n)` used only as a value gives a binder `{n : _}` whose type
   cannot be inferred (`fix_lean_x86.py`: `Nat`).
6. Lean keywords used as Sail identifiers (`prefix`, `open`) are not escaped.
7. A dependent size computed monadically, e.g. `v(get_address_size(pfx), RCX)`,
   cannot be inferred.
8. Line breaking puts structure-instance fields left of the first field, which
   is a layout error (`fix_lean_x86.py`); `--lean-line-width` has no effect.
9. The root module imported only the modules register initialisation needs, not
   `FetchExecute` (fixed in Sail master).
10. The root's `def main` needed a `PaToNat` instance (obsolete with ArchSem).
11. The output modules are miscounted ("List.combine") when the splice file
    contributes no definition (`juicy_splice.sail` keeps an unused one).
12. Since 0.20.3, every module sets `backward.do.legacy`, whose `while`
    expansion ignores the fuel-bounded loop instance, and the import file
    (`X86Extras.lean`, which provides that instance) is imported only where
    one of its definitions is used (`regen_model_x86.sh` fixes both).

Lean (found with 4.32):

1. *(Fixed in Lean 4.36: the inlined loops elaborate again; the moved loops
   are harmless and kept.)* The new `do` elaborator fails with "Failed to assign join point RHS" when a
   join point (an `if`, or `(← if …)`) is followed by a loop (`while`/`for` with
   tuple loop variables) inside an `if` branch or `try`. Moving the loop into
   its own Sail function avoids it. `set_option backward.do.legacy true` does
   not help: the legacy elaborator rejects the generated `← do` syntax.
2. Recursive Sail functions without a measure (`packed_elem_op` ↔
   `packed_horiz`, `deliver_exception`) fail the termination check; not a bug,
   but the model relies on the C emulator's unbounded recursion. A recursive call
   guarded by a Sail `if n > 0` with a `termination_measure` is accepted; one
   guarded by an `assert` is not.
