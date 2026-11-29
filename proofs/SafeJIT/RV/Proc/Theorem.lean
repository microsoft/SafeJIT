/-
THE TOP-LEVEL THEOREM, stated (not yet proved).

`Safe entry segs`: for every argument list and every file system, every
configuration reachable from an initial state of the program is not stuck:
the process has exited via `exit_group`, or can take another step.  By the
design of `Proc.Lang`, that rules out every crash: a trap out of User mode
(segfault, illegal instruction, misaligned access, breakpoint, ...), a
failed Sail model assertion, an access to unmapped or protected memory --
including executing JIT code that was not made executable -- and any
syscall outside the trusted contract.

The goal of the project is `Safe (Elf.entry file) (Elf.segments file)`, together with
`Elf.Wf file`, where `file` is the raw bytes of `safejit` (`Image.ElfSafe`; see
`Proc/Elf.lean` for the ELF semantics and `ElfFile.lean` for the dump).
-/
import SafeJIT.RV.Proc.Init

namespace SafeJIT.Proc

open Iris.ProgramLogic

/-- One step of the process, ignoring (empty) observations and forks. -/
def Step (c c' : Expr × PState) : Prop := primStep c [] (c'.1, c'.2, [])

/-- Reachability by `Step`. -/
inductive Reach : Expr × PState → Expr × PState → Prop where
  | refl c : Reach c c
  | step {c c' c''} : Step c c' → Reach c' c'' → Reach c c''

def Safe (entry : Addr) (segs : List Segment) : Prop :=
  ∀ argv fs σ₀, Init entry segs argv fs σ₀ →
    ∀ c, Reach (Loop, σ₀) c → PrimStep.NotStuck c

/-- `Safe`, for the argument lists satisfying `P`. -/
def SafeOn (P : List (List Byte) → Prop) (entry : Addr) (segs : List Segment) : Prop :=
  ∀ argv fs σ₀, P argv → Init entry segs argv fs σ₀ →
    ∀ c, Reach (Loop, σ₀) c → PrimStep.NotStuck c

/-- `OutputOn P ok entry segs`: for the argument lists satisfying `P` and every file
system, the standard output written so far satisfies `ok` in every reachable
configuration.  For `ok` closed under prefixes, this says exactly that every
output the process produces is allowed by `ok`. -/
def OutputOn (P : List (List Byte) → Prop) (ok : List Byte → Prop) (entry : Addr)
    (segs : List Segment) : Prop :=
  ∀ argv fs σ₀, P argv → Init entry segs argv fs σ₀ →
    ∀ c, Reach (Loop, σ₀) c → ok (stdoutOf c.2.os.out)

end SafeJIT.Proc
