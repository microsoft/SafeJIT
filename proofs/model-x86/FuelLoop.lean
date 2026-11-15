-- Fuel-bounded `while` loops for the model's monads.  `tools/gen_x86_extras.py` inlines
-- this file into X86Extras.lean, which every generated module imports.
--
-- Sail's Lean backend emits `while` loops, which Lean expands to
-- `for _ in Lean.Loop.mk`, and so to core's `whileM`.  In the free monad `SailM`,
-- `whileM` is not even specified: no fixed point of its body exists (a tree cannot
-- represent divergence), so `whileM_eq_of_monadTail` does not apply, and `whileM.impl`
-- (a `partial def`) blocks reduction in the kernel and in `whnf`.  These instances,
-- preferred over core's, run at most `fuel` iterations and then fail with an assertion
-- error, which no proof can get past.  A loop that finishes within `fuel` iterations
-- behaves as intended; `fuel` (2^64) exceeds every iteration count a proof can meet
-- (`rep` counts RCX ≤ 2^64 - 1 down; the prefix scan fetches a byte per iteration).

namespace LeanX86.Loop

open Sail.ArchSem (FreeM)
open Sail.ConcurrencyInterfaceV1

/-- The compiled `fuelLoop` (the code generator does not support `Nat.rec`). -/
def fuelLoopImpl {m : Type → Type} [Monad m] {β : Type} (exhausted : m β)
    (f : Unit → β → m (ForInStep β)) : Nat → β → m β
  | 0, _ => exhausted
  | n+1, b => do
    match ← f () b with
    | .done b => pure b
    | .yield b => fuelLoopImpl exhausted f n b

/-- Defined with `Nat.rec` directly rather than by structural recursion: the kernel
unfolds `fuelLoop e f (n+1) b` in one step to a term mentioning `fuelLoop e f n`
(up to delta), whereas unfolding the `brecOn` encoding on a literal fuel of `2^64`
makes it recurse deeply when comparing iterations. -/
@[implemented_by fuelLoopImpl]
def fuelLoop {m : Type → Type} [Monad m] {β : Type} (exhausted : m β)
    (f : Unit → β → m (ForInStep β)) (n : Nat) : β → m β :=
  Nat.rec (motive := fun _ => β → m β) (fun _ => exhausted)
    (fun _ ih b => do
      match ← f () b with
      | .done b => pure b
      | .yield b => ih b) n

def fuel : Nat := 2 ^ 64

def exhausted {RT : Register → Type} {c ue β} : PreSailM RT c ue β :=
  FreeM.impure (.error (.Assertion "loop fuel exhausted")) Empty.elim

instance (priority := high) {RT : Register → Type} {c ue} :
    ForIn (PreSailM RT c ue) Lean.Loop Unit where
  forIn _ init f := fuelLoop exhausted f fuel init

instance (priority := high) {RT : Register → Type} {c ue ε} :
    ForIn (ExceptT ε (PreSailM RT c ue)) Lean.Loop Unit where
  forIn _ init f := fuelLoop (ExceptT.lift exhausted) f fuel init

end LeanX86.Loop
