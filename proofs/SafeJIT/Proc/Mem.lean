/-
The address space of a Linux user process: a partial map from virtual
addresses to bytes, each mapped byte carrying the protection of its page.

The process runs with `satp = Bare`, so the Sail model's physical address of
an access is its virtual address; protection is enforced by the process
language (`SafeJIT.Proc.Lang`), not by the model's PMP/PMA checks, which
the initial state configures to allow everything (`Proc.Init`).

The address space also models the instruction cache, which the Sail model
leaves to the memory model (`fence.i` is a silent barrier there).  Every byte
written since the last successful `riscv_flush_icache` is *dirty*: the
instruction cache may still hold its old contents, so fetching it has no step
(`Mem.fetchable`).  `fence.i` alone does not clear it: on SMP Linux the
process may migrate to a hart whose instruction cache was not fenced, so only
the syscall (returning 0) makes written code fetchable.
-/
import Sail.Sail

namespace SafeJIT.Proc

abbrev Addr := BitVec 64
abbrev Byte := BitVec 8

def pageSize : Nat := 4096

/-- Page protection (`PROT_READ | PROT_WRITE | PROT_EXEC`). -/
structure Perm where
  r : Bool
  w : Bool
  x : Bool
  deriving DecidableEq, Repr

/-- `prot` argument of `mmap`/`mprotect`. -/
def Perm.ofProt (p : BitVec 64) : Perm :=
  ⟨p.getLsbD 0, p.getLsbD 1, p.getLsbD 2⟩

structure Cell where
  perm : Perm
  val : Byte
  deriving DecidableEq, Repr

structure Mem where
  cells : Addr → Option Cell
  /-- The byte was written since the last successful `riscv_flush_icache`. -/
  dirty : Addr → Bool

instance : CoeFun Mem (fun _ => Addr → Option Cell) := ⟨Mem.cells⟩

namespace Mem

@[ext] theorem ext {μ μ' : Mem} (hc : ∀ x, μ x = μ' x) (hd : ∀ x, μ.dirty x = μ'.dirty x) :
    μ = μ' := by
  cases μ; cases μ'; simp only [mk.injEq]; exact ⟨funext hc, funext hd⟩

/-- Every byte of `[a, a+n)` is mapped with a protection satisfying `p`.
The footprint may not wrap around the address space. -/
def can (μ : Mem) (p : Perm → Bool) (a : Addr) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧
  ∀ i < n, ∃ c, μ (a + BitVec.ofNat 64 i) = some c ∧ p c.perm = true

def readable (μ : Mem) (a : Addr) (n : Nat) : Prop := μ.can Perm.r a n
def writable (μ : Mem) (a : Addr) (n : Nat) : Prop := μ.can Perm.w a n
def executable (μ : Mem) (a : Addr) (n : Nat) : Prop := μ.can Perm.x a n

/-- No byte of `[a, a+n)` was written since the last instruction-cache flush. -/
def clean (μ : Mem) (a : Addr) (n : Nat) : Prop := ∀ i < n, μ.dirty (a + BitVec.ofNat 64 i) = false

/-- `[a, a+n)` may be fetched: executable, and not stale in the instruction cache. -/
def fetchable (μ : Mem) (a : Addr) (n : Nat) : Prop := μ.executable a n ∧ μ.clean a n

/-- Every byte of `[a, a+n)` is unmapped. -/
def free (μ : Mem) (a : Addr) (n : Nat) : Prop :=
  a.toNat + n ≤ 2 ^ 64 ∧ ∀ i < n, μ (a + BitVec.ofNat 64 i) = none

/-- Every byte of `[a, a+n)` is mapped. -/
def mapped (μ : Mem) (a : Addr) (n : Nat) : Prop := μ.can (fun _ => true) a n

/-- The little-endian contents of `[a, a+n)`, if all of it is mapped. -/
def load (μ : Mem) (a : Addr) : (n : Nat) → Option (BitVec (8 * n))
  | 0 => some 0
  | n + 1 => do
      let c ← μ a
      let r ← load μ (a + 1) n
      pure ((r ++ c.val).cast (by omega))

/-- Whether `x` lies in `[a, a+n)` (modulo wrap-around; callers that care
also require `can`, which forbids wrapping). -/
def inRange (a : Addr) (n : Nat) (x : Addr) : Bool := (x - a).toNat < n

/-- Overwrite the values of `[a, a+n)`, keeping protections and marking them
dirty.  Unmapped bytes stay unmapped. -/
def store (μ : Mem) (a : Addr) (n : Nat) (w : BitVec (8 * n)) : Mem where
  cells x :=
    if inRange a n x then
      (μ x).map fun c => { c with val := w.extractLsb' (8 * (x - a).toNat) 8 }
    else μ x
  dirty x := inRange a n x || μ.dirty x

/-- Overwrite `[a, a+bs.length)` with the byte list `bs`, marking it dirty. -/
def storeList (μ : Mem) (a : Addr) (bs : List Byte) : Mem where
  cells x :=
    if inRange a bs.length x then
      (μ x).map fun c => { c with val := bs.getD (x - a).toNat 0 }
    else μ x
  dirty x := inRange a bs.length x || μ.dirty x

/-- The bytes of `[a, a+n)` as a list, if all of it is mapped. -/
def loadList (μ : Mem) (a : Addr) : Nat → Option (List Byte)
  | 0 => some []
  | n + 1 => do
      let c ← μ a
      let r ← loadList μ (a + 1) n
      pure (c.val :: r)

/-- Map `[a, a+n)` as fresh zero-filled memory with protection `p`.  Dirty
bits are kept (conservatively: a remapped page may still be stale). -/
def mapZero (μ : Mem) (a : Addr) (n : Nat) (p : Perm) : Mem :=
  { μ with cells := fun x => if inRange a n x then some ⟨p, 0⟩ else μ x }

/-- Change the protection of `[a, a+n)` (mapped bytes only), keeping dirty bits. -/
def protect (μ : Mem) (a : Addr) (n : Nat) (p : Perm) : Mem :=
  { μ with cells := fun x => if inRange a n x then (μ x).map fun c => { c with perm := p } else μ x }

/-- Unmap `[a, a+n)`, keeping dirty bits. -/
def unmap (μ : Mem) (a : Addr) (n : Nat) : Mem :=
  { μ with cells := fun x => if inRange a n x then none else μ x }

/-- A successful `riscv_flush_icache`: Linux flushes the whole instruction
cache of every hart the process may run on, so no byte is stale. -/
def flushICache (μ : Mem) : Mem := { μ with dirty := fun _ => false }

/-- The model's CLINT, `[0x2000000, 0x20C0000)`: an MMIO device, not memory,
in the Sail platform.  Linux never maps it for safejit (see `Init` and the
`mmap` contract), and the process must never access it. -/
def clintBase : Nat := 0x2000000
def clintSize : Nat := 0xC0000

def inClint (a : Addr) : Prop := clintBase ≤ a.toNat ∧ a.toNat < clintBase + clintSize

/-- Every mapped byte is below the model's physical address limit 2^56 and
outside the CLINT, so the model treats every mapped address as main memory. -/
def Sane (μ : Mem) : Prop := ∀ a c, μ a = some c → a.toNat < 2 ^ 56 ∧ ¬ inClint a

/-- A NUL-terminated string starting at `a`, readable including its
terminator; `s` excludes the NUL. -/
def cstring (μ : Mem) (a : Addr) (s : List Byte) : Prop :=
  μ.readable a (s.length + 1) ∧ μ.loadList a (s.length + 1) = some (s ++ [0]) ∧ 0 ∉ s

end Mem

end SafeJIT.Proc
