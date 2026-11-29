/-
THE TRUSTED SYSCALL CONTRACT.

This file states what the process may assume about the Linux kernel.  It is
part of the trusted base of the top-level theorem: each syscall below must
be a sound over-approximation of what Linux (riscv64, single-threaded
process, no signals) actually does for the arguments the contract accepts.

Two design rules keep it honest:

* Every syscall may fail (a negative errno in `[-4095, -1]`), except
  `exit_group`.  The engine must therefore handle every failure.
* A call outside the accepted argument shapes -- an unknown syscall number,
  a bad pointer, an unsupported flag -- has NO transition: the process is
  stuck, which the top-level theorem rules out.  So the proof also shows
  that safejit never passes the kernel a bad pointer (where Linux would return
  `-EFAULT` rather than crash) and only uses the calls listed here.
-/
import SafeJIT.Proc.Mem

namespace SafeJIT.Proc

/-- An open file descriptor. -/
inductive Fd where
  /-- An output stream (stdout = 1, stderr = 2); writes are recorded. -/
  | out (stream : Nat)
  /-- An input stream with unknown contents (stdin). -/
  | input
  /-- A regular file opened read-only, with its contents and offset. -/
  | file (contents : List Byte) (off : Nat)
  deriving DecidableEq, Repr

/-- The kernel-side state of the process. -/
structure OS where
  /-- The regular files the process may open, by path (without NUL). -/
  fs : List Byte → Option (List Byte)
  fds : Nat → Option Fd
  /-- Everything written to output streams, oldest first. -/
  out : List (Nat × List Byte)

/-- The bytes written to standard output (stream 1), oldest first. -/
def stdoutOf (out : List (Nat × List Byte)) : List Byte :=
  (out.filter (·.1 == 1)).flatMap (·.2)

namespace Sys

/-- `-errno` for some `errno ∈ [1, 4095]`. -/
def isErr (r : BitVec 64) : Prop := ∃ e : Nat, 1 ≤ e ∧ e ≤ 4095 ∧ r = -(BitVec.ofNat 64 e)

def nr_openat : Nat := 56
def nr_close : Nat := 57
def nr_lseek : Nat := 62
def nr_read : Nat := 63
def nr_write : Nat := 64
def nr_exit : Nat := 93
def nr_exit_group : Nat := 94
def nr_clock_gettime : Nat := 113
def nr_munmap : Nat := 215
def nr_mmap : Nat := 222
def nr_mprotect : Nat := 226
def nr_riscv_flush_icache : Nat := 259

def AT_FDCWD : BitVec 64 := -100
def O_RDONLY : Nat := 0
def MAP_PRIVATE_ANON : Nat := 0x22
def SEEK_SET : Nat := 0
def SEEK_CUR : Nat := 1
def SEEK_END : Nat := 2

/-- Highest user address (exclusive) the kernel may hand out: `TASK_SIZE` on
Sv57 is `2^56`.  Linux keeps hint-less `mmap` and the stack below `2^47` while
that window has room (`DEFAULT_MAP_WINDOW`), but `arch_get_mmap_end` is
`TASK_SIZE`, so an exhausted window spills above it. -/
def taskTop : Nat := 2 ^ 56

/-- The address bound the program itself enforces: its libc rejects (and
unmaps) `mmap` results reaching above `2^47` and checks the start-up stack
against it, so every byte it uses has a 48-bit address (`PTR_MASK`). -/
def userTop : Nat := 2 ^ 47

def pageAligned (a : BitVec 64) : Bool := a.toNat % pageSize == 0

def updFd (fds : Nat → Option Fd) (fd : Nat) (x : Option Fd) : Nat → Option Fd :=
  fun n => if n = fd then x else fds n

end Sys

/-- The outcome of a syscall: a return value in `a0` with the new memory and
kernel state, or the end of the process. -/
inductive SysOutcome where
  | ret (r : BitVec 64) (μ : Mem) (os : OS)
  | exit (code : Byte)

open Sys in
/-- `sysStep nr a μ os o`: syscall `nr` with arguments `a 0 .. a 5`
(registers `a0 .. a5`) in memory `μ` and kernel state `os` may have
outcome `o`. -/
def sysStep (nr : BitVec 64) (a : Nat → BitVec 64) (μ : Mem) (os : OS) (o : SysOutcome) : Prop :=
  let fail := ∃ r, isErr r ∧ o = .ret r μ os
  if nr.toNat = nr_exit_group ∨ nr.toNat = nr_exit then
    o = .exit ((a 0).setWidth 8)
  -- write(fd, buf, len): the buffer must be readable; any prefix is written.
  else if nr.toNat = nr_write then
    (∃ s, os.fds (a 0).toNat = some (.out s)) ∧ μ.readable (a 1) (a 2).toNat ∧
    (fail ∨ ∃ (k : Nat) (bs : List Byte), (k ≤ (a 2).toNat ∧ (0 < k ∨ (a 2).toNat = 0)) ∧
        μ.loadList (a 1) k = some bs ∧
        ∃ s, os.fds (a 0).toNat = some (.out s) ∧
          o = .ret (BitVec.ofNat 64 k) μ { os with out := os.out ++ [(s, bs)] })
  -- read(fd, buf, len): the buffer must be writable.
  else if nr.toNat = nr_read then
    (∃ f, os.fds (a 0).toNat = some f ∧ f ≠ .out 1 ∧ f ≠ .out 2) ∧ μ.writable (a 1) (a 2).toNat ∧
    (fail ∨
      (os.fds (a 0).toNat = some .input ∧ ∃ bs : List Byte, bs.length ≤ (a 2).toNat ∧
          o = .ret (BitVec.ofNat 64 bs.length) (μ.storeList (a 1) bs) os) ∨
      (∃ cs off, os.fds (a 0).toNat = some (.file cs off) ∧
        ∃ k, k ≤ (a 2).toNat ∧ k ≤ cs.length - off ∧ (0 < k ∨ (a 2).toNat = 0 ∨ cs.length ≤ off) ∧
          o = .ret (BitVec.ofNat 64 k) (μ.storeList (a 1) ((cs.drop off).take k))
            { os with fds := updFd os.fds (a 0).toNat (some (.file cs (off + k))) }))
  -- openat(AT_FDCWD, path, O_RDONLY, _): the path must be a C string.  The new
  -- descriptor is a free `int` (Linux bounds it by `RLIMIT_NOFILE ≤ nr_open < 2^31`).
  else if nr.toNat = nr_openat then
    a 0 = AT_FDCWD ∧ (a 2).toNat = O_RDONLY ∧ (∃ p, μ.cstring (a 1) p) ∧
    (fail ∨ ∃ p cs fd, μ.cstring (a 1) p ∧ os.fs p = some cs ∧ os.fds fd = none ∧ fd < 2 ^ 31 ∧
        o = .ret (BitVec.ofNat 64 fd) μ { os with fds := updFd os.fds fd (some (.file cs 0)) })
  else if nr.toNat = nr_close then
    (fail ∨ o = .ret 0 μ { os with fds := updFd os.fds (a 0).toNat none })
  -- lseek on an open regular file.
  else if nr.toNat = nr_lseek then
    (∃ cs off, os.fds (a 0).toNat = some (.file cs off)) ∧
    (fail ∨ ∃ cs off, os.fds (a 0).toNat = some (.file cs off) ∧
      ∃ base : Int,
        ((a 2).toNat = SEEK_SET ∧ base = 0 ∨ (a 2).toNat = SEEK_CUR ∧ base = off ∨
         (a 2).toNat = SEEK_END ∧ base = cs.length) ∧
        0 ≤ base + (a 1).toInt ∧
        o = .ret (BitVec.ofInt 64 (base + (a 1).toInt)) μ
          { os with fds := updFd os.fds (a 0).toNat (some (.file cs (base + (a 1).toInt).toNat)) })
  -- mmap(NULL, len, prot, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0): fresh zero pages.
  else if nr.toNat = nr_mmap then
    a 0 = 0 ∧ 0 < (a 1).toNat ∧ (a 3).toNat = MAP_PRIVATE_ANON ∧ a 4 = -1 ∧ a 5 = 0 ∧
    (fail ∨ ∃ base : Addr, pageAligned base ∧
        let len := ((a 1).toNat + pageSize - 1) / pageSize * pageSize
        base.toNat + len ≤ taskTop ∧ μ.free base len ∧
        (base.toNat + len ≤ Mem.clintBase ∨ Mem.clintBase + Mem.clintSize ≤ base.toNat) ∧
        o = .ret base (μ.mapZero base len (Perm.ofProt (a 2))) os)
  -- mprotect of whole mapped pages; munmap of whole pages (Linux also
  -- succeeds on unmapped ones).
  else if nr.toNat = nr_mprotect ∨ nr.toNat = nr_munmap then
    pageAligned (a 0) ∧ (nr.toNat = nr_munmap ∨ μ.mapped (a 0) (a 1).toNat) ∧
    (fail ∨
      (nr.toNat = nr_mprotect ∧
        o = .ret 0 (μ.protect (a 0) (((a 1).toNat + pageSize - 1) / pageSize * pageSize)
                      (Perm.ofProt (a 2))) os) ∨
      (nr.toNat = nr_munmap ∧
        o = .ret 0 (μ.unmap (a 0) (((a 1).toNat + pageSize - 1) / pageSize * pageSize)) os))
  -- clock_gettime(clk, tp): any 16 bytes.
  else if nr.toNat = nr_clock_gettime then
    μ.writable (a 1) 16 ∧
    (fail ∨ ∃ w : BitVec 128, o = .ret 0 (μ.store (a 1) 16 w) os)
  -- riscv_flush_icache(start, end, flags): on success Linux flushes the
  -- instruction cache of every hart the process may run on (the range is
  -- ignored), so written code becomes fetchable.  On failure nothing is
  -- flushed: `fail` keeps the dirty bits.
  else if nr.toNat = nr_riscv_flush_icache then
    fail ∨ o = .ret 0 μ.flushICache os
  else False

end SafeJIT.Proc
