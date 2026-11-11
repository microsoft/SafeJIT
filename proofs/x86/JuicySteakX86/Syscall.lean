/-
THE TRUSTED SYSCALL CONTRACT (x86-64).

The x86-64 counterpart of `JuicySteak.Proc.Syscall`, with the same design
rules (every call but `exit_group` may fail; a call outside the accepted
shapes has no transition) and the same kernel state (`Proc.OS`, `Proc.Fd`)
and outcomes (`Proc.SysOutcome`).  The differences are Linux's x86-64 syscall
numbers, the 47-bit user address space, and no platform hole like RISC-V's
CLINT.  x86 needs no `riscv_flush_icache`: the model fetches instructions
from memory, which is what Linux guarantees for a single thread.
-/
import JuicySteak.Proc.Syscall

namespace JuicySteak.X86

open JuicySteak.Proc (Addr Byte Mem Perm OS Fd SysOutcome pageSize)
open JuicySteak.Proc.Sys (isErr AT_FDCWD O_RDONLY MAP_PRIVATE_ANON SEEK_SET SEEK_CUR SEEK_END
  pageAligned updFd)

namespace Sys

def nr_read : Nat := 0
def nr_write : Nat := 1
def nr_close : Nat := 3
def nr_lseek : Nat := 8
def nr_mmap : Nat := 9
def nr_mprotect : Nat := 10
def nr_munmap : Nat := 11
def nr_exit : Nat := 60
def nr_clock_gettime : Nat := 228
def nr_exit_group : Nat := 231
def nr_openat : Nat := 257

/-- Highest user address (exclusive) Linux hands out with 4-level paging
(`TASK_SIZE_MAX = 2^47 - PAGE_SIZE`). -/
def userTop : Nat := 2 ^ 47 - pageSize

end Sys

/-- Every mapped byte is a user address, so it is canonical and the model
never raises #GP for a mapped access. -/
def Sane (μ : Mem) : Prop := ∀ a c, μ a = some c → a.toNat < Sys.userTop

open Sys in
/-- `sysStep nr a μ os o`: syscall `nr` (`rax`) with arguments `a 0 .. a 5`
(`rdi, rsi, rdx, r10, r8, r9`) in memory `μ` and kernel state `os` may have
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
  -- openat(AT_FDCWD, path, O_RDONLY, _): the path must be a C string.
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
        base.toNat + len ≤ userTop ∧ μ.free base len ∧
        o = .ret base (μ.mapZero base len (Perm.ofProt (a 2))) os)
  -- mprotect/munmap of whole mapped pages.
  else if nr.toNat = nr_mprotect ∨ nr.toNat = nr_munmap then
    pageAligned (a 0) ∧ μ.mapped (a 0) (a 1).toNat ∧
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
  else False

end JuicySteak.X86
