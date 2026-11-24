import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Sys
import SafeJIT.X86.Sep.Text
import SafeJIT.X86.Sep.Layout
import SafeJIT.Sep.Model.Errno
import SafeJIT.X86.Sep.Call
import SafeJIT.Sep.Model.LibcSys

/-! The interface of `SafeJIT.X86.Sep.LibcSys`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS pageSize)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The callee-saved registers, and `rsi`/`r9`, which `mmap` leaves alone. -/
def mmapKept : List Nat := [3, 5, 6, 9, 12, 13, 14, 15]

variable [G : EngineGS]

/-- `mmap`'s continuation: at `ra` with RSP popped and RAX = `v`, either `-1` or
fresh zero pages. -/
abbrev mmapK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (len : Nat) (p : Perm) (os : OS)
    (dq' : DFrac) (pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f' v L, ⌜Cfg f' ∧ f' .RIP = ra ∧ (f' .GPR)[0]! = v ∧ (f' .GPR)[4]! = sp + 8 ∧
      (∀ i ∈ mmapKept, (f' .GPR)[i]! = Gr[i]!) ∧
      ((v = -1 ∧ L = 0) ∨ (MmapOk v L ∧ L = pageUp len))⌝ -∗
    bytesAt v p (List.replicate L 0) -∗ osIs os -∗ errno -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`mmap(NULL, len, prot, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)`.** -/
spec_theorem mmap_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {sp ra : Addr} {dq' : DFrac}
    {pm' : Perm} (hcfg : Cfg f) (hrip : f .RIP = &mmap#64) (hsp : (f .GPR)[4]! = sp)
    (ha : (f .GPR)[7]! = 0) (hlen : 0 < (f .GPR)[6]!.toNat)
    (hfl : ((f .GPR)[1]!.setWidth 32).signExtend 64 = 0x22#64)
    (hfd : ((f .GPR)[8]!.setWidth 32).signExtend 64 = -1) (h9 : (f .GPR)[9]! = 0)
    (hpr' : pm'.r = true) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ bytesQ sp dq' pm' (qword ra) -∗
      mmapK E Φ sp ra (f .GPR)[6]!.toNat
        (Perm.ofProt (((f .GPR)[2]!.setWidth 32).signExtend 64)) os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `munmap(a, len)`: on success (EAX = 0) the mapping is gone; on failure (EAX = -1) it
is kept. -/
spec_theorem munmap_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {ra : Addr} {dq' : DFrac}
    {pm' : Perm} {p : Perm} {bs : List Byte} (hcfg : Cfg f) (hrip : f .RIP = &munmap#64)
    (hal : SafeJIT.Proc.Sys.pageAligned (f .GPR)[7]!) (hlen : bs.length = (f .GPR)[6]!.toNat)
    (hpg : bs.length % pageSize = 0) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ bytesAt (f .GPR)[7]! p bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ bs' : List Byte,
        ⌜((f' .GPR)[0]!.setWidth 32 = -1 ∧ bs' = bs) ∨ ((f' .GPR)[0]! = 0 ∧ bs' = [])⌝ ∗
        bytesAt (f .GPR)[7]! p bs' ∗ osIs os ∗ errno)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `mprotect(a, len, prot)`: on success (EAX = 0) the pages get `prot`'s permission. -/
spec_theorem mprotect_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {ra : Addr} {dq' : DFrac}
    {pm' : Perm} {p : Perm} {bs : List Byte} (hcfg : Cfg f) (hrip : f .RIP = &mprotect#64)
    (hal : SafeJIT.Proc.Sys.pageAligned (f .GPR)[7]!) (hlen : bs.length = (f .GPR)[6]!.toNat)
    (hpg : bs.length % pageSize = 0) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ bytesAt (f .GPR)[7]! p bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ p' : Perm,
        ⌜((f' .GPR)[0]!.setWidth 32 = -1 ∧ p' = p) ∨
          ((f' .GPR)[0]! = 0 ∧ p' = Perm.ofProt (((f .GPR)[2]!.setWidth 32).signExtend 64))⌝ ∗
        bytesAt (f .GPR)[7]! p' bs ∗ osIs os ∗ errno)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `clock_gettime(clk, tp)`: fills the 16-byte `timespec` at RSI. -/
spec_theorem clock_gettime_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {ra : Addr}
    {dq' : DFrac} {pm' : Perm} {p : Perm} {w : BitVec (8 * 16)} (hcfg : Cfg f)
    (hrip : f .RIP = &clock_gettime#64) (hpw : p.w = true) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ ptsN (f .GPR)[6]! (.own 1) p 16 w -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ w' : BitVec (8 * 16),
        ⌜(f' .GPR)[0]!.setWidth 32 = -1 ∨ (f' .GPR)[0]! = 0⌝ ∗
        ptsN (f .GPR)[6]! (.own 1) p 16 w' ∗ osIs os ∗ errno)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__syscall_ret(r)`: `-1` with `errno` set on a kernel error, else `r`. -/
spec_theorem syscall_ret_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {ra : Addr} {dq' : DFrac}
    {pm' : Perm} (hcfg : Cfg f) (hrip : f .RIP = &__syscall_ret#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ errno -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR)
        (fun f' => iprop(⌜(f' .GPR)[0]! = sysRetVal (f .GPR)[7]!⌝ ∗ errno)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- The GPRs at `__syscall`'s `syscall` instruction (`__syscall+0x17`), called as
`__syscall(n, a, b, c, d, e, g)` with GPRs `g` and `a6` on the stack: RAX = `n`, and the
arguments moved to RDI, RSI, RDX, R10, R8, R9. -/
def syscallRegs (g : Vector (BitVec 64) 16) (a6 : BitVec 64) : Vector (BitVec 64) 16 :=
  ((((((g.set! 0 g[7]!).set! 7 g[6]!).set! 6 g[2]!).set! 2 g[1]!).set! 10 g[8]!).set! 8 g[9]!).set! 9 a6

/-- `__syscall`: shuffles its arguments into the kernel's registers and runs `syscall`
(followed by `ret`, which the caller steps).  The continuation gets the registers at the
`syscall` (only the GPRs and RIP are known). -/
spec_theorem syscall_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {dq : DFrac} {p : Perm}
    {a6 : BitVec 64} (hcfg : Cfg f) (hrip : f .RIP = &__syscall#64) (hpr : p.r = true) :
    ⊢ textCode -∗ ptsN ((f .GPR)[4]! + 8) dq p 8 a6 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = &__syscall+0x17#64 ∧ f' .GPR = syscallRegs (f .GPR) a6⌝ -∗
        ptsN ((f .GPR)[4]! + 8) dq p 8 a6 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
