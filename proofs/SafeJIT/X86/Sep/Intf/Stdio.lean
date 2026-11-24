import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.LibcSys
import SafeJIT.X86.Sep.Intf.Strcmp
import SafeJIT.Sep.Model.Stdio

/-! The interface of `SafeJIT.X86.Sep.Stdio`, as on RV64 (`SafeJIT.Sep.Intf.Stdio`): the
buffered output streams and the regular-file reading used by `main`.  The stream
arguments are in the System V argument registers (RDI, RSI, RDX, RCX); stack use is
`proofs/tools/x86_stack.py`'s. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `flush_buf(f)`: write out the pending bytes (giving up on an error), `pos = 0`. -/
spec_theorem flush_buf_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} {pos : Nat} (hcfg : Cfg f) (hrip : f .RIP = &flush_buf#64) (hpr' : pm'.r = true) (hout : pos ≠ 0 → OutFd os fd) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 48) 6 -∗ osIs os -∗ fileAt (f .GPR)[7]! fd u af pos -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os', ⌜SameFds os os'⌝ ∗ slots ((f .GPR)[4]! - 48) 6 ∗ osIs os' ∗ fileAt (f .GPR)[7]! fd u af 0)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__stdio_write(f, p, n)`: append `p[0..n)` to `f`'s buffer, flushing it when full. -/
spec_theorem stdio_write_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} {pos : Nat} {dq : DFrac} {p : Perm} {bs : List Byte} (hcfg : Cfg f) (hrip : f .RIP = &__stdio_write#64) (hpr' : pm'.r = true) (hout : OutFd os fd) (hlen : bs.length = (f .GPR)[2]!.toNat) (hr : p.r = true) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 80) 10 -∗ osIs os -∗ fileAt (f .GPR)[7]! fd u af pos -∗ bytesQ (f .GPR)[6]! dq p bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os' pos', ⌜SameFds os os'⌝ ∗ slots ((f .GPR)[4]! - 80) 10 ∗ osIs os' ∗ fileAt (f .GPR)[7]! fd u af pos' ∗ bytesQ (f .GPR)[6]! dq p bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `fflush(f)` for `f ≠ NULL`: write out the pending bytes. -/
spec_theorem fflush_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} {pos : Nat} (hcfg : Cfg f) (hrip : f .RIP = &fflush#64) (hpr' : pm'.r = true) (hf : (f .GPR)[7]! ≠ 0) (hout : pos ≠ 0 → OutFd os fd) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 64) 8 -∗ osIs os -∗ fileAt (f .GPR)[7]! fd u af pos -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os', ⌜SameFds os os'⌝ ∗ slots ((f .GPR)[4]! - 64) 8 ∗ osIs os' ∗ fileAt (f .GPR)[7]! fd u af 0)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- libc's `stdout` and `stderr` pointers and the two output streams they point to. -/
abbrev stdStreams (os : OS) : IP :=
  iprop(∃ (po pe : Addr) (fo uo ao fe ue ae : BitVec 32) (qo qe : Nat),
    ptsN &stdout#64 (.own 1) rwPerm 8 po ∗ ptsN &stderr#64 .discard rwPerm 8 pe ∗
    fileAt po fo uo ao qo ∗ fileAt pe fe ue ae qe ∗ ⌜OutFd os fo ∧ OutFd os fe ∧ po ≠ 0 ∧ pe ≠ 0⌝)

/-- `exit(status)`: flush `stdout` and `stderr` and terminate with `status`. -/
spec_theorem libc_exit_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS}
    (hcfg : Cfg f) (hrip : f .RIP = &exit#64) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 80) 10 -∗ osIs os -∗ stdStreams os -∗
      Φ ((f .GPR)[7]!.setWidth 8) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `fputc(c, f)`: append the byte `c` to `f`, flushing if needed. -/
spec_theorem fputc_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} {pos : Nat} (hcfg : Cfg f) (hrip : f .RIP = &fputc#64) (hpr' : pm'.r = true) (hout : OutFd os fd) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 128) 16 -∗ osIs os -∗ fileAt (f .GPR)[6]! fd u af pos -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os' pos', ⌜SameFds os os'⌝ ∗ slots ((f .GPR)[4]! - 128) 16 ∗ osIs os' ∗ fileAt (f .GPR)[6]! fd u af pos')) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `fwrite(p, size, n, f)`: append the `size * n` bytes at `p` to `f`. -/
spec_theorem fwrite_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} {pos : Nat} {dq : DFrac} {p : Perm} {bs : List Byte} (hcfg : Cfg f) (hrip : f .RIP = &fwrite#64) (hpr' : pm'.r = true) (hout : OutFd os fd) (hlen : bs.length = (f .GPR)[6]!.toNat * (f .GPR)[2]!.toNat) (hr : p.r = true) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 112) 14 -∗ osIs os -∗ fileAt (f .GPR)[1]! fd u af pos -∗ bytesQ (f .GPR)[7]! dq p bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os' pos', ⌜SameFds os os'⌝ ∗ slots ((f .GPR)[4]! - 112) 14 ∗ osIs os' ∗ fileAt (f .GPR)[1]! fd u af pos' ∗ bytesQ (f .GPR)[7]! dq p bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `ftell(f)` on a regular-file stream with nothing pending. -/
spec_theorem ftell_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = &ftell#64) (hpr' : pm'.r = true) (hfd : FileFd os fd) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 32) 4 -∗ osIs os -∗ errno -∗ fileAt (f .GPR)[7]! fd u af 0 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os', ⌜SeekedFd os os' fd⌝ ∗ slots ((f .GPR)[4]! - 32) 4 ∗ osIs os' ∗ errno ∗ fileAt (f .GPR)[7]! fd u af 0)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `fseek(f, off, whence)` on a regular-file stream with nothing pending. -/
spec_theorem fseek_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = &fseek#64) (hpr' : pm'.r = true) (hfd : FileFd os fd) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 96) 12 -∗ osIs os -∗ errno -∗ fileAt (f .GPR)[7]! fd u af 0 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os', ⌜SeekedFd os os' fd⌝ ∗ slots ((f .GPR)[4]! - 96) 12 ∗ osIs os' ∗ errno ∗ fileAt (f .GPR)[7]! fd u af 0)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `fclose(f)` on a stream with nothing pending: close its descriptor. -/
spec_theorem fclose_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} (hcfg : Cfg f) (hrip : f .RIP = &fclose#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 80) 10 -∗ osIs os -∗ errno -∗ fileAt (f .GPR)[7]! fd u af 0 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os' u', ⌜OnlyFd os os' fd⌝ ∗ slots ((f .GPR)[4]! - 80) 10 ∗ osIs os' ∗ errno ∗ fileAt (f .GPR)[7]! fd u' af 0)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `fread(p, size, n, f)` into the `size * n` bytes at `p` (no overflow), from a
regular-file stream with nothing pending. -/
spec_theorem fread_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd u af : BitVec 32} {p : Perm} {bs : List Byte} (hcfg : Cfg f) (hrip : f .RIP = &fread#64) (hpr' : pm'.r = true) (hfd : FileFd os fd) (hpw : p.w = true) (hlen : bs.length = (f .GPR)[6]!.toNat * (f .GPR)[2]!.toNat)
    (hov : (f .GPR)[6]!.toNat * (f .GPR)[2]!.toNat < 2 ^ 64) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 64) 8 -∗ osIs os -∗ errno -∗ fileAt (f .GPR)[1]! fd u af 0 -∗ bytesAt (f .GPR)[7]! p bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os' bs', ⌜SeekedFd os os' fd ∧ bs'.length = bs.length⌝ ∗ slots ((f .GPR)[4]! - 64) 8 ∗ osIs os' ∗ errno ∗
          fileAt (f .GPR)[1]! fd u af 0 ∗ bytesAt (f .GPR)[7]! p bs')) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `files[3]`, the stream `fopen` hands out first. -/
abbrev fopenSlot : Addr := &files+0x3048#64

/-- `fopen`'s result `v` and the stream at `fopenSlot`. -/
abbrev foRes (os : OS) (fd0 af0 : BitVec 32) (pos0 : Nat) (v : BitVec 64) (os' : OS) : IP :=
  iprop((⌜v = 0 ∧ os' = os⌝ ∗ fileAt fopenSlot fd0 0 af0 pos0) ∨
    (∃ fd, ⌜v = fopenSlot ∧ OpenedFd os os' fd⌝ ∗ fileAt fopenSlot fd 1 0 0))

/-- `fopen(path, mode)`, handing out `files[3]`.  The literals `"r"` (the tail of
`"var"` on x86) and `"rb"` it compares `mode` against are read-only data. -/
spec_theorem fopen_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {fd0 af0 : BitVec 32} {pos0 : Nat} {p1 p2 pp pm : Perm} {r1 r2 sp sm : List Byte}
    {dqp dqm : DFrac} (hcfg : Cfg f) (hrip : f .RIP = &fopen#64) (hpr' : pm'.r = true) (hp1 : p1.r = true) (hp2 : p2.r = true) (hpp : pp.r = true) (hpm : pm.r = true) :
    ⊢ textCode -∗ cstrQ &"var"+0x2#64 .discard p1 r1 -∗ cstrQ &"rb"#64 .discard p2 r2 -∗ slots ((f .GPR)[4]! - 48) 6 -∗ osIs os -∗ errno -∗ cstrQ (f .GPR)[7]! dqp pp sp -∗ cstrQ (f .GPR)[6]! dqm pm sm -∗ fileAt fopenSlot fd0 0 af0 pos0 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ os', slots ((f .GPR)[4]! - 48) 6 ∗ osIs os' ∗ errno ∗ cstrQ (f .GPR)[7]! dqp pp sp ∗ cstrQ (f .GPR)[6]! dqm pm sm ∗
          foRes os fd0 af0 pos0 (f' .GPR)[0]! os')) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
