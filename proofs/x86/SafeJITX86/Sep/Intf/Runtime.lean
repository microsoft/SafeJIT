import SafeJIT.Holds
import SafeJITX86.Sep.Call
import SafeJITX86.Sep.Intf.Malloc
import SafeJITX86.Sep.Intf.Stdio
import SafeJIT.Sep.Model.Heap
import SafeJIT.Sep.Model.Runtime

/-! The interface of `SafeJITX86.Sep.Runtime`, as on RV64 (`SafeJIT.Sep.Intf.Runtime`):
`xmalloc`, `xrealloc`, their out-of-memory exit `xrealloc.part.0`, and `mk_number`.
(`js_error`, which needs `vfprintf`, is not ported yet.) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The runtime's read-only data: the out-of-memory and uncaught-error messages. -/
abbrev rtRo (pm : Perm) : IP :=
  iprop(bytesQ &"out of memory\n"#64 .discard pm oomMsg ∗ bytesQ &"Uncaught "#64 .discard pm uncMsg)

/-- `xrealloc.part.0` (`0x405ef0`): the out-of-memory exit
`fwrite("out of memory\n", 1, 14, stderr); exit(1)`.  It is `call`ed but never returns. -/
spec_theorem oom_part {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = &xrealloc_part_0#64) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ slots ((f .GPR)[4]! - 128) 16 -∗ osIs os -∗ stdStreams os -∗ Φ 1 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `xmalloc(n)` (`0x406160`): a fresh zeroed block of `max n 1` bytes, or exit on
out-of-memory. -/
spec_theorem xmalloc_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &xmalloc#64) (hpr' : pm'.r = true)
    (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 128) 16 -∗ osIs os -∗ stdStreams os -∗
      errno -∗ allocInv -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        mblock (f' .GPR)[0]! (xmSize (f .GPR)[7]!) (List.replicate (xmSize (f .GPR)[7]!) 0) ∗ allocInv ∗
        slots ((f .GPR)[4]! - 128) 16 ∗ osIs os ∗ stdStreams os ∗ errno)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `xrealloc(p, n)` (`0x4061b0`): grow the block `bs` at `p` to `max n 1` bytes (in place
if it already fits), or exit on out-of-memory. -/
spec_theorem xrealloc_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pm : Perm} {bs : List Byte} (hcfg : Cfg f) (hrip : f .RIP = &xrealloc#64)
    (hpr' : pm'.r = true) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots ((f .GPR)[4]! - 144) 18 -∗ osIs os -∗ stdStreams os -∗
      errno -∗ allocInv -∗ oldBlk (f .GPR)[7]! bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        (⌜(f' .GPR)[0]! = (f .GPR)[7]! ∧ xmSize (f .GPR)[6]! ≤ bs.length⌝ ∗ oldBlk (f .GPR)[7]! bs ∨
          mblock (f' .GPR)[0]! (xmSize (f .GPR)[6]!)
            (bs ++ List.replicate (xmSize (f .GPR)[6]! - bs.length) 0)) ∗
        allocInv ∗ slots ((f .GPR)[4]! - 144) 18 ∗ osIs os ∗ stdStreams os ∗ errno)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `mk_number`'s int32 range bounds `-2^31` and `2^31 - 1` (in `.rodata`, past the symbol `natives`). -/
abbrev mkRo (pm : Perm) : IP :=
  iprop(ptsN 0x4135e0#64 .discard pm 8 0xc1e0000000000000#64 ∗
    ptsN 0x4135e8#64 .discard pm 8 0x41dfffffffc00000#64)

/-- `mk_number(d)` (`0x4061e0`): the canonical value of the `double` in XMM0. -/
spec_theorem mk_number_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} (hcfg : Cfg f) (hrip : f .RIP = &mk_number#64) (hpr' : pm'.r = true) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ mkRo pm -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(⌜IsNum (f' .GPR)[0]!⌝)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
