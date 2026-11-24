import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Malloc

/-! The interface of `SafeJIT.X86.Sep.Calloc`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

variable {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}

/-- **`calloc(n, m)`** (`0x40a010`): `malloc(n * m)`, or `0` on overflow. -/
spec_theorem calloc_spec {f : Regs} {os : OS} (hcfg : Cfg f) (hrip : f .RIP = &calloc#64)
    (hpr' : pm'.r = true) :
    ⊢ textCode -∗ allocInv -∗ osIs os -∗
      errno -∗ slots ((f .GPR)[4]! - 32) 4 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      mallocK E Φ (f .GPR)[4]! ra ((f .GPR)[7]!.toNat * (f .GPR)[6]!.toNat) os dq' pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
