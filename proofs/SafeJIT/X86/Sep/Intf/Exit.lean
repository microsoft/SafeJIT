import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Text

/-! The interface of `SafeJIT.X86.Sep.Exit`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- **`_Exit`.** `_Exit` exits with the low byte of RDI. -/
spec_theorem exit_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = &_Exit#64) :
    ⊢ textCode -∗ Φ ((f .GPR)[7]!.setWidth 8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
