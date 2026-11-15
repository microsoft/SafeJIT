import SafeJIT.Holds
import SafeJITX86.Sep.Rules

/-! The interface of `SafeJITX86.Sep.Exit`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def exitCode : List Byte :=
  [0x48, 0x63, 0xff, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0xb8, 0xe7, 0x00, 0x00, 0x00, 0x31, 0xf6, 0x31,
   0xd2, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9, 0x0f, 0x05, 0xeb, 0xea]

variable [G : EngineGS]

/-- **`_Exit`.** `_Exit` exits with the low byte of RDI. -/
spec_theorem exit_spec {E : CoPset} {Φ : Byte → IP} {f : Regs} (hcfg : Cfg f)
    (hrip : f .RIP = 0x4111b0#64) :
    ⊢ codeAt 0x4111b0#64 exitCode -∗ Φ ((f .GPR)[7]!.setWidth 8) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
