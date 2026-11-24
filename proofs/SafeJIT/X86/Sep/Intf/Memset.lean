import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Text

/-! The interface of `SafeJIT.X86.Sep.Memset`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `memset`'s continuation: at `ra` with the `n` destination bytes all set to the low
byte of RSI, RAX = RDI, RSP popped, RCX, RDX, RDI and R8 clobbered. -/
abbrev memsetK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (dq' : DFrac)
    (pd pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r1 r2 r7 r8 : BitVec 64,
      f' .GPR = (((((Gr.set! 0 Gr[7]!).set! 1 r1).set! 2 r2).set! 7 r7).set! 8 r8).set! 4 (sp + 8)⌝ -∗
    bytesAt Gr[7]! pd (List.replicate n (Gr[6]!.extractLsb' 0 8)) -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`memset`.** Called with destination RDI (owned, readable and writable, holding
`bs`), fill byte the low byte of RSI, length RDX = `bs.length`, and the return address
`ra` on the stack, `memset` returns to `ra` with the destination holding `bs.length`
copies of the fill byte, RAX = RDI, RSP popped, RCX, RDX, RDI and R8 clobbered, and the
other general-purpose registers unchanged. -/
spec_theorem memset_spec {E : CoPset} {Φ : Byte → IP} {bs : List Byte} {ra : Addr} {dq' : DFrac}
    {pd pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = &memset#64)
    (hlen : (f .GPR)[2]!.toNat = bs.length) (hpd : pd.r = true ∧ pd.w = true)
    (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesAt (f .GPR)[7]! pd bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      memsetK E Φ (f .GPR)[4]! ra bs.length dq' pd pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
