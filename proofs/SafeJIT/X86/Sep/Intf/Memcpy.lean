import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Text

/-! The interface of `SafeJIT.X86.Sep.Memcpy`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `memcpy`'s continuation: at `ra` with the destination holding `bs`, RAX = RDI,
RSP popped, RCX and R8 clobbered. -/
abbrev memcpyK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (bs : List Byte) (dq dq' : DFrac)
    (pm pd pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r1 r8 : BitVec 64,
      f' .GPR = ((((Gr.set! 0 Gr[7]!).set! 8 r8).set! 1 r1).set! 4 (sp + 8))⌝ -∗
    bytesQ Gr[6]! dq pm bs -∗ bytesAt Gr[7]! pd bs -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`memcpy`.** Called with destination RDI (owned, readable and writable, holding
`ds`), source RSI (holding `bs`, any fraction, readable), length RDX = `bs.length`, and
the return address `ra` on the stack, `memcpy` returns to `ra` with the destination
holding `bs`, RAX = RDI, RSP popped, RCX and R8 clobbered, and the other
general-purpose registers unchanged. -/
spec_theorem memcpy_spec {E : CoPset} {Φ : Byte → IP} {bs ds : List Byte} {ra : Addr} {dq dq' : DFrac}
    {pm pd pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = &memcpy#64)
    (hlen : (f .GPR)[2]!.toNat = bs.length) (hdl : ds.length = bs.length)
    (hpr : pm.r = true) (hpd : pd.r = true ∧ pd.w = true) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesQ (f .GPR)[6]! dq pm bs -∗
      bytesAt (f .GPR)[7]! pd ds -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      memcpyK E Φ (f .GPR)[4]! ra bs dq dq' pm pd pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
