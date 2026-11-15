import SafeJIT.Holds
import SafeJITX86.Sep.Rules

/-! The interface of `SafeJITX86.Sep.Memset`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `memset`, `0x4106d0`–`0x410712`. -/
def memsetCode : List Byte :=
  [0x48, 0x89, 0xf8, 0x48, 0x89, 0xf9, 0x48, 0x8d, 0x3c, 0x3a, 0x41, 0x89, 0xf0, 0x48, 0x85, 0xd2,
   0x74, 0x2e, 0x48, 0x89, 0xfa, 0x48, 0x29, 0xc2, 0x83, 0xe2, 0x01, 0x74, 0x13, 0x48, 0x8d, 0x48,
   0x01, 0x40, 0x88, 0x30, 0x48, 0x39, 0xf9, 0x74, 0x18, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x44, 0x88, 0x01, 0x48, 0x83, 0xc1, 0x02, 0x44, 0x88, 0x41, 0xff, 0x48, 0x39, 0xf9, 0x75, 0xf0,
   0xc3, 0xc3]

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
    {pd pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4106d0#64)
    (hlen : (f .GPR)[2]!.toNat = bs.length) (hpd : pd.r = true ∧ pd.w = true)
    (hpr' : pm'.r = true) :
    ⊢ codeAt 0x4106d0#64 memsetCode -∗ bytesAt (f .GPR)[7]! pd bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      memsetK E Φ (f .GPR)[4]! ra bs.length dq' pd pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
