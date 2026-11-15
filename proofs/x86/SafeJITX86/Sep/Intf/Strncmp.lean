import SafeJIT.Holds
import SafeJITX86.Sep.Rules

/-! The interface of `SafeJITX86.Sep.Strncmp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `strncmp`, `0x4107d0`–`0x41080b`. -/
def strncmpCode : List Byte :=
  [0x48, 0x85, 0xd2, 0x74, 0x33, 0x31, 0xc0, 0xeb, 0x14, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x84, 0xc9, 0x74, 0x24, 0x48, 0x83, 0xc0, 0x01, 0x48, 0x39, 0xc2, 0x74, 0x1b, 0x0f, 0xb6, 0x0c,
   0x07, 0x44, 0x0f, 0xb6, 0x04, 0x06, 0x44, 0x38, 0xc1, 0x74, 0xe5, 0x0f, 0xb6, 0xc1, 0x44, 0x29,
   0xc0, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x31, 0xc0, 0xc3]

variable [G : EngineGS]

/-- `strncmp`'s continuation: at `ra` with RAX zero only if the strings agree on their
first `n` bytes, RSP popped, RCX and R8 clobbered. -/
abbrev strncmpK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r0 r1 r8 : BitVec 64,
      f' .GPR = (((Gr.set! 0 r0).set! 1 r1).set! 8 r8).set! 4 (sp + 8) ∧
      (r0 = 0 → sa.take n = sb.take n)⌝ -∗
    bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗ bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗
    bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`strncmp`.** Called with the C strings `sa` at RDI and `sb` at RSI (`bytesQ`, any
fraction, readable), the bound `n` in RDX and the return address `ra` on the stack,
`strncmp` returns to `ra` with RAX zero only if `sa.take n = sb.take n`, RSP popped, RCX and
R8 clobbered, and the other general-purpose registers unchanged. -/
spec_theorem strncmp_spec {E : CoPset} {Φ : Byte → IP} {sa sb : List Byte} {ra : Addr} {n : Nat}
    {dqa dqb dq' : DFrac} {pa pb pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x4107d0#64)
    (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb) (hn : (f .GPR)[2]!.toNat = n)
    (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x4107d0#64 strncmpCode -∗ bytesQ (f .GPR)[7]! dqa pa (sa ++ [0]) -∗
      bytesQ (f .GPR)[6]! dqb pb (sb ++ [0]) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      strncmpK E Φ (f .GPR)[4]! ra n sa sb dqa dqb dq' pa pb pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
