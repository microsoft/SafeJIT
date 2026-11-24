import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Text

/-! The interface of `SafeJIT.X86.Sep.StrncmpZ`: `strncmp` with the stronger result `RAX[31:0] = 0`
only if the strings agree (callers test `%eax`), for `to_number`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `strncmp`'s continuation: at `ra` with EAX zero only if the strings agree on their
first `n` bytes, RSP popped, RCX and R8 clobbered. -/
abbrev strncmpZK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r0 r1 r8 : BitVec 64,
      f' .GPR = (((Gr.set! 0 r0).set! 1 r1).set! 8 r8).set! 4 (sp + 8) ∧
      (r0.setWidth 32 = 0 → sa.take n = sb.take n)⌝ -∗
    bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗ bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗
    bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`strncmp`.** Called with the C strings `sa` at RDI and `sb` at RSI (`bytesQ`, any
fraction, readable), the bound `n` in RDX and the return address `ra` on the stack,
`strncmp` returns to `ra` with EAX zero only if `sa.take n = sb.take n`, RSP popped, RCX and
R8 clobbered, and the other general-purpose registers unchanged. -/
spec_theorem strncmpz_spec {E : CoPset} {Φ : Byte → IP} {sa sb : List Byte} {ra : Addr} {n : Nat}
    {dqa dqb dq' : DFrac} {pa pb pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = &strncmp#64)
    (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb) (hn : (f .GPR)[2]!.toNat = n)
    (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesQ (f .GPR)[7]! dqa pa (sa ++ [0]) -∗
      bytesQ (f .GPR)[6]! dqb pb (sb ++ [0]) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      strncmpZK E Φ (f .GPR)[4]! ra n sa sb dqa dqb dq' pa pb pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
