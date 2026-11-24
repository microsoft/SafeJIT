import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Text

/-! The interface of `SafeJIT.X86.Sep.Strcmp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `strcmp`'s continuation: at `ra` with EAX zero only if the strings are equal, RSP
popped, RCX and RDX clobbered. -/
abbrev strcmpK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r0 r1 r2 : BitVec 64,
      f' .GPR = (((Gr.set! 0 r0).set! 1 r1).set! 2 r2).set! 4 (sp + 8) ∧
        (r0.setWidth 32 = 0 → sa = sb)⌝ -∗
    bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗ bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗
    bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`strcmp`.** Called with the C strings `sa` at RDI and `sb` at RSI (`bytesQ`, any
fraction, readable) and the return address `ra` on the stack, `strcmp` returns to `ra`
with EAX (the low half of RAX) zero only if `sa = sb`, RSP popped, RCX and RDX clobbered, and the other
general-purpose registers unchanged. -/
spec_theorem strcmp_spec {E : CoPset} {Φ : Byte → IP} {sa sb : List Byte} {ra : Addr}
    {dqa dqb dq' : DFrac} {pa pb pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = &strcmp#64)
    (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb)
    (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesQ (f .GPR)[7]! dqa pa (sa ++ [0]) -∗
      bytesQ (f .GPR)[6]! dqb pb (sb ++ [0]) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      strcmpK E Φ (f .GPR)[4]! ra sa sb dqa dqb dq' pa pb pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
