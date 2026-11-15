import SafeJIT.Holds
import SafeJITX86.Sep.Rules

/-! The interface of `SafeJITX86.Sep.Strcmp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `strcmp`, `0x410790`–`0x4107ce`. -/
def strcmpCode : List Byte :=
  [0x0f, 0xb6, 0x17, 0x31, 0xc0, 0x84, 0xd2, 0x75, 0x13, 0xeb, 0x2e, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x48, 0x83, 0xc0, 0x01, 0x0f, 0xb6, 0x14, 0x07, 0x84, 0xd2, 0x74, 0x14, 0x0f, 0xb6, 0x0c, 0x06,
   0x38, 0xd1, 0x74, 0xec, 0x0f, 0xb6, 0xc2, 0x29, 0xc8, 0xc3, 0x66, 0x0f, 0x1f, 0x44, 0x00, 0x00,
   0x0f, 0xb6, 0x0c, 0x06, 0x31, 0xc0, 0x29, 0xc8, 0xc3, 0x0f, 0xb6, 0x0e, 0xeb, 0xe9]

variable [G : EngineGS]

/-- `strcmp`'s continuation: at `ra` with RAX zero only if the strings are equal, RSP
popped, RCX and RDX clobbered. -/
abbrev strcmpK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r0 r1 r2 : BitVec 64,
      f' .GPR = (((Gr.set! 0 r0).set! 1 r1).set! 2 r2).set! 4 (sp + 8) ∧ (r0 = 0 → sa = sb)⌝ -∗
    bytesQ Gr[7]! dqa pa (sa ++ [0]) -∗ bytesQ Gr[6]! dqb pb (sb ++ [0]) -∗
    bytesQ sp dq' pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`strcmp`.** Called with the C strings `sa` at RDI and `sb` at RSI (`bytesQ`, any
fraction, readable) and the return address `ra` on the stack, `strcmp` returns to `ra`
with RAX zero only if `sa = sb`, RSP popped, RCX and RDX clobbered, and the other
general-purpose registers unchanged. -/
spec_theorem strcmp_spec {E : CoPset} {Φ : Byte → IP} {sa sb : List Byte} {ra : Addr}
    {dqa dqb dq' : DFrac} {pa pb pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410790#64)
    (h0a : (0 : Byte) ∉ sa) (h0b : (0 : Byte) ∉ sb)
    (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x410790#64 strcmpCode -∗ bytesQ (f .GPR)[7]! dqa pa (sa ++ [0]) -∗
      bytesQ (f .GPR)[6]! dqb pb (sb ++ [0]) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      strcmpK E Φ (f .GPR)[4]! ra sa sb dqa dqb dq' pa pb pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
