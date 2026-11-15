import SafeJIT.Holds
import SafeJITX86.Sep.Rules

/-! The interface of `SafeJITX86.Sep.Memcmp`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The bytes of `memcmp`, `0x410720`–`0x410753`. -/
def memcmpCode : List Byte :=
  [0x48, 0x85, 0xd2, 0x74, 0x2b, 0x31, 0xc0, 0xeb, 0x10, 0x0f, 0x1f, 0x80, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xc0, 0x01, 0x48, 0x39, 0xc2, 0x74, 0x17, 0x0f, 0xb6, 0x0c, 0x06, 0x38, 0x0c, 0x07,
   0x74, 0xee, 0x19, 0xc0, 0x83, 0xc8, 0x01, 0xc3, 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x31, 0xc0, 0xc3]

variable [G : EngineGS]

/-- `memcmp`'s continuation: at `ra` with RAX zero only if the first `n` bytes agree,
RSP popped and RCX clobbered. -/
abbrev memcmpK (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (n : Nat) (sa sb : List Byte)
    (dqa dqb dq' : DFrac) (pa pb pm' : Perm) (Gr : Vector (BitVec 64) 16) : IP :=
  iprop(∀ f', ⌜Cfg f' ∧ f' .RIP = ra ∧ ∃ r0 r1 : BitVec 64,
      f' .GPR = ((Gr.set! 0 r0).set! 1 r1).set! 4 (sp + 8) ∧ (r0 = 0 → sa.take n = sb.take n)⌝ -∗
    bytesQ Gr[7]! dqa pa sa -∗ bytesQ Gr[6]! dqb pb sb -∗ bytesQ sp dq' pm' (qword ra) -∗
    WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }})

/-- **`memcmp`.** Called with `n` = RDX bytes to compare at RDI (`sa`) and RSI (`sb`),
both readable, and the return address `ra` on the stack, `memcmp` returns to `ra` with
RAX zero only if the first `n` bytes agree, RSP popped, RCX clobbered, and the other
general-purpose registers unchanged. -/
spec_theorem memcmp_spec {E : CoPset} {Φ : Byte → IP} {sa sb : List Byte} {ra : Addr}
    {dqa dqb dq' : DFrac} {pa pb pm' : Perm} {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x410720#64)
    (ha : (f .GPR)[2]!.toNat ≤ sa.length) (hb : (f .GPR)[2]!.toNat ≤ sb.length)
    (hra : pa.r = true) (hrb : pb.r = true) (hpr' : pm'.r = true) :
    ⊢ codeAt 0x410720#64 memcmpCode -∗ bytesQ (f .GPR)[7]! dqa pa sa -∗
      bytesQ (f .GPR)[6]! dqb pb sb -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      memcmpK E Φ (f .GPR)[4]! ra (f .GPR)[2]!.toNat sa sb dqa dqb dq' pa pb pm' (f .GPR) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
