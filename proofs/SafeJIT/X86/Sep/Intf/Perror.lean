import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.Vfprintf
import SafeJIT.X86.Sep.Intf.Strlen
import SafeJIT.Sep.Model.Errno

/-! The interface of `SafeJIT.X86.Sep.Perror`, as on RV64 (`SafeJIT.Sep.Intf.Perror`).

`perror(s)` writes `"s: "` (unless `s` is empty), then the message for `errno` (from the
`CSWTCH.26` table, or `"Unknown error %d\n"` via `fprintf`) and a newline to `stderr`, flushing it
if it is unbuffered.  The rodata it reads is the persistent `perrRo`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `CSWTCH.26`: the message pointers for `errno` `2 … 40` (`0` for none). -/
def perrTbl : List Byte :=
  [61, 133, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   87, 133, 65, 0, 0, 0, 0, 0, 111, 133, 65, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 130, 133, 65, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 208, 139, 65, 0, 0, 0, 0, 0,
   150, 133, 65, 0, 0, 0, 0, 0, 173, 133, 65, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   191, 133, 65, 0, 0, 0, 0, 0, 207, 133, 65, 0, 0, 0, 0, 0,
   222, 133, 65, 0, 0, 0, 0, 0, 239, 133, 65, 0, 0, 0, 0, 0,
   13, 134, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   33, 134, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   63, 134, 65, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   248, 139, 65, 0, 0, 0, 0, 0]
/-- `"Unknown error %d\n"` and the first block of messages (`.rodata + 0x52b`). -/
def perrA : List Byte :=
  [85, 110, 107, 110, 111, 119, 110, 32, 101, 114, 114, 111, 114, 32, 37, 100, 10, 0, 78, 111, 32,
   115, 117, 99, 104, 32, 102, 105, 108, 101, 32, 111, 114, 32, 100, 105, 114, 101, 99, 116, 111,
   114, 121, 0, 73, 110, 116, 101, 114, 114, 117, 112, 116, 101, 100, 32, 115, 121, 115, 116, 101,
   109, 32, 99, 97, 108, 108, 0, 73, 110, 112, 117, 116, 47, 111, 117, 116, 112, 117, 116, 32, 101,
   114, 114, 111, 114, 0, 66, 97, 100, 32, 102, 105, 108, 101, 32, 100, 101, 115, 99, 114, 105,
   112, 116, 111, 114, 0, 67, 97, 110, 110, 111, 116, 32, 97, 108, 108, 111, 99, 97, 116, 101, 32,
   109, 101, 109, 111, 114, 121, 0, 80, 101, 114, 109, 105, 115, 115, 105, 111, 110, 32, 100, 101,
   110, 105, 101, 100, 0, 78, 111, 116, 32, 97, 32, 100, 105, 114, 101, 99, 116, 111, 114, 121, 0,
   73, 115, 32, 97, 32, 100, 105, 114, 101, 99, 116, 111, 114, 121, 0, 73, 110, 118, 97, 108, 105,
   100, 32, 97, 114, 103, 117, 109, 101, 110, 116, 0, 84, 111, 111, 32, 109, 97, 110, 121, 32, 111,
   112, 101, 110, 32, 102, 105, 108, 101, 115, 32, 105, 110, 32, 115, 121, 115, 116, 101, 109, 0,
   84, 111, 111, 32, 109, 97, 110, 121, 32, 111, 112, 101, 110, 32, 102, 105, 108, 101, 115, 0, 78,
   117, 109, 101, 114, 105, 99, 97, 108, 32, 114, 101, 115, 117, 108, 116, 32, 111, 117, 116, 32,
   111, 102, 32, 114, 97, 110, 103, 101, 0, 70, 105, 108, 101, 32, 110, 97, 109, 101, 32, 116, 111,
   111, 32, 108, 111, 110, 103, 0]
/-- The second block of messages (`.rodata + 0xbd0`). -/
def perrB : List Byte :=
  [82, 101, 115, 111, 117, 114, 99, 101, 32, 116, 101, 109, 112, 111, 114, 97, 114, 105, 108, 121,
   32, 117, 110, 97, 118, 97, 105, 108, 97, 98, 108, 101, 0, 0, 0, 0, 0, 0, 0, 0, 84, 111, 111, 32,
   109, 97, 110, 121, 32, 108, 101, 118, 101, 108, 115, 32, 111, 102, 32, 115, 121, 109, 98, 111,
   108, 105, 99, 32, 108, 105, 110, 107, 115, 0]

/-- `perror`'s read-only data: the message strings, `CSWTCH.26`, `": "` and `"\n"`. -/
abbrev perrRo (pm : Perm) : IP :=
  iprop(bytesQ &rodata+0x52b#64 .discard pm perrA ∗ bytesQ &rodata+0xbd0#64 .discard pm perrB ∗
    bytesQ &CSWTCH_26#64 .discard pm perrTbl ∗ bytesQ &"%s:%d: SyntaxError: "+0x12#64 .discard pm [58, 32] ∗
    bytesQ &"[jit] OSR into %s at pc %d\n"+0x1a#64 .discard pm [10])

/-- What `perror(s)` keeps unchanged: `stderr`, `errno`, the prefix string and `__fmt`'s statics. -/
abbrev pRest (s0 pe : Addr) (dqe dqs : DFrac) (ps : Perm) (s : List Byte) : IP :=
  iprop(ptsN &stderr#64 dqe rwPerm 8 pe ∗ errno ∗ cstrQ s0 dqs ps s ∗ bnAt eBn ∗ anyBytes eDig 780)

/-- `perror(s)` with `stderr = pe`. -/
spec_theorem perror_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {os : OS} {pe : Addr} {dqe dqs : DFrac} {ps : Perm} {s : List Byte} {pm : Perm}
    (hcfg : Cfg f) (hrip : f .RIP = &perror#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1608 ≤ (f .GPR)[4]!.toNat) (hpe : pe ≠ 0)
    (hps : ps.r = true) (hsn : s.length < 2 ^ 64) (hpm : pm.r = true) :
    ⊢ textCode -∗ □ fmtRo pm -∗ □ perrRo pm -∗ slots ((f .GPR)[4]! - 1600) 200 -∗ osIs os -∗
      (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) -∗ pRest (f .GPR)[7]! pe dqe dqs ps s -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(∃ os', ⌜SameFds os os'⌝ ∗
        slots ((f .GPR)[4]! - 1600) 200 ∗ osIs os' ∗ (∃ fd u af pos, ⌜OutFd os fd⌝ ∗ fileAt pe fd u af pos) ∗
        pRest (f .GPR)[7]! pe dqe dqs ps s)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
