import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Call
import SafeJIT.X86.Sep.Layout
import SafeJIT.Sep.Model.Errno
import SafeJIT.Sep.Model.Strtol

/-! The interface of `SafeJIT.X86.Sep.Strtol`, as on RV64 (`SafeJIT.Sep.Intf.Strtol`):
`parse_int` (not inlined on x86) and its wrappers `strtoull`, `strtol` and `atoi`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `parse_int(s, end, base, neg, max, ovf)`: parses the C string `str` at RDI, stores
the end pointer through `end` (RSI, optional), and the sign and overflow flags through
`neg` (RCX) and `ovf` (R9). -/
spec_theorem parse_int_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {dq : DFrac} {ps : Perm} {str : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &parse_int#64) (hpr' : pm'.r = true) (hr : ps.r = true) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 24) 3 -∗ errno -∗ endOut (f .GPR)[6]! -∗
      word4 (f .GPR)[1]! -∗ word4 (f .GPR)[9]! -∗ bytesQ (f .GPR)[7]! dq ps (str ++ [0]) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(slots ((f .GPR)[4]! - 24) 3 ∗
        errno ∗ endIn (f .GPR)[6]! (f .GPR)[7]! str.length ∗ word4 (f .GPR)[1]! ∗
        word4 (f .GPR)[9]! ∗ bytesQ (f .GPR)[7]! dq ps (str ++ [0]))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `strtoull(s, end, base)`: `parse_int` with `*neg`/`*ovf` in its frame. -/
spec_theorem strtoull_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {dq : DFrac} {ps : Perm} {str : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &strtoull#64) (hpr' : pm'.r = true) (hr : ps.r = true) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 48) 6 -∗ errno -∗ endOut (f .GPR)[6]! -∗
      bytesQ (f .GPR)[7]! dq ps (str ++ [0]) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(slots ((f .GPR)[4]! - 48) 6 ∗
        errno ∗ endIn (f .GPR)[6]! (f .GPR)[7]! str.length ∗ bytesQ (f .GPR)[7]! dq ps (str ++ [0]))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `strtol(s, end, base)`: `parse_int` with `*neg`/`*ovf` in its frame. -/
spec_theorem strtol_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {dq : DFrac} {ps : Perm} {str : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &strtol#64) (hpr' : pm'.r = true) (hr : ps.r = true) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 48) 6 -∗ errno -∗ endOut (f .GPR)[6]! -∗
      bytesQ (f .GPR)[7]! dq ps (str ++ [0]) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(slots ((f .GPR)[4]! - 48) 6 ∗
        errno ∗ endIn (f .GPR)[6]! (f .GPR)[7]! str.length ∗ bytesQ (f .GPR)[7]! dq ps (str ++ [0]))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `atoi(s)`: `parse_int(s, NULL, 10, ...)` with `*neg`/`*ovf` in its frame. -/
spec_theorem atoi_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {dq : DFrac} {ps : Perm} {str : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &atoi#64) (hpr' : pm'.r = true) (hr : ps.r = true) :
    ⊢ textCode -∗ slots ((f .GPR)[4]! - 48) 6 -∗ errno -∗
      bytesQ (f .GPR)[7]! dq ps (str ++ [0]) -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(slots ((f .GPR)[4]! - 48) 6 ∗
        errno ∗ bytesQ (f .GPR)[7]! dq ps (str ++ [0]))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
