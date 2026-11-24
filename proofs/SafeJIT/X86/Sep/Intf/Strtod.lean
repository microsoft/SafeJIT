import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Call
import SafeJIT.X86.Sep.Layout
import SafeJIT.Sep.Model.Errno
import SafeJIT.Sep.Model.Strtol
import SafeJIT.Sep.Model.Bignum

/-! The interface of `SafeJIT.X86.Sep.Strtod`, as on RV64 (`strtod_spec` in
`SafeJIT.Sep.Intf.Strtod`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `strtod`'s read-only data: `"Infinity"` (the tail of the string `"-Infinity"`). -/
abbrev sdRo (pm : Perm) : IP :=
  bytesQ &"-Infinity"+0x1#64 .discard pm [73, 110, 102, 105, 110, 105, 116, 121]

/-- `strtod(s, end)`: parses the C string `str` at RDI, stores the end pointer through
`end` (RSI, optional), and uses the static buffers `dig`, `num` and `den` and `errno`. -/
spec_theorem strtod_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {dq : DFrac} {ps pm : Perm} {str ds : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &strtod#64) (hpr' : pm'.r = true) (hr : ps.r = true)
    (hpm : pm.r = true) (hl : ds.length = 801) :
    ⊢ textCode -∗ □ sdRo pm -∗ slots ((f .GPR)[4]! - 80) 10 -∗
      bytesQ (f .GPR)[7]! dq ps (str ++ [0]) -∗ endOut (f .GPR)[6]! -∗ errno -∗
      bytesAt &dig#64 rwPerm ds -∗ bnAt &num#64 -∗ bnAt &den#64 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(slots ((f .GPR)[4]! - 80) 10 ∗
        bytesQ (f .GPR)[7]! dq ps (str ++ [0]) ∗ endIn (f .GPR)[6]! (f .GPR)[7]! str.length ∗
        errno ∗ (∃ ds', ⌜ds'.length = 801⌝ ∗ bytesAt &dig#64 rwPerm ds') ∗
        bnAt &num#64 ∗ bnAt &den#64)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
