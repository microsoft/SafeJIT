import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Call
import SafeJIT.Sep.Model.String

/-! The interface of `SafeJIT.X86.Sep.Strcpy`, as on RV64 (`strcpy_spec` in
`SafeJIT.Sep.Intf.String`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `strcpy(dst, src)`: copies the C string `s` at RSI to `dst` (RDI), which has room for
`s` and its terminator, and returns `dst`. -/
spec_theorem strcpy_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {dq : DFrac} {ps pd : Perm} {s ds : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &strcpy#64) (hpr' : pm'.r = true) (hsr : ps.r = true)
    (hdr : pd.r = true) (hdw : pd.w = true) (hl : ds.length = s.length + 1) :
    ⊢ textCode -∗ cstrQ (f .GPR)[6]! dq ps s -∗ bytesAt (f .GPR)[7]! pd ds -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(⌜(f' .GPR)[0]! = (f .GPR)[7]!⌝ ∗
        cstrQ (f .GPR)[6]! dq ps s ∗ bytesAt (f .GPR)[7]! pd (s ++ [0]))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
