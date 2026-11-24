import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Call
import SafeJIT.Sep.Model.CompTokIs

/-! The interface of `SafeJIT.X86.Sep.CompTokIs`, as on RV64 (`SafeJIT.Sep.Intf.CompTokIs`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- `tok_is(t, s)` (`t` in RDI, `s` in RSI): only reads the token, its source and `s`; the
answer is unconstrained. -/
spec_theorem tok_is_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {src : Addr} {bs : List Byte} {t : Tok} {p : Perm} {s : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &tok_is#64) (hpr' : pm'.r = true) (hp : p.r = true) :
    ⊢ textCode -∗ □ cstrQ src .discard rwPerm bs -∗ □ cstrQ (f .GPR)[6]! .discard p s -∗
      tokAt (f .GPR)[7]! src bs t -∗ slots ((f .GPR)[4]! - 32) 4 -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        tokAt (f .GPR)[7]! src bs t ∗ slots ((f .GPR)[4]! - 32) 4)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
