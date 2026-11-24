import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Call

/-! The interface of `SafeJIT.X86.Sep.Math`: the pure `double` functions, as on RV64
(`SafeJIT.Sep.Intf.Math`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- `sqrt(x)`. -/
spec_theorem sqrt_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &sqrt#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => emp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `trunc(x)`. -/
spec_theorem trunc_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &trunc#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => emp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `floor(x)`. -/
spec_theorem floor_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &floor#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => emp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `fmod(x, y)`; reads one constant from `.rodata`. -/
spec_theorem fmod_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &fmod#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ roWord 0x419510#64 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => emp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- `__make_double(m, e, neg)`: `strtod`'s rounding helper. -/
spec_theorem make_double_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    (hcfg : Cfg f) (hrip : f .RIP = &__make_double#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => emp) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
