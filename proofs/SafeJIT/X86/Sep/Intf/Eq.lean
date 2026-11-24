import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Call
import SafeJIT.X86.Sep.Layout
import SafeJIT.Sep.Model.Eq

/-! The interface of `SafeJIT.X86.Sep.Eq`: `strict_eq`, as on RV64 (`SafeJIT.Sep.Intf.Eq`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [J : SafeJIT.Sep.JitModel]

/-- `strict_eq(a, b)` (in RDI, RSI) for valid values: returns a boolean in AL (the upper bits
of RAX are unspecified), only reading the heap. -/
spec_theorem strict_eq_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = &strict_eq#64) (hpr' : pm'.r = true) :
    ⊢ textCode -∗ □ valOk (f .GPR)[7]! -∗ □ valOk (f .GPR)[6]! -∗ heapInv -∗
      slots ((f .GPR)[4]! - 16) 2 -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜(f' .GPR)[0]!.setWidth 8 = 0#8 ∨ (f' .GPR)[0]!.setWidth 8 = 1#8⌝ ∗ heapInv ∗
        slots ((f .GPR)[4]! - 16) 2)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end SafeJIT.X86.Sep
