import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompLv
import SafeJIT.X86.Sep.Intf.CompPop
import SafeJIT.X86.Sep.Intf.CompOps
import SafeJIT.Sep.Model.CompInc

/-! The interface of `SafeJIT.X86.Sep.CompInc`, as on RV64 (`SafeJIT.Sep.Intf.CompInc`):
`increment(c, lv, inc, prefix)`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- **`increment(c, lv, inc, prefix)`** (`0x4024d0`): `c` in RDI, the lvalue of kind `kd` and
index `i` in RSI, `inc = b` in DL and `prefix = pre` in CL.  A syntax error if `kd = 0`;
otherwise it emits `incr e kd i b pre`. -/
spec_theorem increment_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {e : Em} {opn : List (Nat × Nat)}
    {kd : BitVec 32} {i b : Nat} {pre : Bool}
    (hcfg : Cfg f) (hrip : f .RIP = &increment#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1984 ≤ (f .GPR)[4]!.toNat)
    (hk : (f .GPR)[6]!.extractLsb' 0 32 = kd) (hi : (f .GPR)[6]!.extractLsb' 32 32 = BitVec.ofNat 32 i)
    (hi16 : i < 2 ^ 16) (hk4 : kd = 0#32 ∨ kd = 1#32 ∨ kd = 2#32 ∨ kd = 3#32 ∨ kd = 4#32)
    (hb : b ≤ 1) (h2 : (f .GPR)[2]!.setWidth 8 = BitVec.ofNat 8 b)
    (h1 : (f .GPR)[1]!.setWidth 8 = if pre then 1#8 else 0#8)
    (hI : e.Inv opn) (hl : kd = 1#32 → i < e.nlocals) (hg : kd = 2#32 → i < 4096)
    (h3 : kd = 3#32 → 2 ≤ e.sp) (h4 : kd = 4#32 → 1 ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ lvPN kd i -∗ cpVarsF fa -∗ slots ((f .GPR)[4]! - 1976) 247 -∗
      rtWorld -∗ ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗ lvCs s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        ⌜kd ≠ 0#32 ∧ IncB e kd i b pre⌝ ∗ slots ((f .GPR)[4]! - 1976) 247 ∗ rtWorld ∗ cpVarsF fa ∗
        ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗ emAt s (incr e kd i b pre) ∗
        lvCs s (incr e kd i b pre))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
