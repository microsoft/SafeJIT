import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.Sep.Model.CompConst

/-! The interface of `SafeJIT.X86.Sep.CompConst`, as on RV64 (`SafeJIT.Sep.Intf.CompConst`):
`emit_const`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `emit_const(c, val)` (`0x401f20`): `CONST` with the index of `val` (RSI) in the constant
table, adding it if new; framing the inline caches. -/
spec_theorem emit_const_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {e : Em} {cs : List (BitVec 64)}
    (hcfg : Cfg f) (hrip : f .RIP = &emit_const#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1912 ≤ (f .GPR)[4]!.toNat) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ valOk (f .GPR)[6]! -∗ csAt s cs e.nics -∗ cpVarsF fa -∗
      slots ((f .GPR)[4]! - 1904) 238 -∗ rtWorld -∗
      ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜e.sp + 1 ≤ 30000⌝ ∗ slots ((f .GPR)[4]! - 1904) 238 ∗ rtWorld ∗ cpVarsF fa ∗
        ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗ csAt s (addC cs (f .GPR)[6]!) e.nics ∗
        emAt s ({ e with nconsts := (addC cs (f .GPR)[6]!).length }.emitIns Op.CONST 0 1
          (Em.u16b (cs.idxOf (f .GPR)[6]!))))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
