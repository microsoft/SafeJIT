import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.Sep.Model.CompOps
import SafeJIT.Sep.Model.CompConst

/-! The interface of `SafeJIT.X86.Sep.CompProp`, as on RV64 (`SafeJIT.Sep.Intf.CompProp`):
`emit_prop`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `emit_prop(c, op, nm)` (`0x401c20`): `op` with a fresh inline cache for the property `nm`; a
syntax error if the function already has `65535` of them. -/
spec_theorem emit_prop_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {s : Addr} {e : Em} {nm op : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &emit_prop#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1920 ≤ (f .GPR)[4]!.toNat)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 nm)
    (hop : op < 256) (hpo : cPops op ≤ e.sp) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ propName nm -∗ icTab s e.nics -∗ cpVarsF fa -∗
      slots ((f .GPR)[4]! - 1912) 239 -∗ rtWorld -∗
      ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s -∗ emAt s e -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(
        ⌜e.sp - cPops op + cPushes op ≤ 30000⌝ ∗ slots ((f .GPR)[4]! - 1912) 239 ∗ rtWorld ∗ cpVarsF fa ∗
        ptsN ((f .GPR)[7]! + 128#64) (.own 1) rwPerm 8 s ∗ icTab s (e.nics + 1) ∗
        emAt s ({ e with nics := e.nics + 1 }.emitIns op (cPops op) (cPushes op) (Em.u16b e.nics)))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
