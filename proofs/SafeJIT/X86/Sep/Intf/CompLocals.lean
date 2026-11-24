import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompState
import SafeJIT.Sep.Model.CompLocals

/-! The interface of `SafeJIT.X86.Sep.CompLocals`, as on RV64 (`SafeJIT.Sep.Intf.CompLocals`):
`declare_local`, the IPA clone `declare_local.isra.0(fs, name)`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `declare_local.isra.0(fs, name)` (`0x401930`, `fs` in RDI, `name` in RSI): a new local in the
next slot, returned in EAX; a syntax error if there are too many. -/
spec_theorem declare_local_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {ls : List Loc} {nl : Nat} {name : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &declare_local#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1848 ≤ (f .GPR)[4]!.toNat) (hn : name.length < 2 ^ 31) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ (f .GPR)[6]! .discard rwPerm name -∗ cpVarsF fa -∗
      slots ((f .GPR)[4]! - 1840) 230 -∗ rtWorld -∗ lcAt (f .GPR)[7]! ls nl -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ d,
        ⌜(f' .GPR)[0]! = BitVec.ofNat 64 nl⌝ ∗ slots ((f .GPR)[4]! - 1840) 230 ∗ rtWorld ∗ cpVarsF fa ∗
        lcAt (f .GPR)[7]! (ls ++ [⟨(f .GPR)[6]!, name, nl, d⟩]) (nl + 1))) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
