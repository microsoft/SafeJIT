import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompTok
import SafeJIT.X86.Sep.Intf.PropIndex

/-! The interface of `SafeJIT.X86.Sep.CompPropName`, as on RV64
(`SafeJIT.Sep.Intf.CompPropName`): `prop_name(c)`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- **`prop_name(c)`** (`0x401d70`, `c` in RDI): if `cur` is an identifier, intern its name,
advance and return (in RAX) the property index `i`; otherwise a syntax error. -/
spec_theorem prop_name_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &prop_name#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1976 ≤ (f .GPR)[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots ((f .GPR)[4]! - 1968) 246 -∗ rtWorld -∗ propsInv -∗ cpVarsF fa -∗
      cTkX (f .GPR)[7]! src bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ i : Nat,
        ⌜(f' .GPR)[0]! = BitVec.ofNat 64 i⌝ ∗ □ propName i ∗ slots ((f .GPR)[4]! - 1968) 246 ∗
        rtWorld ∗ propsInv ∗ cpVarsF fa ∗ cTkX (f .GPR)[7]! src bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
