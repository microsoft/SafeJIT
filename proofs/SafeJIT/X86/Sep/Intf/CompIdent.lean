import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompTok
import SafeJIT.Sep.Model.CompIdent

/-! The interface of `SafeJIT.X86.Sep.CompIdent`, as on RV64 (`SafeJIT.Sep.Intf.CompIdent`):
`expect_ident(c)`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- **`expect_ident(c)`** (`0x401e20`, `c` in RDI): if `cur` is an identifier but not a keyword,
advance and return (in RAX) a fresh (leaked, read-only) copy `nm` of its name; otherwise a syntax
error. -/
spec_theorem expect_ident_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = &expect_ident#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1992 ≤ (f .GPR)[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots ((f .GPR)[4]! - 1984) 248 -∗ rtWorld -∗ cpVarsF fa -∗ cTkX (f .GPR)[7]! src bs -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ nm : List Byte,
        ⌜nm.length ≤ bs.length ∧ (f' .GPR)[0]! ≠ 0⌝ ∗ cstrQ (f' .GPR)[0]! .discard rwPerm nm ∗
        slots ((f .GPR)[4]! - 1984) 248 ∗ rtWorld ∗ cpVarsF fa ∗ cTkX (f .GPR)[7]! src bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
