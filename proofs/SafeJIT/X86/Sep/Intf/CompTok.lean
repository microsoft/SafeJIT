import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompLex
import SafeJIT.Sep.Model.CompTok

/-! The interface of `SafeJIT.X86.Sep.CompTok`, as on RV64 (`SafeJIT.Sep.Intf.CompTok`):
`accept(c, s)` and `expect(c, s)`.  (`advance` is inlined into both on x86.) -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The parser's token state at the compiler `c`: the lexer and the `cur`/`next` tokens. -/
def cTkX (c src : Addr) (bs : List Byte) : IP :=
  iprop(∃ o ln t1 t2, lxAt c src bs o ln ∗ tokAtX (c + 32#64) src bs t1 ∗ tokAtX (c + 80#64) src bs t2)

theorem cTkX_eq {c src : Addr} {bs : List Byte} : cTkX c src bs ⊣⊢
    ∃ o ln t1 t2, lxAt c src bs o ln ∗ tokAtX (c + 32#64) src bs t1 ∗ tokAtX (c + 80#64) src bs t2 :=
  .rfl

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- **`accept(c, s)`** (`0x402180`, `c` in RDI, `s` in RSI): if `cur` is the punctuator or
identifier `s`, advance (`cur = next; next = lex(c)`) and return 1, else return 0. -/
spec_theorem accept_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {p : Perm}
    {s : List Byte} (hcfg : Cfg f) (hrip : f .RIP = &accept#64) (hpr' : pm'.r = true)
    (hp : p.r = true) (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1976 ≤ (f .GPR)[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ cstrQ (f .GPR)[6]! .discard p s -∗ slots ((f .GPR)[4]! - 1968) 246 -∗ rtWorld -∗
      cpVarsF fa -∗ cTkX (f .GPR)[7]! src bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(slots ((f .GPR)[4]! - 1968) 246 ∗
        rtWorld ∗ cpVarsF fa ∗ cTkX (f .GPR)[7]! src bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- **`expect(c, s)`** (`0x402330`): `cur` must be the punctuator or identifier `s` (else
`syntax_error("expected '%s' but got '%.*s'", …)`); advance. -/
spec_theorem expect_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {p : Perm}
    {s : List Byte} (hcfg : Cfg f) (hrip : f .RIP = &expect#64) (hpr' : pm'.r = true)
    (hp : p.r = true) (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1976 ≤ (f .GPR)[4]!.toNat)
    (hbs : bs.length ≤ 2 ^ 30) (hs0 : (f .GPR)[6]! ≠ 0) (hsl32 : s.length < 2 ^ 32)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      □ cstrQ (f .GPR)[6]! .discard p s -∗ slots ((f .GPR)[4]! - 1968) 246 -∗ rtWorld -∗
      cpVarsF fa -∗ cTkX (f .GPR)[7]! src bs -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(slots ((f .GPR)[4]! - 1968) 246 ∗
        rtWorld ∗ cpVarsF fa ∗ cTkX (f .GPR)[7]! src bs)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
