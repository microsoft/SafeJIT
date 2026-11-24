import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompErr
import SafeJIT.X86.Sep.Intf.Strtod
import SafeJIT.X86.Sep.Intf.Strtol
import SafeJIT.X86.Sep.Intf.Runtime
import SafeJIT.Sep.Model.CompLexD

/-! The interface of `SafeJIT.X86.Sep.CompLex`, as on RV64 (`SafeJIT.Sep.Intf.CompLexD`): the lexer
`lex(t, l)`.

On x86 `lex` writes a token's 4-byte fields (`kind`, `len`, `line`, `slen`) with 4-byte stores and
leaves the padding after `kind` and `slen` alone, so its tokens are `tokAtX` (the fields of the
shared `Tok`, padding unknown) rather than RV's `tokAt` (six full words). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The `Token` (48 bytes) at `a` as x86 code writes it: `kind` (4 bytes, then 4 bytes of
padding), the text `src + off`, `len` and `line` (4 bytes each), `num`, `str`, `slen` (4 bytes,
then padding), and for string literals the decoded bytes `sb` (kept forever) at `str`. -/
def tokAtX (a src : Addr) (bs : List Byte) (t : Tok) : IP :=
  iprop(⌜t.off + t.len ≤ bs.length ∧ t.sb.length ≤ bs.length⌝ ∗
    ptsN a (.own 1) rwPerm 4 t.kind ∗ word4 (a + 4#64) ∗
    ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
    ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) ∗
    ptsN (a + 20#64) (.own 1) rwPerm 4 t.line ∗
    ptsN (a + 24#64) (.own 1) rwPerm 8 t.num ∗ ptsN (a + 32#64) (.own 1) rwPerm 8 t.str ∗
    ptsN (a + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.sb.length) ∗ word4 (a + 44#64) ∗
    (⌜t.kind ≠ 2#32⌝ ∨ □ bytesQ t.str .discard rwPerm (t.sb ++ [0])))

theorem tokAtX_eq {a src : Addr} {bs : List Byte} {t : Tok} : tokAtX a src bs t ⊣⊢
    ⌜t.off + t.len ≤ bs.length ∧ t.sb.length ≤ bs.length⌝ ∗
    ptsN a (.own 1) rwPerm 4 t.kind ∗ word4 (a + 4#64) ∗
    ptsN (a + 8#64) (.own 1) rwPerm 8 (src + BitVec.ofNat 64 t.off) ∗
    ptsN (a + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.len) ∗
    ptsN (a + 20#64) (.own 1) rwPerm 4 t.line ∗
    ptsN (a + 24#64) (.own 1) rwPerm 8 t.num ∗ ptsN (a + 32#64) (.own 1) rwPerm 8 t.str ∗
    ptsN (a + 40#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 t.sb.length) ∗ word4 (a + 44#64) ∗
    (⌜t.kind ≠ 2#32⌝ ∨ □ bytesQ t.str .discard rwPerm (t.sb ++ [0])) := .rfl

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- **`lex(t, l)`** (`0x401430`, `t` in RDI, `l` in RSI): lex the next token of the source `bs`
at `src`, from the lexer's position `src + o`, into `t`; return `t`.  Errors (an unexpected
character, an unterminated string) exit through `syntax_error`. -/
spec_theorem lex_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm} {f : Regs}
    {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {o : Nat} {ln : BitVec 32}
    (hcfg : Cfg f) (hrip : f .RIP = &lex#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 1896 ≤ (f .GPR)[4]!.toNat) (hbs : bs.length ≤ 2 ^ 30) :
    ⊢ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots ((f .GPR)[4]! - 1888) 236 -∗ tokW (f .GPR)[7]! -∗ cpVarsF fa -∗ rtWorld -∗
      lxAt (f .GPR)[6]! src bs o ln -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(⌜(f' .GPR)[0]! = (f .GPR)[7]!⌝ ∗
        slots ((f .GPR)[4]! - 1888) 236 ∗ cpVarsF fa ∗ rtWorld ∗
        ∃ o' ln' tk, lxAt (f .GPR)[6]! src bs o' ln' ∗ tokAtX (f .GPR)[7]! src bs tk)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
