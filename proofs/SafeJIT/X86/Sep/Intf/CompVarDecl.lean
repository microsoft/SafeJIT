import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompParse
import SafeJIT.Sep.Model.CompVarDecl

/-! The interface of `SafeJIT.X86.Sep.CompVarDecl`, as on RV64 (`SafeJIT.Sep.Intf.CompVarDecl`):
`var_declaration`, with x86's own stack measure `vdS`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

/-- The words of stack (below the return address) `var_declaration` needs at nesting `n`: its
frame (11 words) and `parse_prec_inner`'s at nesting `n + 1` (or `expect_ident`'s). -/
def vdS (n : Nat) : Nat := ppS (n + 1) + 16

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `var_declaration(c, is_var)` (`0x4038d0`, `c` in RDI, `is_var` in SIL) at nesting
`n ≤ 1000`: it parses a comma-separated list of declarators, declaring each name (a local in a
function, a global at top level) and emitting code for the initializers. -/
spec_theorem vd_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
    {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat} {tb : BitVec 8}
    (hcfg : Cfg f) (hrip : f .RIP = &var_declaration#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * vdS n + 8 ≤ (f .GPR)[4]!.toNat)
    (hn : n ≤ 1000) (hI : e.Inv opn) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * vdS n)) (vdS n) -∗ rtWorld -∗ globalsInv -∗
      cpVarsF fa -∗ pStX (f .GPR)[7]! src bs s e ls -∗ nestAt (f .GPR)[7]! n -∗ tlAt s tb -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * vdS n)) (vdS n) ∗
        ∃ e' ls', ⌜StOk e e' opn ∧ ls <+: ls'⌝ ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗
          pStX (f .GPR)[7]! src bs s e' ls' ∗ nestAt (f .GPR)[7]! n ∗ tlAt s tb)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
