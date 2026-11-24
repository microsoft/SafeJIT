import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompInc
import SafeJIT.X86.Sep.Intf.CompConst
import SafeJIT.X86.Sep.Intf.CompLocals
import SafeJIT.X86.Sep.Intf.Globals
import SafeJIT.X86.Sep.Intf.CompTok
import SafeJIT.Sep.Model.CompParse

/-! The interface of the x86 expression parser: `parse_prec_inner` (`SafeJIT.X86.Sep.CompPPI*`),
`primary_postfix` (`SafeJIT.X86.Sep.CompPP*`), `parse_prec` and `object_literal`
(`SafeJIT.X86.Sep.CompObjLit`), as on RV64 (`SafeJIT.Sep.Intf.CompParse`, `CompPPId`,
`CompPPIEntry`, `CompObjLit`).

The parser state is `pStX`, RV's `pSt` with the x86 tokens `cTkX`.  The stack measure is x86's
own: every recursive call of `parse_prec_inner` raises the nesting `c->nesting` (at most `1000`),
and one nesting level costs at most `parse_prec_inner`'s frame (16 words), `primary_postfix`'s
(16 words), `object_literal`'s (12 words) and `parse_prec`'s (2 words); `ppS n` is the number of
stack words below the return address that `parse_prec_inner` needs at nesting `n`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

/-- The words of stack (below the return address) `parse_prec_inner` needs at nesting `n`: `46`
per nesting level up to `1000` and `245` for the leaves. -/
def ppS (n : Nat) : Nat := 46 * (1001 - n) + 245

theorem ppS_succ {n : Nat} (h : n ≤ 1000) : ppS (n + 1) + 46 = ppS n := by unfold ppS; omega
theorem ppS_ge (n : Nat) : 245 ≤ ppS n := by unfold ppS; omega
theorem ppS_le (n : Nat) : ppS n ≤ 46 * 1001 + 245 := by unfold ppS; omega

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The expression parser's state at the compiler `c`: the tokens, `c->fs = s`, and the
`FnState` at `s` with the emitter `e`, its constants, and the locals `ls` (`e.nlocals` slots). -/
def pStX (c src : Addr) (bs : List Byte) (s : Addr) (e : Em) (ls : List Loc) : IP :=
  iprop(cTkX c src bs ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ emAt s e ∗ lvCs s e ∗
    lcAt s ls e.nlocals)

/-- What `parse_prec_inner`, `parse_prec` and `object_literal` leave besides the stack: an
expression's code (one more value on the stack). -/
def ppiPost (fa c src : Addr) (bs : List Byte) (s : Addr) (e : Em) (opn : List (Nat × Nat))
    (ls : List Loc) (n : Nat) : IP :=
  iprop(∃ e', ⌜ExprOk e e' opn 1⌝ ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ pStX c src bs s e' ls ∗
    nestAt c n)

/-- The specification of `parse_prec_inner(c, prec)` (`0x402e50`, `c` in RDI, `prec` in ESI) at
nesting `n ≤ 1000`: it parses an expression and emits code for it. -/
def PPIX : IP := iprop(□ ∀ (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm)
    (f : Regs) (pm : Perm) (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte) (s : Addr)
    (e : Em) (opn : List (Nat × Nat)) (ls : List Loc) (n prec : Nat),
  ⌜Cfg f ∧ f .RIP = &parse_prec_inner#64 ∧ pm'.r = true ∧ (f .GPR)[4]!.toNat % 16 = 8 ∧
    8 * ppS n + 8 ≤ (f .GPR)[4]!.toNat ∧ (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 prec ∧
    prec ≤ 13 ∧ n ≤ 1000 ∧ e.Inv opn ∧ bs.length ≤ 2 ^ 30 ∧ 0 < src.toNat ∧
    src.toNat + bs.length < 2 ^ 64⌝ -∗
  □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
  slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * ppS n)) (ppS n) -∗ rtWorld -∗ globalsInv -∗
  cpVarsF fa -∗ pStX (f .GPR)[7]! src bs s e ls -∗ nestAt (f .GPR)[7]! n -∗
  bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
  retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
    slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * ppS n)) (ppS n) ∗
    ppiPost fa (f .GPR)[7]! src bs s e opn ls n)) -∗
  WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

instance : Persistent (PPIX (G := G) (J := J) (HG := HG)) := by unfold PPIX; infer_instance

/-- **`parse_prec_inner`** meets its specification. -/
spec_theorem ppi_spec : ⊢ (PPIX : IP)

/-- **`primary_postfix(c)`** (`0x402620`, `c` in RDI) at nesting `n ≤ 1000`: parse a primary
expression with its postfix operators and emit code for it, returning (in RAX) the lvalue it
denotes: kind `kd` in the low and index `i` in the high 32 bits. -/
spec_theorem pp_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
    {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &primary_postfix#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * (ppS n - 16) + 8 ≤ (f .GPR)[4]!.toNat)
    (hn : n ≤ 1000) (hinv : e.Inv opn) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (ppS n - 16))) (ppS n - 16) -∗ rtWorld -∗
      globalsInv -∗ cpVarsF fa -∗ pStX (f .GPR)[7]! src bs s e ls -∗ nestAt (f .GPR)[7]! n -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun f' => iprop(∃ e' kd i,
        ⌜ExprOk e e' opn (lvW kd) ∧ LvOk (f' .GPR)[0]! e' kd i⌝ ∗ □ lvPN kd i ∗
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (ppS n - 16))) (ppS n - 16) ∗ rtWorld ∗
        globalsInv ∗ cpVarsF fa ∗ pStX (f .GPR)[7]! src bs s e' ls ∗ nestAt (f .GPR)[7]! n)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- **`parse_prec(c, prec)`** (`0x403760`, `c` in RDI, `prec` in ESI) at nesting `n ≤ 1000`: it
parses an expression at nesting `n + 1` and emits code for it, or fails with "nesting too
deep"; it needs `wd ≥ ppS (n + 1) + 2` words of stack. -/
spec_theorem parse_prec_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
    {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n prec wd : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &parse_prec#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hwd : ppS (n + 1) + 2 ≤ wd)
    (hsl : 8 * wd + 8 ≤ (f .GPR)[4]!.toNat) (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 prec)
    (hp : prec ≤ 13) (hn : n ≤ 1000) (hinv : e.Inv opn) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * wd)) wd -∗ rtWorld -∗ globalsInv -∗ cpVarsF fa -∗
      pStX (f .GPR)[7]! src bs s e ls -∗ nestAt (f .GPR)[7]! n -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * wd)) wd ∗
        ppiPost fa (f .GPR)[7]! src bs s e opn ls n)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- **`object_literal(c)`** (`0x403794`, `c` in RDI) at nesting `n ≤ 1000`, after the `{`: it
parses the properties `k: v, ...` and the closing `}`, emitting `NEW_OBJECT` and
`DUP; v; SET_PROP k; POP` for each property; it needs `ppS (n + 1) + 14` words of stack. -/
spec_theorem object_literal_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac}
    {pm' : Perm} {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte}
    {s : Addr} {e : Em} {opn : List (Nat × Nat)} {ls : List Loc} {n : Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &object_literal#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * (ppS (n + 1) + 14) + 8 ≤ (f .GPR)[4]!.toNat)
    (hn : n ≤ 1000) (hinv : e.Inv opn) (hbs : bs.length ≤ 2 ^ 30)
    (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ PPIX -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ □ cstrQ src .discard rwPerm bs -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (ppS (n + 1) + 14))) (ppS (n + 1) + 14) -∗
      rtWorld -∗ globalsInv -∗ cpVarsF fa -∗ pStX (f .GPR)[7]! src bs s e ls -∗
      nestAt (f .GPR)[7]! n -∗ bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (ppS (n + 1) + 14))) (ppS (n + 1) + 14) ∗
        ppiPost fa (f .GPR)[7]! src bs s e opn ls n)) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
