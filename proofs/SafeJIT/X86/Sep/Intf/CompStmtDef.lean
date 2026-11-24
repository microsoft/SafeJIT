import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompVarDecl
import SafeJIT.Sep.Model.CompStmtDef
import SafeJIT.Sep.Model.CompStmtE

/-! The specification of x86's `statement_inner` (`0x404080`), as on RV64
(`SafeJIT.Sep.CompStmtDef`): `STIX` is RV's `STI` in the x86 calling convention, with x86's own
stack measure `stS`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

/-- The words of stack (below the return address) `statement_inner` needs at nesting `n`: per
nesting level its frame (46 words with the return address) and `loop_body`'s (4 words), the
expression parser's stack, room for a rejected `function_declaration` (which probes its
`3102`-word frame before checking the scope), and, at the top level (`tb ≠ 0`), an accepted
one (including `finish_function`'s `ffWx` words). -/
def stS (n : Nat) (tb : BitVec 8) : Nat :=
  100 * (1001 - n) + ppS n + 3400 + (if tb = 0#8 then 0 else 31400)

theorem stS_ge (n : Nat) (tb : BitVec 8) : ppS n + 3400 ≤ stS n tb := by
  unfold stS; split <;> omega

theorem stS_le (n : Nat) (tb : BitVec 8) : stS n tb ≤ 200000 := by
  unfold stS ppS; split <;> omega

theorem stS_succ {n : Nat} (tb : BitVec 8) (h : n ≤ 1000) : stS (n + 1) tb + 146 = stS n tb := by
  unfold stS ppS; split <;> omega

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- What a statement leaves (besides the stack): `e'` extends `e` at the same depth, with the
loops on the chain `L'` (`L` with more `break`s and `continue`s). -/
def stPost (fa c src : Addr) (bs : List Byte) (s : Addr) (e : Em) (B : List (Nat × Nat))
    (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(∃ e' ls' L', ⌜StE e e' B L L'⌝ ∗ rtWorld ∗ globalsInv ∗ cpVarsF fa ∗
    pStX c src bs s e' ls' ∗ nestAt c n ∗ tlAt s tb ∗ lpAt s L' ∗ cxX c)

/-- The precondition of a statement (besides the stack and the return address). -/
def stPre (pm : Perm) (fa : Addr) (fn : List Byte) (Φ : Byte → IP) (c src : Addr) (bs : List Byte)
    (s : Addr) (e : Em) (ls : List Loc) (L : List Lp) (n : Nat) (tb : BitVec 8) : IP :=
  iprop(□ cCtx pm fa fn ∗ □ Φ 1 ∗ □ cstrQ src .discard rwPerm bs ∗ rtWorld ∗ globalsInv ∗
    cpVarsF fa ∗ pStX c src bs s e ls ∗ nestAt c n ∗ tlAt s tb ∗ lpAt s L ∗ cxX c)

/-- The pure precondition of a statement at `f`. -/
def StEnv (f : Regs) (src : Addr) (bs : List Byte) (e : Em) (B : List (Nat × Nat)) (L : List Lp)
    (n : Nat) (tb : BitVec 8) : Prop :=
  Cfg f ∧ (f .GPR)[4]!.toNat % 16 = 8 ∧ 8 * stS n tb + 8 ≤ (f .GPR)[4]!.toNat ∧ n ≤ 1000 ∧
    e.Inv (B ++ chOpn L e.sp) ∧ ChCt e L ∧ bs.length ≤ 2 ^ 30 ∧ 0 < src.toNat ∧
    src.toNat + bs.length < 2 ^ 64

/-- The specification of a statement compiler at `a` (`statement_inner`, or
`function_declaration`, which it tail-calls): at nesting `n ≤ 1000` it compiles one
statement. -/
def STAt (a : Addr) : IP := iprop(□ ∀ (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac)
    (pm' : Perm) (f : Regs) (pm : Perm) (fa : Addr) (fn : List Byte) (src : Addr) (bs : List Byte)
    (s : Addr) (e : Em) (B : List (Nat × Nat)) (L : List Lp) (ls : List Loc) (n : Nat)
    (tb : BitVec 8),
  ⌜f .RIP = a ∧ pm'.r = true ∧ StEnv f src bs e B L n tb⌝ -∗
  stPre pm fa fn Φ (f .GPR)[7]! src bs s e ls L n tb -∗
  slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * stS n tb)) (stS n tb) -∗
  bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
  retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
    slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * stS n tb)) (stS n tb) ∗
    stPost fa (f .GPR)[7]! src bs s e B L n tb)) -∗
  WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }})

instance {a : Addr} : Persistent (STAt (G := G) (J := J) (HG := HG) a) := by
  unfold STAt; infer_instance

/-- The specification of `statement_inner(c)` (`0x404080`, `c` in RDI). -/
abbrev STIX : IP := STAt (G := G) (J := J) (HG := HG) &statement_inner#64

end heap

end SafeJIT.X86.Sep
