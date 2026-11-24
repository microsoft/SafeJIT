import SafeJIT.X86.SpecParam
import SafeJIT.Holds
import SafeJIT.X86.Sep.Intf.CompStmtDef

/-! The interface of `SafeJIT.X86.Sep.CompStmtE`, as on RV64 (`SafeJIT.Sep.Intf.CompStmtE`):
`loop_body`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

variable [G : EngineGS]

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- `loop_body(c, loop)` (`0x404c20`, `c` in RDI, `loop` in RSI) at nesting `n ≤ 1000`: push
the loop, compile the body at nesting `n + 1`, pop the loop. -/
spec_theorem lb_spec {E : CoPset} {Φ : Byte → IP} {ra : Addr} {dq' : DFrac} {pm' : Perm}
    {f : Regs} {pm : Perm} {fa : Addr} {fn : List Byte} {src : Addr} {bs : List Byte} {s : Addr}
    {e : Em} {B : List (Nat × Nat)} {L : List Lp} {ls : List Loc} {n : Nat} {tb : BitVec 8}
    {lp : Addr} {ct : Option Nat}
    (hcfg : Cfg f) (hrip : f .RIP = &loop_body#64) (hpr' : pm'.r = true)
    (hal : (f .GPR)[4]!.toNat % 16 = 8) (hsl : 8 * (stS (n + 1) tb + 4) + 8 ≤ (f .GPR)[4]!.toNat)
    (hn : n ≤ 1000) (h6 : (f .GPR)[6]! = lp) (hp0 : lp ≠ 0) (hp8 : lp.toNat % 8 = 0)
    (hI : e.Inv (B ++ chOpn L e.sp)) (hC : ChCt e (⟨lp, ct, [], []⟩ :: L))
    (hbs : bs.length ≤ 2 ^ 30) (hsrc : 0 < src.toNat ∧ src.toNat + bs.length < 2 ^ 64) :
    ⊢ □ STIX -∗ stPre pm fa fn Φ (f .GPR)[7]! src bs s e ls L n tb -∗ lpS lp ⟨lp, ct, [], []⟩ -∗
      slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (stS (n + 1) tb + 4))) (stS (n + 1) tb + 4) -∗
      bytesQ (f .GPR)[4]! dq' pm' (qword ra) -∗
      retK E Φ (f .GPR)[4]! ra dq' pm' (f .GPR) (fun _ => iprop(
        slots ((f .GPR)[4]! - BitVec.ofNat 64 (8 * (stS (n + 1) tb + 4))) (stS (n + 1) tb + 4) ∗
        ∃ e' ls' l' L', ⌜StE e e' B (⟨lp, ct, [], []⟩ :: L) (l' :: L') ∧ (l'.ct.isSome → l'.co = [])⌝ ∗
          rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ pStX (f .GPR)[7]! src bs s e' ls' ∗
          nestAt (f .GPR)[7]! n ∗ tlAt s tb ∗ lpAt s L' ∗ cxX (f .GPR)[7]! ∗ lpS lp l')) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end heap

end SafeJIT.X86.Sep
