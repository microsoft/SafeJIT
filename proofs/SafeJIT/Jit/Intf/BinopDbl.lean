import SafeJIT.Holds
import SafeJIT.Jit.Intf.BinopInt

/-! The interface of `SafeJIT.Jit.BinopDbl`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

set_option maxRecDepth 100000

/-- The double path of `genBinop` after the operand loads. -/
def dblTail (op : Nat) (branch : Option (Nat × Nat)) (ka : Int) : JM Unit := do
  let jumpWhen := branch.map (·.1) = some Sep.Op.JMP_IF_TRUE
  if op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV then
    if op = Sep.Op.ADD then FADD_D FT0 FT0 FT1
    else if op = Op.SUB then FSUB_D FT0 FT0 FT1
    else if op = Op.MUL then FMUL_D FT0 FT0 FT1
    else FDIV_D FT0 FT0 FT1
    FMV_X_D A3 FT0
    canonNan A3
    storeStack A3 ka AT_DOUBLE
  else
    let negate := op = Op.NE ∨ op = Sep.Op.SNE
    if op = Op.LT then FLT_D A3 FT0 FT1
    else if op = Op.GT then FLT_D A3 FT1 FT0
    else if op = Op.LE then FLE_D A3 FT0 FT1
    else if op = Op.GE then FLE_D A3 FT1 FT0
    else FEQ_D A3 FT0 FT1
    match branch with
    | some (_, target) =>
      jumpToPcUnless (if jumpWhen ≠ negate then BEQ else BNE) A3 ZERO target
    | none =>
      if negate then XORI A3 A3 1
      boxBool A3
      storeStack A3 ka AT_BOOL
/-- `40006030`: `FMV.X.D`, the NaN canonicalisation, and the store. -/
def cn2 (i : JIn) (s : JS) : JS := (exec (put 0x126e063#32) i (exec (put 0xe20006d3#32) i s).2).2
def cn4 (i : JIn) (s : JS) : JS := (exec (put 0x2469693#32) i (exec (put 0x7ff86b7#32) i (cn2 i s)).2).2
def cnS (k : Nat) (i : JIn) (s : JS) : JS :=
  (exec (storeStack 13 (k : Int) 2) i (exec (patchTo ((cn2 i s).buf.length - 1) (cn4 i s).buf.length) i
    (cn4 i s)).2).2
set_option linter.unusedSimpArgs false

variable [G : EngineGS]

theorem ofInt_bop35 {bop : Int} (hb : bop = -1 ∨ (0 ≤ bop ∧ bop < 2 ^ 31)) :
    BitVec.ofInt 64 (bop - 35) = 0#64 ↔ bop = 35 := by
  constructor
  · intro e; have := congrArg BitVec.toInt e; rw [BitVec.toInt_ofInt] at this
    simp [Int.bmod] at this; omega
  · rintro rfl; decide
omit G in
theorem ld_facts (fr k : Nat) (i : JIn) (s : JS) (hn : i.fc.nlocals + k < 2 ^ 20)
    (hnl : i.fc.nlocals ≤ 65535) :
    (exec (loadDouble fr (k : Int)) i s).2.stype = s.stype ∧ (exec (loadDouble fr (k : Int)) i s).2.fix = s.fix ∧
    (exec (loadDouble fr (k : Int)) i s).2.buf.length ≤ s.buf.length + 22 :=
  ⟨(tyK_loadDouble fr k i s (by omega)).1, loadDouble_fix fr k i s (by omega),
    (loadDouble_grows fr k (by simp [SmallK]; omega)).le i s hnl⟩
/-- The state after the double path's operand loads. -/
def dblS (k : Nat) (i : JIn) (s : JS) : JS :=
  (exec (loadDouble 1 ((k + 1 : Nat) : Int)) i (exec (loadDouble 0 (k : Int)) i s).2).2
spec_theorem gb_dbl {x y f : Nat → BitVec 64} {os : OS} {Φ : Byte → IP} {pm : Perm} {i : JIn} {s : JS}
    {fp : Addr} {dq : DFrac} {k : Nat} {bop : Int} {tgt op : Nat} {br : Option (Nat × Nat)}
    (h : GbR x y k bop tgt) (h19 : y 19 = BitVec.ofNat 64 op)
    (hop : (8 ≤ op ∧ op ≤ 11) ∨ (19 ≤ op ∧ op ≤ 26))
    (hb : BrRel br bop tgt) (h25 : y 25 = if bop = 35 then 1#64 else 0#64)
    (hsp : (x 2).toNat % 16 = 0) (hpm : pm.r = true) (hj : (x 10).toNat % 8 = 0) (hfp : fp.toNat % 8 = 0)
    (ht : tgt < 2 ^ 31) (hk : k + 1 < s.stype.length) (hn : i.fc.nlocals + k + 1 < 2 ^ 20)
    (hnl : i.fc.nlocals ≤ 65535) (hl : s.buf.length + 58 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
      gbW os (x 10) fp dq (x 2 - 96) s -∗ gbFr x -∗
      gbK x f os fp dq (exec (dblTail op br k) i (dblS k i s)).2 Φ -∗
      WP (AExpr.run ⟨&gen_binop+0x15c#64, y, f⟩) {{ Φ }}

end SafeJIT.Jit
