import SafeJIT.RV.Jit.GBinopDA
import SafeJIT.RV.Jit.GBinopDC1
import SafeJIT.RV.Jit.GBinopDC2
import SafeJIT.RV.Jit.GBinopDC3

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

/-- `gen_binop_double` for the comparison operators. -/
theorem w_bdCmp {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    {br : Option (Nat × Nat)}
    (hn : 66 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (h13 : y 13 = brOpV br) (h14 : y 14 = brTgV br)
    (hop : op < 256) (hbr : brOk e.i.fc.len br) (hd2 : 2 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 62 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28)
    (hA : ¬ (op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV)) :
    ⊢ GSpec e Φ n &gen_binop_double#64 y f s
      (genBinopDouble op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br) noRes := by
  rcases (show op = 21 ∨ op = 24 ∨ op = 19 ∨ op = 20 ∨ op = 22 ∨ op = 26 ∨ (op ≠ 8 ∧ op ≠ 9 ∧ op ≠ 10 ∧ op ≠ 11 ∧
      op ≠ 19 ∧ op ≠ 20 ∧ op ≠ 21 ∧ op ≠ 22 ∧ op ≠ 24 ∧ op ≠ 26) by
    simp only [Sep.Op.ADD, Op.SUB, Op.MUL, Op.DIV] at hA; omega) with ho | ho | ho | ho | ho | ho | ho
  · exact w_bdCmpGT (by omega) hn' hc h11 h12 h13 h14 hop hbr hd2 hd hds hl hF hA ho
  · exact w_bdCmpNE (by omega) hn' hc h11 h12 h13 h14 hop hbr hd2 hd hds hl hF hA ho
  · exact w_bdCmpLT (by omega) hn' hc h11 h12 h13 h14 hop hbr hd2 hd hds hl hF hA ho
  · exact w_bdCmpLE (by omega) hn' hc h11 h12 h13 h14 hop hbr hd2 hd hds hl hF hA ho
  · exact w_bdCmpGE (by omega) hn' hc h11 h12 h13 h14 hop hbr hd2 hd hds hl hF hA ho
  · exact w_bdCmpSNE (by omega) hn' hc h11 h12 h13 h14 hop hbr hd2 hd hds hl hF hA ho
  · exact w_bdCmpDflt (by omega) hn' hc h11 h12 h13 h14 hop hbr hd2 hd hds hl hF hA ho

/-- `gen_binop_double(j, op, d, branch_op, branch_target)`. -/
theorem w_binopDouble {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    {br : Option (Nat × Nat)}
    (hn : 66 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (h13 : y 13 = brOpV br) (h14 : y 14 = brTgV br)
    (hop : op < 256) (hbr : brOk e.i.fc.len br) (hd2 : 2 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 62 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28) :
    ⊢ GSpec e Φ n &gen_binop_double#64 y f s
      (genBinopDouble op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br) noRes := by
  by_cases hA : op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV
  · exact w_bdArith (by omega) hn' hc h11 h12 h13 h14 hop hbr hd2 hd hds hl hA
  · exact w_bdCmp (by omega) hn' hc h11 h12 h13 h14 hop hbr hd2 hd hds hl hF hA

end SafeJIT.Jit
