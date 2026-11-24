import SafeJIT.RV.Jit.GBinopD

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [GDeps]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem w_bdCmpLE {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    {br : Option (Nat × Nat)}
    (hn : 66 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (h13 : y 13 = brOpV br) (h14 : y 14 = brTgV br)
    (hop : op < 256) (hbr : brOk e.i.fc.len br) (hd2 : 2 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 62 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28)
    (hA : ¬ (op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV))
    (ho : op = 20) :
    ⊢ GSpec e Φ n &gen_binop_double#64 y f s
      (genBinopDouble op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br) noRes := by
  bd_plain

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem w_bdCmpGE {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    {br : Option (Nat × Nat)}
    (hn : 66 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (h13 : y 13 = brOpV br) (h14 : y 14 = brTgV br)
    (hop : op < 256) (hbr : brOk e.i.fc.len br) (hd2 : 2 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 62 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28)
    (hA : ¬ (op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV))
    (ho : op = 22) :
    ⊢ GSpec e Φ n &gen_binop_double#64 y f s
      (genBinopDouble op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br) noRes := by
  bd_plain

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem w_bdCmpSNE {e : GEnv} {Φ : Byte → IP} {n : Nat} {y f : Nat → BitVec 64} {s : JS} {op d : Nat}
    {br : Option (Nat × Nat)}
    (hn : 66 ≤ n) (hn' : n < 2 ^ 60) (hc : GC e y) (h11 : y 11 = BitVec.ofNat 64 op)
    (h12 : y 12 = BitVec.ofNat 64 d) (h13 : y 13 = brOpV br) (h14 : y 14 = brTgV br)
    (hop : op < 256) (hbr : brOk e.i.fc.len br) (hd2 : 2 ≤ d)
    (hd : e.i.fc.nlocals + d < 2 ^ 20) (hds : d ≤ s.stype.length)
    (hl : s.buf.length + 62 < 2 ^ 28) (hF : s.fix.length + 1 < 2 ^ 28)
    (hA : ¬ (op = Sep.Op.ADD ∨ op = Op.SUB ∨ op = Op.MUL ∨ op = Op.DIV))
    (ho : op = 26) :
    ⊢ GSpec e Φ n &gen_binop_double#64 y f s
      (genBinopDouble op ((d - 2 : Nat) : Int) ((d - 1 : Nat) : Int) br) noRes := by
  bd_ne

end SafeJIT.Jit
