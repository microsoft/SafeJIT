import SafeJIT.Holds
import SafeJIT.Jit.Intf.DblOps

/-! The interface of `SafeJIT.Jit.UnOps`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# JIT code for unary operators with a feedback-based strategy

`genUnop` with the strategies `S_INT` (guarded inline integer code), `S_BOOL` (logical negation of a
guarded boolean) and `S_DOUBLE` (FP code, or a mere number check for `TONUM`).
-/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## `S_INT` -/

/-- The integer computation of the `S_INT` path (result in `A3`). -/
def unIArith (op : Nat) : JM Unit :=
  if op = Sep.Op.NEG then
    deoptIf BEQ A0 ZERO >>= fun _ => SUB A2 ZERO A0 >>= fun _ => SEXT_W A3 A2 >>= fun _ => deoptIf BNE A2 A3
  else if op = Op.INC ∨ op = Sep.Op.DEC then
    ADDI A2 A0 (if op = Op.INC then 1 else -1) >>= fun _ => ADDIW A3 A0 (if op = Op.INC then 1 else -1) >>=
      fun _ => deoptIf BNE A2 A3
  else if op = Op.BNOT then XORI A3 A0 (-1)
  else if op = Op.TONUM then ADDI A3 A0 0
  else pure ()
def unIG (op k : Nat) : JM Unit := guardInt A0 (k : Int) >>= fun _ => unIArith op
def unIA (op k : Nat) : JM Unit := unIG op k >>= fun _ => boxInt A3 >>= fun _ => storeStack A3 (k : Int) AT_INT
def unIN (k : Nat) : JM Unit :=
  guardInt A0 (k : Int) >>= fun _ => SLTIU A3 A0 1 >>= fun _ => boxBool A3 >>= fun _ => storeStack A3 (k : Int) AT_BOOL
theorem exec_genUnopI {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_INT) (hd : d = (k : Int) + 1) (hn : i.fc.nlocals + k + 1 < 2 ^ 59) :
    exec (genUnop pc op d) i s =
      exec (if op = Op.NOT then unIN k else unIA op k) i
        { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genUnop, exec_bind, exec_read, h1, if_true, e1, loadStack_exec,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega)]
  by_cases hN : op = Op.NOT
  · simp only [if_pos hN, unIN, exec_bind]
  simp only [if_neg hN, unIA, unIG, unIArith, exec_bind]
  by_cases a1 : op = Sep.Op.NEG
  · simp only [if_pos a1, exec_bind]
  by_cases a2 : op = Op.INC ∨ op = Sep.Op.DEC
  · simp only [if_neg a1, if_pos a2, exec_bind]
  by_cases a3 : op = Op.BNOT
  · simp only [if_neg a1, if_neg a2, if_pos a3, exec_bind]
  by_cases a4 : op = Op.TONUM
  · simp only [if_neg a1, if_neg a2, if_neg a3, if_pos a4, exec_bind]
  · simp only [if_neg a1, if_neg a2, if_neg a3, if_neg a4, exec_bind, exec_pure]
section
variable [G : EngineGS]

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- Load the operand (stack slot `st.length`) into `A0`. -/
spec_theorem wp_ld1 {n : Nat} {a : BitVec 64} (hr : RegsOk ε x ls)
    (hls : ls.length = ε.i.fc.nlocals) (hN : ls.length + st.length + 1 < 2 ^ 59)
    (hC : Seg (compile ε.i).buf n (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8))) :
    ⊢ jCtx ε Φ -∗ jRes ε Φ ls (st ++ [a]) -∗
      ▷ (∀ x', ⌜RegsOk ε x' ls ∧ x' A0 = a⌝ -∗ jRes ε Φ ls (st ++ [a]) -∗ □ valOk a -∗
        WP (AExpr.run ⟨ipc ε.B (n + (ldxCode A0 S1 (((ε.i.fc.nlocals : Int) + st.length) * 8)).length), x', f⟩)
          {{ Φ }}) -∗
      WP (AExpr.run ⟨ipc ε.B n, x, f⟩) {{ Φ }}

end

/-! ## `S_BOOL` -/

def unBT (k : Nat) : JM Unit := XORI A3 A0 1 >>= fun _ => storeStack A3 (k : Int) AT_BOOL
def unB (k : Nat) : JM Unit := guardBool A0 (k : Int) >>= fun _ => unBT k
theorem exec_genUnopB {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_BOOL) (hd : d = (k : Int) + 1) (hn : i.fc.nlocals + k + 1 < 2 ^ 59) :
    exec (genUnop pc op d) i s =
      exec (unB k) i { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genUnop, exec_bind, exec_read, h1, show S_BOOL ≠ S_INT by decide, if_true, if_false, e1,
    loadStack_exec,
    exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega) (by omega),
    unB, unBT]
section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

end

/-! ## `S_DOUBLE` -/

def dUOp (op : Nat) : JM Unit :=
  if op = Sep.Op.NEG then FNEG_D FT0 FT0
  else ADDI T0 ZERO 1 >>= fun _ => FCVT_D_W FT1 T0 >>= fun _ =>
    if op = Op.INC then FADD_D FT0 FT0 FT1 else FSUB_D FT0 FT0 FT1
def dUX (op k : Nat) : JM Unit := loadDouble FT0 (k : Int) >>= fun _ => (dUOp op >>= fun _ => FMV_X_D A3 FT0)
def dUA (op k : Nat) : JM Unit := dUX op k >>= fun _ => dblT k
/-- The `TONUM` check for a value not statically known to be a number. -/
def dNC : JM Unit := SRLI T0 A0 48 >>= fun _ => deoptIf BLTU S4 T0
theorem exec_genUnopDA {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_DOUBLE) (hT : op ≠ Op.TONUM) (hd : d = (k : Int) + 1) :
    exec (genUnop pc op d) i s = exec (dUA op k) i s := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genUnop, exec_bind, exec_read, h1, show S_DOUBLE ≠ S_INT by decide,
    show S_DOUBLE ≠ S_BOOL by decide, if_true, if_false, e1, if_neg hT, dUA, dUX, dUOp, dblT]
  by_cases hN : op = Sep.Op.NEG
  · simp only [if_pos hN, exec_bind]
  by_cases hI : op = Op.INC
  · simp only [if_neg hN, if_pos hI, exec_bind]
  · simp only [if_neg hN, if_neg hI, exec_bind]
theorem exec_genUnopDN {pc op k : Nat} {d : Int} {i : JIn} {s : JS}
    (h1 : strategy i pc = S_DOUBLE) (hT : op = Op.TONUM) (hd : d = (k : Int) + 1)
    (hn : i.fc.nlocals + k + 1 < 2 ^ 59) :
    exec (genUnop pc op d) i s =
      if s.stype.getD k 0 = AT_INT ∨ s.stype.getD k 0 = AT_DOUBLE then ((), s)
      else exec dNC i { s with buf := s.buf ++ ldxCode A0 S1 (((i.fc.nlocals : Int) + k) * 8) } := by
  subst hd
  have e1 : (k : Int) + 1 - 1 = k := by omega
  simp only [genUnop, exec_bind, exec_read, h1, show S_DOUBLE ≠ S_INT by decide,
    show S_DOUBLE ≠ S_BOOL by decide, if_true, if_false, e1, if_pos hT, stypeAt, exec_get, Int.toNat_natCast,
    exec_pure]
  by_cases hb : s.stype.getD k 0 = AT_INT ∨ s.stype.getD k 0 = AT_DOUBLE
  · simp only [if_pos hb, exec_pure]
  · simp only [if_neg hb, exec_bind, loadStack_exec, dNC,
      exec_LDX (show A0 < 32 by decide) (show S1 < 32 by decide) (((i.fc.nlocals : Int) + k) * 8) (by omega)
        (by omega)]
section
variable [G : EngineGS]

end

section
variable [G : EngineGS] [HG : HeapGS]

end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- Any unary operator, whatever the strategy. -/
spec_theorem wp_Un {pc op : Nat} {a : BitVec 64} (ho1 : 27 ≤ op) (ho2 : op ≤ 32) (hfb : fbAt ε.i pc ≠ 0)
    (hop : ε.i.fc.byte pc = op)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : StW s)
    (hc : CF ε.i q s (exec (genInsn pc op (st ++ [a]).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ KD ε Φ q (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 ls (st ++ [a]) -∗
      KF ε Φ (exec (genInsn pc op (st ++ [a]).length) ε.i s).2 (st.length + 1) (RRes ls st (Bc.UnRes op a)) -∗
      tyOk s ls (st ++ [a]) -∗ jRes ε Φ ls (st ++ [a]) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end

end SafeJIT.Jit
