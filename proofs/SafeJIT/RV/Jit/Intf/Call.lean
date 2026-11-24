import SafeJIT.Holds
import SafeJIT.RV.Jit.Intf.NewArr
import SafeJIT.RV.Jit.Intf.ArrElem

/-! The interface of `SafeJIT.Jit.Call`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-!
# JIT code for `CALL`
-/

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

end SafeJIT.Sep

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

def caS (k : Int) : JM Unit := callHelper H_CALL >>= fun _ => storeStack A0 k AT_UNKNOWN
def caC (argc : Nat) (k : Int) : JM Unit := LI A2 argc >>= fun _ => caS k
def caB (n : Int) (argc : Nat) (k : Int) : JM Unit := LI A1 n >>= fun _ => caC argc k
def caA (n : Int) (argc : Nat) (k : Int) : JM Unit := ADDI A0 S5 0 >>= fun _ => caB n argc k
theorem exec_CALL {pc : Nat} {d : Int} {i : JIn} {s : JS} :
    exec (genInsn pc Sep.Op.CALL d) i s =
      (0, (exec (caA ((i.fc.nlocals : Int) + (d - 1 - i.fc.byte (pc + 1))) (i.fc.byte (pc + 1))
        (d - 1 - i.fc.byte (pc + 1))) i s).2) := by
  simp +decide [genInsn, exec_bind, exec_read, exec_map, caA, caB, caC, caS]
section
open Std.Do
end

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : JEnv} {Φ : Byte → IP} {x f : Nat → BitVec 64} {ls st : List (BitVec 64)} {q : Nat} {s : JS}

/-- `CALL argc` on the stack `st ++ c :: args` with `args.length = argc`. -/
spec_theorem wp_CALL {pc : Nat} {c : BitVec 64} {args : List (BitVec 64)} (hb : ε.i.fc.byte (pc + 1) = args.length)
    (hr : RegsOk ε x ls) (hf : FKeep ε.f0 f) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 + args.length ≤ ε.i.fc.maxStack) (hs : StW s) (hvf : s.virt = false)
    (hc : CF ε.i q s (exec (genInsn pc Sep.Op.CALL (st ++ c :: args).length) ε.i s).2) :
    ⊢ jCtx ε Φ -∗ (∀ HG1 : HeapGS, jCtx (HG := HG1) ε Φ -∗
        KF (HG := HG1) ε Φ (exec (genInsn pc Sep.Op.CALL (st ++ c :: args).length) ε.i s).2 (st.length + 1)
          (RAny ls st)) -∗
      tyOk s ls (st ++ c :: args) -∗ jRes ε Φ ls (st ++ c :: args) -∗ ▷ VC -∗
      WP (AExpr.run ⟨ipc ε.B s.buf.length, x, f⟩) {{ Φ }}

end
end SafeJIT.Jit
